/* Runs single x86-64 instructions on the processor and compares the result with
   the one that the closed machine model computes (Flapjack/Test/X64Hardware.lean
   writes the cases to standard input; see README.md in scripts/x64).

   One case per line, all numbers in hexadecimal:
     name code pc addr flags regs[16] mem mask pc' flags' regs'[16] mem'
   name is the form, for the summary.  code and mem are byte strings; code is placed at
   pc, and mem is the content of 32 bytes at addr.  flags has the positions of RFLAGS, with
   CF, PF, AF, ZF, SF and OF only, and mask has the flags to compare.  The primed values are
   those of the model after the instruction. */
#define _GNU_SOURCE
#include <cpuid.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define MEM 32
#define PAGE 4096
#define FILL 0xA5
#define CODE 0x20000000 /* the region that the processor may execute */
#define CODE_SIZE 0x20000

struct {
  uint64_t in[16], out[16];
  uint64_t flags_in, flags_out, rsp, code, jumped;
} ctx __attribute__((visibility("hidden")));

void run_case(void);
extern char run_case_back[], run_case_jumped[];

/* Registers in the numbering of the instruction set: rax rcx rdx rbx rsp rbp rsi rdi r8..r15.
   `mov`, `jmp` and `pop` of a register leave the flags alone.  The code goes on at run_case_back after
   an instruction that does not jump, and at run_case_jumped after one that does. */
__asm__(
    ".text\n.globl run_case\n.globl run_case_back\n.hidden run_case_back\n"
    ".globl run_case_jumped\n.hidden run_case_jumped\nrun_case:\n"
    "push %rbx\npush %rbp\npush %r12\npush %r13\npush %r14\npush %r15\n"
    "mov %rsp, ctx+272(%rip)\n"
    "push ctx+256(%rip)\npopfq\n"
    "mov ctx+0(%rip), %rax\nmov ctx+8(%rip), %rcx\nmov ctx+16(%rip), %rdx\n"
    "mov ctx+24(%rip), %rbx\nmov ctx+32(%rip), %rsp\nmov ctx+40(%rip), %rbp\n"
    "mov ctx+48(%rip), %rsi\nmov ctx+56(%rip), %rdi\nmov ctx+64(%rip), %r8\n"
    "mov ctx+72(%rip), %r9\nmov ctx+80(%rip), %r10\nmov ctx+88(%rip), %r11\n"
    "mov ctx+96(%rip), %r12\nmov ctx+104(%rip), %r13\nmov ctx+112(%rip), %r14\n"
    "mov ctx+120(%rip), %r15\n"
    "jmp *ctx+280(%rip)\n"
    "run_case_jumped:\nmovq $1, ctx+288(%rip)\n"
    "run_case_back:\n"
    "mov %rax, ctx+128(%rip)\nmov %rcx, ctx+136(%rip)\nmov %rdx, ctx+144(%rip)\n"
    "mov %rbx, ctx+152(%rip)\nmov %rsp, ctx+160(%rip)\nmov %rbp, ctx+168(%rip)\n"
    "mov %rsi, ctx+176(%rip)\nmov %rdi, ctx+184(%rip)\nmov %r8, ctx+192(%rip)\n"
    "mov %r9, ctx+200(%rip)\nmov %r10, ctx+208(%rip)\nmov %r11, ctx+216(%rip)\n"
    "mov %r12, ctx+224(%rip)\nmov %r13, ctx+232(%rip)\nmov %r14, ctx+240(%rip)\n"
    "mov %r15, ctx+248(%rip)\n"
    "mov ctx+272(%rip), %rsp\n"
    "pushfq\npop %rax\nmov %rax, ctx+264(%rip)\n"
    "pop %r15\npop %r14\npop %r13\npop %r12\npop %rbp\npop %rbx\nret\n");

static long line_no;
static char line[4096], copy[4096];

/* The processor refused the instruction, or went on at another address than the model. */
static sigjmp_buf after_fault;
static void on_fault(int sig) { siglongjmp(after_fault, sig); }

static void die(const char *what) {
  fprintf(stderr, "case %ld: %s\n", line_no, what);
  exit(2);
}

static uint64_t number(void) {
  char *t = strtok(NULL, " \n"), *end;
  if (!t) die("too few fields");
  uint64_t v = strtoull(t, &end, 16);
  if (*end) die("bad number");
  return v;
}

static int bytes(char *t, uint8_t *out, int max) {
  int n = 0;
  if (!t) die("too few fields");
  for (; t[0] && t[1]; t += 2, n++) {
    unsigned b;
    if (n == max || sscanf(t, "%2x", &b) != 1) die("bad bytes");
    out[n] = (uint8_t)b;
  }
  return n;
}

/* Differences per form. */
static struct { char name[24]; long cases, bad; } forms[200];

static void count(const char *name, int bad) {
  int k = 0;
  while (k < 199 && forms[k].name[0] && strcmp(forms[k].name, name)) k++;
  strncpy(forms[k].name, name, sizeof forms[k].name - 1);
  forms[k].cases++;
  forms[k].bad += bad;
}

static long shown(const char *name) {
  for (int k = 0; k < 200; k++)
    if (!strcmp(forms[k].name, name)) return forms[k].bad - 1;
  return 0;
}

/* `jmp *0(%rip)` to `to`, at `at` */
static void landing(uint8_t *at, void *to) {
  memcpy(at, "\xFF\x25\0\0\0\0", 6);
  memcpy(at + 6, &to, 8);
}

static void processor(char *name) {
  unsigned *r = (unsigned *)name;
  for (unsigned k = 0; k < 3; k++)
    __get_cpuid(0x80000002 + k, r + 4 * k, r + 4 * k + 1, r + 4 * k + 2, r + 4 * k + 3);
  name[48] = 0;
}

int main(void) {
  static uint8_t stack[65536], page[PAGE];
  stack_t ss = {.ss_sp = stack, .ss_size = sizeof stack};
  struct sigaction sa = {.sa_handler = on_fault, .sa_flags = SA_ONSTACK};
  sigaltstack(&ss, NULL);
  sigaction(SIGSEGV, &sa, NULL);
  sigaction(SIGBUS, &sa, NULL);
  sigaction(SIGILL, &sa, NULL);
  sigaction(SIGFPE, &sa, NULL);
  sigaction(SIGTRAP, &sa, NULL);

  uint8_t *code = mmap((void *)CODE, CODE_SIZE, PROT_READ | PROT_WRITE | PROT_EXEC,
                       MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
  if (code != (void *)CODE) { perror("mmap of executable memory"); return 2; }
  memset(code, 0xCC, CODE_SIZE); /* int3 */
  uint8_t *data = NULL;
  long bad = 0;

  while (fgets(line, sizeof line, stdin)) {
    uint8_t insn[16], mem[MEM], mem2[MEM];
    uint64_t want[16];
    line_no++;
    strcpy(copy, line);
    char *form = strtok(line, " \n");
    int n = bytes(strtok(NULL, " \n"), insn, 15);
    uint64_t pc = number(), addr = number();
    ctx.flags_in = number() | 0x202;
    for (int i = 0; i < 16; i++) ctx.in[i] = number();
    if (bytes(strtok(NULL, " \n"), mem, MEM) != MEM) die("bad memory");
    uint64_t mask = number(), next = number(), flags = number();
    for (int i = 0; i < 16; i++) want[i] = number();
    if (bytes(strtok(NULL, " \n"), mem2, MEM) != MEM) die("bad memory");

    if (!data) { /* every case uses the page of the first one */
      void *at = (void *)(addr & -(uint64_t)PAGE);
      data = mmap(at, PAGE, PROT_READ | PROT_WRITE,
                  MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
      if (data != at) { perror("mmap of the data page"); return 2; }
    }
    uint64_t off = addr - (uint64_t)data;
    if (off > PAGE - MEM) die("address outside the data page");
    memset(data, FILL, PAGE);
    memcpy(data + off, mem, MEM);
    memset(page, FILL, PAGE);
    memcpy(page + off, mem2, MEM);

    /* the instruction; behind it and, for a jump, at its target the way back */
    int jump = next != pc + n;
    uint8_t *start = code + (pc - CODE), *target = code + (next - CODE);
    if (pc < CODE || pc + 64 > CODE + CODE_SIZE || next < CODE || next + 64 > CODE + CODE_SIZE ||
        (jump && next + 14 > pc && next < pc + n + 14)) die("address of the code");
    memcpy(start, insn, n);
    landing(start + n, run_case_back);
    if (jump) landing(target, run_case_jumped);
    ctx.code = pc;
    ctx.jumped = 0;
    int sig = sigsetjmp(after_fault, 1);
    if (!sig) run_case();
    memset(start, 0xCC, n + 14);
    if (jump) memset(target, 0xCC, 14);

    const char *what = sig                                  ? "signal"
                       : ctx.jumped != (uint64_t)jump       ? "next instruction"
                       : (ctx.flags_out ^ flags) & mask     ? "flags"
                       : memcmp(ctx.out, want, sizeof want) ? "registers"
                       : memcmp(data, page, PAGE)           ? "memory"
                                                            : NULL;
    count(form, what != NULL);
    bad += what != NULL;
    if (what && shown(form) < 2)
      fprintf(stderr, "case %ld: %s (flags %llx): %s", line_no, what,
              (unsigned long long)(ctx.flags_out & mask), copy);
  }
  for (int k = 0; k < 200 && forms[k].name[0]; k++)
    if (forms[k].bad || getenv("FORMS"))
      fprintf(stderr, "%s: %ld of %ld cases differ\n", forms[k].name, forms[k].bad, forms[k].cases);
  char name[49] = "";
  processor(name);
  printf("%ld cases, %ld differences, on %s\n", line_no, bad, name);
  return bad != 0 || line_no == 0;
}
