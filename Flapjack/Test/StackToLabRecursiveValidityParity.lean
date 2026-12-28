module

public import Flapjack.Compiler.Backend.StackToLab.Proofs.Encoding.Recursive
public import Flapjack.Compiler.Backend.StackToLab.Native
public import Flapjack.Compiler.Backend.LabProps.Native
public import Flapjack.Compiler.Backend.StackProps.ProgramValidity

@[expose] public section
namespace Flapjack.Test.StackToLabRecursiveValidityParity
open Flapjack Flapjack.Compiler.Backend.StackToLab
open Flapjack.Compiler.Backend.StackLang Flapjack.Compiler.Backend.StackProps
open Flapjack.Compiler.Backend.LabSem Flapjack.Compiler.Backend.LabProps
open Flapjack.Compiler.Encoders.Asm
open Flapjack.Compiler.Backend.StackToLab.Proofs

variable {hint : Nat → Nat} {lay : Nat → Nat → Nat}


example {width : Nat} [NeZero width]
    (tail : Bool) (first second : HolProg width) (sectionId next : Nat)
    (conts breaks : List Nat) (lines : AppList (LabLineHOL width))
    (done : Bool) (nextAfter : Nat) (cold : AppList (LabLineHOL width)) (config : AsmConfigExact width)
    (zero : asmByteOffsetOkExact config 0 = true)
    (valid : stackAsmOkExact config (.seq first second))
    (result : flattenHOL hint tail (.seq first second) sectionId next conts breaks =
      (lines, done, nextAfter, cold))
    (ihFirst : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config first →
      flattenHOL hint t first n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line)
    (ihSecond : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config second →
      flattenHOL hint t second n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line)
    : ∀ line ∈ appListAppend lines ++ appListAppend cold, lineOkPreHOL config line :=
  flattenLineOkPreSeq tail first second sectionId next conts breaks lines done nextAfter cold config zero valid result ihFirst ihSecond

example {width : Nat} [NeZero width]
    (tail : Bool) (body : HolProg width) (sectionId next : Nat)
    (conts breaks : List Nat) (lines : AppList (LabLineHOL width))
    (done : Bool) (nextAfter : Nat) (cold : AppList (LabLineHOL width)) (config : AsmConfigExact width)
    (zero : asmByteOffsetOkExact config 0 = true)
    (valid : stackAsmOkExact config (.loop body))
    (result : flattenHOL hint tail (.loop body) sectionId next conts breaks =
      (lines, done, nextAfter, cold))
    (ihBody : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config body →
      flattenHOL hint t body n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line) :
    ∀ line ∈ appListAppend lines ++ appListAppend cold, lineOkPreHOL config line :=
  flattenLineOkPreLoop tail body sectionId next conts breaks lines done nextAfter cold config zero valid result ihBody

example {width : Nat} [NeZero width]
    (tail : Bool) (condition : HolCmp) (register : Nat) (right : HolRegImm width)
    (first second : HolProg width) (sectionId next : Nat)
    (conts breaks : List Nat) (lines : AppList (LabLineHOL width))
    (done : Bool) (nextAfter : Nat) (cold : AppList (LabLineHOL width)) (config : AsmConfigExact width)
    (zero : asmByteOffsetOkExact config 0 = true)
    (valid : stackAsmOkExact config (.ite condition register right first second))
    (result : flattenHOL hint tail (.ite condition register right first second)
      sectionId next conts breaks = (lines, done, nextAfter, cold))
    (ihFirst : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config first →
      flattenHOL hint t first n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line)
    (ihSecond : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config second →
      flattenHOL hint t second n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line)
    : ∀ line ∈ appListAppend lines ++ appListAppend cold, lineOkPreHOL config line :=
  flattenLineOkPreIf tail condition register right first second sectionId next conts breaks lines done nextAfter cold config zero valid result ihFirst ihSecond

example {width : Nat} [NeZero width]
    (tail : Bool) (body : HolProg width) (link returnSection returnLabel : Nat)
    (target : Sum Nat Nat) (sectionId next : Nat) (conts breaks : List Nat)
    (lines : AppList (LabLineHOL width)) (done : Bool) (nextAfter : Nat) (cold : AppList (LabLineHOL width))
    (config : AsmConfigExact width) (zero : asmByteOffsetOkExact config 0 = true)
    (valid : stackAsmOkExact config
      (.call (some (body,link,returnSection,returnLabel)) target none))
    (result : flattenHOL hint tail
      (.call (some (body,link,returnSection,returnLabel)) target none)
      sectionId next conts breaks = (lines, done, nextAfter, cold))
    (ihBody : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config body →
      flattenHOL hint t body n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line) :
    ∀ line ∈ appListAppend lines ++ appListAppend cold, lineOkPreHOL config line :=
  flattenLineOkPreReturnedCallNone tail body link returnSection returnLabel target sectionId next conts breaks lines done nextAfter cold config zero valid result ihBody

example {width : Nat} [NeZero width]
    (tail : Bool) (body : HolProg width) (link returnSection returnLabel : Nat)
    (target : Sum Nat Nat) (handlerBody : HolProg width)
    (handlerSection handlerLabel : Nat) (sectionId next : Nat) (conts breaks : List Nat)
    (lines : AppList (LabLineHOL width)) (done : Bool) (nextAfter : Nat) (cold : AppList (LabLineHOL width))
    (config : AsmConfigExact width) (zero : asmByteOffsetOkExact config 0 = true)
    (valid : stackAsmOkExact config
      (.call (some (body,link,returnSection,returnLabel)) target (some (handlerBody,handlerSection,handlerLabel))))
    (result : flattenHOL hint tail
      (.call (some (body,link,returnSection,returnLabel)) target (some (handlerBody,handlerSection,handlerLabel)))
      sectionId next conts breaks = (lines, done, nextAfter, cold))
    (ihBody : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config body →
      flattenHOL hint t body n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line)
    (ihHandler : ∀ (t : Bool) (n m : Nat) (cs bs : List Nat)
      (ls : AppList (LabLineHOL width)) (a : Bool) (b : Nat) (c : AppList (LabLineHOL width)),
      asmByteOffsetOkExact config 0 = true → stackAsmOkExact config handlerBody →
      flattenHOL hint t handlerBody n m cs bs = (ls,a,b,c) →
      ∀ line ∈ appListAppend ls ++ appListAppend c, lineOkPreHOL config line) :
    ∀ line ∈ appListAppend lines ++ appListAppend cold, lineOkPreHOL config line :=
  flattenLineOkPreReturnedCallSome tail body link returnSection returnLabel target handlerBody handlerSection handlerLabel sectionId next conts breaks lines done nextAfter cold config zero valid result ihBody ihHandler

end Flapjack.Test.StackToLabRecursiveValidityParity
