import Flapjack.Misc.List
#check @Nat.mod_mod_of_dvd
#check @Nat.mul_mod_right
#check @Nat.mul_sub_left_distrib
#check @List.filter_cons
#check @Nat.div_add_mod
#check @Nat.one_le_pow
example (n q a : Nat) (h1 : 0 < n) (h2 : 0 < q) (ha : a < q * n) :
    (q * n - a) % n = (n - a % n) % n := by omega
