import Flapjack.Pancake.Semantics.PanItree.EquivMrec

open Flapjack
open Flapjack.Pancake.PanLang
open PanSemStateFiniteExact

set_option pp.explicit true in
example {width : Nat} {σ : Type} [NeZero width]
    (s' : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (address : RiscV.Word width) (value : ValueHOL width) :
    @panMemStoresHOL width _ address (flattenHOL value) (extHOL s' k ffi).memaddrs
        (fun a => Classical.propDecidable ((extHOL s' k ffi).memaddrs a))
        (extHOL s' k ffi).memory =
      @panMemStoresHOL width ‹NeZero width› address (flattenHOL value) s'.memaddrs
        (fun a => Classical.propDecidable (s'.memaddrs a)) s'.memory := by
  rw [memStoresExt s' k ffi address (flattenHOL value)]
