import Flapjack.Pancake.Semantics.PanItree.EquivFunpowRet

open Flapjack
open Flapjack.Pancake.PanLang
open PanSemStateFiniteExact

example {width : Nat} [NeZero width] {β : Type}
    (name : MlS) (shape : ShapeHOL) (initializer : ExpHOL width)
    (body : ProgHOL width) (state : PanBStateFiniteExact width)
    [DecidablePred state.memaddrs] :
    hProgMrec (β := β) (ProgHOL.dec name shape initializer body) state =
      match evalBStateHOLFinite state initializer with
      | none => ret (.inr (some .error, state))
      | some value =>
          if shapeEqHOL shape (shapeOfHOLExact value) then
            tau (holBind
              (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                body (setVarBState name value state))
              (fun a =>
                ret (.inr (match a with
                  | .inl _ => (some .error, state)
                  | .inr (result, state') =>
                      (result, { state' with
                        locals := resVarHOLFinite state'.locals
                          (name, state.locals.lookup name) })))))
          else ret (.inr (some .error, state)) := by
  rw [hProgMrec]
  rw [show hProg (β := β) (ProgHOL.dec name shape initializer body, state) =
      hProgDec name shape initializer body state from rfl]
  simp only [hProgDec, evalBStateHOLFinite_classical, holIteClassical,
    resVarHOLFinite_classical]
  cases he : @evalBStateHOLFinite width _ state
      (fun a => Classical.propDecidable (state.memaddrs a)) initializer with
  | none => simp only [holMrec_simps_ret]
  | some value =>
      by_cases hs : shapeEqHOL shape (shapeOfHOLExact value)
      · simp only [hs, ite_true, holMrec_simps_vis_inl]
        rw [holMrec_bind_general]
        simp only [holMrec_simps_ret]
        rw [hProgMrec]
        congr 1
        congr 1
        funext x
        cases x with
        | inl _ => rfl
        | inr answer =>
            rcases answer with ⟨result, state'⟩
            rfl
      · simp only [hs, Bool.false_eq_true, ite_false, holMrec_simps_ret]
