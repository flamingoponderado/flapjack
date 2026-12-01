import Flapjack.Pancake.Semantics.PanItree.Ltree

open Flapjack
namespace Flapjack

example {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (s : HolFfiName) (c ws : List (BitVec 8))
    (g : PanItreePayload width → HolPtree width)
    (fs2 : σ) (ws' : List (BitVec 8))
    (hm : fs.1 s fs.2 c ws = HolOracleResult.ret fs2 ws')
    (hlen : ws.length = ws'.length) :
    holLtree (γ := PanItreePayload width) fs (vis (s, c, ws) g) =
      tau (holLtree (γ := PanItreePayload width) (fs.1, fs2) (g (.inl (.inr ws')))) := by
  rw [(holLtreeSimps (γ₃ := PanItreePayload width) fs).2.2 s c ws g]
  simp only [hm]
  rw [if_pos hlen]

end Flapjack
