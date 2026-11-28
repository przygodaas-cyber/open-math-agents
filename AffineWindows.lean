import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.ZMod.Basic

namespace Erdos142Arc

/-- A cyclic three-free mask transfers to any affine window shorter than or equal to
the period of its stride, including windows inside a proper coset. -/
theorem affine_window_le_roth {q L : ℕ} (hq : 0 < q)
    (S : Finset (ZMod q)) (hS : ThreeAPFree (S : Set (ZMod q)))
    (u : ℕ) (t : ZMod q) (hL : L ≤ q / Nat.gcd q u) :
    ((Finset.range L).filter (fun n : ℕ => ((u * n : ℕ) : ZMod q) + t ∈ S)).card ≤
      rothNumberNat L := by
  let W := (Finset.range L).filter (fun n : ℕ => ((u * n : ℕ) : ZMod q) + t ∈ S)
  have hmem {n : ℕ} (hn : n ∈ W) :
      n < L ∧ ((u * n : ℕ) : ZMod q) + t ∈ S := by
    simpa [W] using hn
  apply ThreeAPFree.le_rothNumberNat W _ (fun _ hx => (hmem hx).1) rfl
  intro a ha b hb c hc habc
  have hprod : u*a + u*c = u*b + u*b := by
    simpa only [Nat.mul_add] using congrArg (u * ·) habc
  have he : ((u*a : ℕ) : ZMod q) + ((u*c : ℕ) : ZMod q) =
      ((u*b : ℕ) : ZMod q) + ((u*b : ℕ) : ZMod q) := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod q)) hprod
  have hz := hS (hmem ha).2 (hmem hb).2 (hmem hc).2 (by
    rw [add_add_add_comm _ t _ t, add_add_add_comm _ t _ t, he])
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp (add_right_cancel hz)
  have hr := hm.cancel_left_div_gcd hq
  exact hr.eq_of_lt_of_lt ((hmem ha).1.trans_le hL) ((hmem hb).1.trans_le hL)

end Erdos142Arc
#print axioms Erdos142Arc.affine_window_le_roth

namespace Erdos142Arc

def window36 : Finset ℕ := {0, 2, 3, 7, 8, 10, 22, 23, 26, 27, 33, 35}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem window36_bound : 12 ≤ rothNumberNat 36 := by
  apply ThreeAPFree.le_rothNumberNat window36
  · decide
  · decide
  · decide

end Erdos142Arc
#print axioms Erdos142Arc.window36_bound
