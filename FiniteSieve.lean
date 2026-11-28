import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace UnitaryFiniteSieve

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In the product of the residue sets of sizes m(i)+1, count the zero coordinates. -/
def hits (m : ι → ℕ) (x : ∀ i, Fin (m i + 1)) : ℕ :=
  (univ.filter fun i => x i = 0).card

private def weight {b : ℕ} (j : Fin (b + 1)) : ℚ := if j = 0 then 1/2 else 1

private theorem generating_half (m : ι → ℕ) :
    ∑ x : (∀ i, Fin (m i + 1)), (1/2 : ℚ) ^ hits m x =
      ∏ i, ((m i : ℚ) + 1/2) := by
  classical
  have hweight (x : ∀ i, Fin (m i + 1)) :
      (1/2 : ℚ) ^ hits m x = ∏ i, weight (x i) := by
    unfold hits weight
    rw [← Finset.prod_const, Finset.prod_filter]
  have hlocal (i : ι) : ∑ j : Fin (m i + 1), weight j = (m i : ℚ) + 1/2 := by
    rw [Fin.sum_univ_succ]
    simp [weight, add_comm]
  simp_rw [hweight, ← hlocal]
  simpa using (Finset.prod_univ_sum (fun i => (Finset.univ : Finset (Fin (m i + 1))))
    (fun _ j => weight j)).symm

/-- A finite-product sieve. A residue tuple with at most K vanishing coordinates
has mass at least 2^(-K) in its probability-generating function at one half. -/
theorem few_hits (m : ι → ℕ) (K : ℕ) :
    (((univ : Finset (∀ i, Fin (m i + 1))).filter fun x => hits m x ≤ K).card : ℚ) ≤
      2 ^ K * ∏ i, ((m i : ℚ) + 1/2) := by
  classical
  let low := (univ : Finset (∀ i, Fin (m i + 1))).filter fun x => hits m x ≤ K
  have hpoint (x) (hx : x ∈ low) : (1 : ℚ) ≤ 2 ^ K * (1/2 : ℚ) ^ hits m x := by
    have hx' := (Finset.mem_filter.mp hx).2
    rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) hx'
  calc
    (low.card : ℚ) = ∑ _ ∈ low, (1 : ℚ) := by simp
    _ ≤ ∑ x ∈ low, (2 : ℚ)^K * (1/2 : ℚ)^hits m x := Finset.sum_le_sum hpoint
    _ ≤ ∑ x, (2 : ℚ)^K * (1/2 : ℚ)^hits m x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [← Finset.mul_sum, generating_half]

/-- The bound in terms of the full residue modulus and the Euler factors. -/
theorem few_hits_relative (m : ι → ℕ) (K : ℕ) :
    (((univ : Finset (∀ i, Fin (m i + 1))).filter fun x => hits m x ≤ K).card : ℚ) ≤
      2 ^ K * (∏ i, ((m i : ℚ)+1)) * ∏ i, (1 - 1 / (2 * ((m i : ℚ)+1))) := by
  refine (few_hits m K).trans_eq ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have h : (m i : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end UnitaryFiniteSieve

#print axioms UnitaryFiniteSieve.few_hits_relative
