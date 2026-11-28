import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

namespace EffectiveGap
open Finset

/-- An explicit common denominator bound for the gap to 2. -/
def B : ℕ → ℕ
  | 0 => 1
  | k+1 => (4*B k)^(k+1)

theorem B_pos (k : ℕ) : 0 < B k := by
  induction k with
  | zero => decide
  | succ k ih => dsimp [B]; positivity

theorem B_grow (k : ℕ) : 4*B k ≤ B (k+1) := by
  change 4*B k ≤ (4*B k)^(k+1)
  simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < 4*B k by have := B_pos k; omega)
    (show 1 ≤ k+1 by omega)

/-- Strict separation follows from the integer numerator and denominator. -/
theorem denominator_gap {α : Type*} (S : Finset α) (d : α → ℕ)
    (hd : ∀ i ∈ S, 0 < d i) (h : (∏ i ∈ S, (1 + 1/(d i : ℚ))) < 2) :
    (∏ i ∈ S, (1 + 1/(d i : ℚ))) + 1/((∏ i ∈ S, d i : ℕ) : ℚ) ≤ 2 := by
  classical
  let D := ∏ i ∈ S, d i
  let N := ∏ i ∈ S, (d i + 1)
  let P := ∏ i ∈ S, (1 + 1/(d i : ℚ))
  have hd0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i hi => (hd i hi).ne')
  have hdP : (0:ℚ) < D := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have he : P*(D:ℚ) = N := by
    dsimp [D,N,P]
    push_cast
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hh : (d i : ℚ) ≠ 0 := by exact_mod_cast (hd i hi).ne'
    field_simp
  have hP : P < 2 := h
  have hND : (N:ℚ) < 2*(D:ℚ) := he ▸ mul_lt_mul_of_pos_right hP hdP
  have hNDn : N < 2*D := by exact_mod_cast hND
  have hND1 : (N:ℚ)+1 ≤ 2*(D:ℚ) := by exact_mod_cast (show N+1 ≤ 2*D by omega)
  change P+1/(D:ℚ) ≤ 2
  apply le_of_mul_le_mul_right _ hdP
  rw [add_mul, div_mul_cancel₀ _ hdP.ne', he]
  exact hND1

/-- The explicit bound works uniformly for any finite collection of at most k positive
integer denominators, including repetitions. -/
theorem finite_product_gap {α : Type*} (k : ℕ) (S : Finset α) (d : α → ℕ)
    (hk : S.card ≤ k) (hd : ∀ i ∈ S, 0 < d i)
    (h : (∏ i ∈ S, (1 + 1/(d i : ℚ))) < 2) :
    (∏ i ∈ S, (1 + 1/(d i : ℚ))) + 1/(B k : ℚ) ≤ 2 := by
  classical
  induction k generalizing S with
  | zero =>
    have hz : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    norm_num [B]
  | succ k ih =>
    have hB : (0:ℚ) < B k := by exact_mod_cast B_pos k
    have hg : (4:ℚ)*B k ≤ B (k+1) := by exact_mod_cast B_grow k
    by_cases hbig : ∃ i ∈ S, 4*B k ≤ d i
    · obtain ⟨i,hi,hdb⟩ := hbig
      let P := ∏ j ∈ S.erase i, (1 + 1/(d j : ℚ))
      have hd' := hd i hi
      have hdR : (0:ℚ) < d i := by exact_mod_cast hd'
      have hdbR : (4:ℚ)*B k ≤ d i := by exact_mod_cast hdb
      have hp0 : 0 ≤ P := Finset.prod_nonneg (fun _ _ => by positivity)
      have he : (∏ j ∈ S, (1 + 1/(d j : ℚ))) = (1+1/(d i : ℚ))*P :=
        (Finset.mul_prod_erase _ _ hi).symm
      have hP : P < 2 := by
        rw [he] at h
        nlinarith only [h,mul_nonneg (show (0:ℚ) ≤ 1/(d i : ℚ) by positivity) hp0]
      have hpG : P + 1/(B k : ℚ) ≤ 2 := ih (S.erase i)
        (by rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ⟨i,hi⟩; omega)
        (fun j hj => hd j (Finset.mem_erase.mp hj).2) hP
      have hfrac : P/(d i : ℚ) ≤ 2/((4:ℚ)*B k) := by
        calc P/(d i : ℚ) ≤ 2/(d i : ℚ) := by gcongr
             _ ≤ 2/((4:ℚ)*B k) := by gcongr
      have hnew := one_div_le_one_div_of_le (show 0 < (4:ℚ)*B k by positivity) hg
      rw [he]
      have hfrac' : 2/((4:ℚ)*B k) + 1/((4:ℚ)*B k) ≤ 1/(B k:ℚ) := by
        field_simp
        linarith
      change (1+1/(d i:ℚ))*P + 1/(B (k+1):ℚ) ≤ 2
      calc _ = P + P/(d i:ℚ) + 1/(B (k+1):ℚ) := by ring
           _ ≤ P + 1/(B k : ℚ) := by linarith
           _ ≤ 2 := hpG
    · have hD : (∏ i ∈ S, d i) ≤ B (k+1) := by
        calc _ ≤ ∏ _i ∈ S, (4*B k) := Finset.prod_le_prod'
               (fun i hi => le_of_lt (lt_of_not_ge (fun hdi => hbig ⟨i,hi,hdi⟩)))
             _ = (4*B k)^S.card := by simp
             _ ≤ B (k+1) := Nat.pow_le_pow_right (by have := B_pos k; omega) hk
      have hDp : (0:ℚ) < ((∏ i ∈ S, d i : ℕ):ℚ) := by
        exact_mod_cast Finset.prod_pos hd
      have hDq : ((∏ i ∈ S, d i : ℕ):ℚ) ≤ (B (k+1):ℚ) := by exact_mod_cast hD
      exact (add_le_add le_rfl (one_div_le_one_div_of_le hDp hDq)).trans (denominator_gap S d hd h)


theorem B_mono : Monotone B := by
  apply monotone_nat_of_le_succ
  intro k
  have h := B_grow k; omega

/-- Remove the factor indexed by i to bound that denominator explicitly,
even when the full product is exactly 2. -/
theorem finite_product_radius {α : Type*} (k : ℕ) (S : Finset α) (d : α → ℕ)
    (hk : S.card ≤ k) (hd : ∀ i ∈ S, 0 < d i)
    (h : (∏ i ∈ S, (1 + 1/(d i : ℚ))) = 2) :
    ∀ i ∈ S, d i + 1 ≤ 2*B k := by
  classical
  intro i hi
  let P := ∏ j ∈ S.erase i, (1 + 1/(d j : ℚ))
  have hdR : (0:ℚ) < d i := by exact_mod_cast hd i hi
  have he : (1+1/(d i : ℚ))*P = 2 := (Finset.mul_prod_erase _ _ hi).trans h
  have he' : ((d i:ℚ)+1)*P = 2*(d i:ℚ) := by
    field_simp at he
    linarith
  have hP : P < 2 := by
    by_contra! hp
    have hx := mul_le_mul_of_nonneg_left hp (show 0 ≤ (d i:ℚ)+1 by positivity)
    linarith
  have hgap : P + 1/(B k : ℚ) ≤ 2 := finite_product_gap k (S.erase i) d
    ((Finset.card_le_card (Finset.erase_subset i S)).trans hk)
    (fun j hj => hd j (Finset.mem_erase.mp hj).2) hP
  have hg := mul_le_mul_of_nonneg_left hgap (show 0 ≤ (d i:ℚ)+1 by positivity)
  rw [mul_add,he'] at hg
  have hx : ((d i:ℚ)+1)/(B k:ℚ) ≤ 2 := by
    rw [div_eq_mul_inv]; simp only [one_div] at hg; linarith
  have hB : (0:ℚ) < B k := by exact_mod_cast B_pos k
  exact_mod_cast (div_le_iff₀ hB).mp hx

/-- The integer product of the denominators of an exact representation has
an explicit search radius depending only on the number of factors. -/
theorem integer_product_radius {α : Type*} (k : ℕ) (S : Finset α) (d : α → ℕ)
    (hk : S.card ≤ k) (hd : ∀ i ∈ S, 0 < d i)
    (h : (∏ i ∈ S, (1 + 1/(d i : ℚ))) = 2) :
    (∏ i ∈ S, d i) ≤ (2*B k)^k := by
  have hr := finite_product_radius k S d hk hd h
  calc _ ≤ ∏ _i ∈ S, (2*B k) := Finset.prod_le_prod' (fun i hi => by have := hr i hi; omega)
       _ = (2*B k)^S.card := by simp
       _ ≤ _ := Nat.pow_le_pow_right (by have := B_pos k; omega) hk

end EffectiveGap

namespace Effective607
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)
-- The following standard project identities are reproduced from @adammcarter
-- (the root reduction and PR 15966) and @Dugongue (PR 6906).
theorem card_odd_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := h.2
  have h1 := prod_eq_two_mul h
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  omega

theorem card_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ padicValNat 2 n + 2 := by
  have hT := card_odd_primeFactors_le h
  have hsub : n.primeFactors ⊆ insert 2 (n.primeFactors.filter (fun p => p ≠ 2)) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, h2⟩)
  calc n.primeFactors.card
      ≤ (insert 2 (n.primeFactors.filter (fun p => p ≠ 2))).card := Finset.card_le_card hsub
    _ ≤ (n.primeFactors.filter (fun p => p ≠ 2)).card + 1 := Finset.card_insert_le _ _
    _ ≤ padicValNat 2 n + 2 := by omega

theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

theorem weight_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
      ∏ q ∈ n.primeFactors.erase 2, (1 + 1 / (q : ℚ) ^ n.factorization q) = 2 := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hE : ((∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) : ℕ) : ℚ) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul h
  have hN : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn
  push_cast at hE hN
  have hpos : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have key : ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
    calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p)
        = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) :=
          Finset.prod_congr rfl fun p hp => by rw [add_div, div_self (hpos p hp), add_comm]
      _ = (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) /
            ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by rw [Finset.prod_div_distrib]
      _ = 2 := by rw [hE, hN, mul_div_assoc, div_self hn', mul_one]
  rwa [← Finset.mul_prod_erase _ _ h2pf] at key


/-- A growing lower bound on the repeated primes makes their combined
abundancy contribution tend to one, at an explicit rate. -/
theorem repeated_product_bound {S : Finset ℕ} {d : ℕ → ℕ}
    (hd : ∀ p ∈ S, (S.card+3)^2 ≤ d p) :
    (∏ p ∈ S, (1+1/(d p:ℚ))) ≤ 1+1/((S.card:ℚ)+2) := by
  let s : ℚ := S.card
  let P : ℚ := ∏ p ∈ S, (1+1/(d p:ℚ))
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ => by positivity
  have sum_le : (∑ p ∈ S, 1/(d p:ℚ)) ≤ 1/(s+3) := by
    calc _ ≤ ∑ _p ∈ S, 1/(s+3)^2 := by
            apply Finset.sum_le_sum
            intro p hp
            apply one_div_le_one_div_of_le (by positivity)
            dsimp [s]
            exact_mod_cast hd p hp
         _ = s / (s+3)^2 := by simp [s,div_eq_mul_inv]
         _ ≤ 1/(s+3) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
  have haux := one_sub_sum_mul_prod_le S (fun p => 1/(d p:ℚ)) (fun _ _ => by positivity)
  change (1-_) * P ≤ 1 at haux
  have key : (1-1/(s+3))*P ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hP).trans haux
  change P ≤ 1+1/(s+2)
  have h3 : 0<s+3 := by linarith
  have h2 : 0<s+2 := by linarith
  field_simp at key ⊢
  nlinarith

/-- If both the dyadic denominator and the size of the repeated support
reach 8B, the two missing product factors cannot bridge the gap 1/B. -/
theorem cannot_bridge {b u s R Q : ℚ} (hb : 1 ≤ b) (hu : 8*b ≤ u) (hs : 8*b ≤ s)
    (hR : R ≤ 1+1/(s+2)) (hR0 : 0 ≤ R) (hQ : Q+1/b ≤ 2) (hQ0 : 0 ≤ Q)
    (hE : (1+1/u)*R*Q=2) : False := by
  let f : ℚ := 1+1/(8*b)
  have bf : 0<8*b := by linarith
  have hf : 0≤f := by dsimp [f]; positivity
  have up : 1+1/u ≤ f := add_le_add_right (one_div_le_one_div_of_le bf hu) _
  have rp : R ≤ f := hR.trans (add_le_add_right (one_div_le_one_div_of_le bf (by linarith)) _)
  have h1 := mul_le_mul up rp hR0 hf
  have h2 := mul_le_mul h1 (show Q ≤ 2-1/b by linarith) hQ0 (mul_nonneg hf hf)
  rw [hE] at h2
  dsimp [f] at h2
  have bpos : 0<b := by linarith
  field_simp at h2
  nlinarith [sq_nonneg b]

end Effective607

namespace Effective607

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)

/-- A computable search radius using only the number of simple odd primes.
The repeated primes are required to be at least three more than their count. -/
theorem explicit_radius {n M : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ p ∈ S, S.card+3 ≤ p)
    (hM : ((n.primeFactors.erase 2) \ S).card ≤ M) :
    let K := M+8*EffectiveGap.B M+2
    n.primeFactors.card ≤ K ∧ 2^padicValNat 2 n+1 ≤ 2*EffectiveGap.B K ∧
      n ≤ (2*EffectiveGap.B K)^K := by
  classical
  let D (p : ℕ) := p^n.factorization p
  let f (p : ℕ) := 1+1/(D p : ℚ)
  let P := n.primeFactors.erase 2
  let T := P \ S
  let u := D 2
  let Q := ∏ p ∈ T, f p
  let R := ∏ p ∈ S, f p
  let K := M+8*EffectiveGap.B M+2
  have u0 : 0<u := Nat.pow_pos (by decide)
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have hsub : S ⊆ P := by
    intro p hp
    obtain ⟨pr,h2p,hd⟩ := (hs p).mp hp
    exact Finset.mem_erase.mpr ⟨h2p,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans hd,h.2.ne'⟩⟩
  have ds (p : ℕ) (hp : p ∈ n.primeFactors) : 0<D p :=
    Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos
  have f1 (p : ℕ) : (1:ℚ) ≤ f p := by dsimp [f]; exact le_add_of_nonneg_right (by positivity)
  have hR1 : 1≤R := Finset.one_le_prod (fun p _ => f1 p)
  have hQ1 : 1≤Q := Finset.one_le_prod (fun p _ => f1 p)
  have hw : (1+1/(u:ℚ))*(∏ p ∈ P, f p)=2 := by
    dsimp [u,D,P,f]
    push_cast
    exact weight_eq h
  have hE : (1+1/(u:ℚ))*R*Q=2 := by
    change _ * (∏ p ∈ S, f p) * (∏ p ∈ P \ S, f p) = 2
    rw [mul_assoc,mul_comm (∏ p ∈ S, f p),Finset.prod_sdiff hsub]
    exact hw
  have Qlt : Q<2 := by
    have step := mul_le_mul_of_nonneg_right hR1 (show 0 ≤ Q by linarith)
    rw [one_mul] at step
    have multi : 0 < (1/(u:ℚ))*(R*Q) := by
      have U : (0:ℚ)<u := by exact_mod_cast u0
      positivity
    nlinarith
  have hgap : Q+1/(EffectiveGap.B M:ℚ) ≤ 2 :=
    EffectiveGap.finite_product_gap M T D hM
      (fun p hp => ds p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1)) Qlt
  have Rbd : R ≤ 1+1/((S.card:ℚ)+2) := by
    apply repeated_product_bound
    intro p hp
    obtain ⟨hpp,_,hd⟩ := (hs p).mp hp
    have he := (hpp.pow_dvd_iff_le_factorization h.2.ne').mp hd
    exact (Nat.pow_le_pow_left (hmin p hp) 2).trans
      (Nat.pow_le_pow_right hpp.pos he)
  have hKM : n.primeFactors.card ≤ K := by
    by_cases small : u < 8*EffectiveGap.B M
    · have a_le : n.factorization 2 ≤ u := Nat.le_of_lt (Nat.lt_two_pow_self)
      have := card_primeFactors_le h
      rw [←fact2_eq n] at this
      dsimp [K]
      omega
    · have hSsmall : S.card < 8*EffectiveGap.B M := by
        by_contra! large
        apply cannot_bridge (b := (EffectiveGap.B M:ℚ)) (s := (S.card:ℚ))
          (u := (u:ℚ)) (Q := Q) (R := R) _ _ _ Rbd (by linarith) hgap (by linarith) hE
        · exact_mod_cast EffectiveGap.B_pos M
        · exact_mod_cast (Nat.le_of_not_gt small)
        · exact_mod_cast large
      have ac : T.card+S.card=P.card := Finset.card_sdiff_add_card_eq_card hsub
      have de : P.card+1=n.primeFactors.card := Finset.card_erase_add_one h2
      dsimp [K]
      change T.card ≤ M at hM
      omega
  have E : (∏ p ∈ n.primeFactors, (1+1/(D p:ℚ)))=2 :=
    (Finset.mul_prod_erase n.primeFactors f h2).symm.trans hw
  have twoBound := EffectiveGap.finite_product_radius K n.primeFactors D hKM ds E 2 h2
  have total := EffectiveGap.integer_product_radius K n.primeFactors D hKM ds E
  have eqn : (∏ p ∈ n.primeFactors, D p)=n := prod_primeFactors_pow_self h.2.ne'
  rw [eqn] at total
  change 2^n.factorization 2+1 ≤ 2*EffectiveGap.B K at twoBound
  rw [fact2_eq n] at twoBound
  exact ⟨hKM,twoBound,total⟩

end Effective607

namespace CoreMinimum607

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

/-- Every power of two dividing the product of the simple rows divides (2n). -/
theorem simple_charge_bound {n k : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (hs : ∀ p ∈ T, n.factorization p = 1)
    (hc : 2 ^ k ∣ ∏ p ∈ T, (1 + p)) :
    k ≤ padicValNat 2 n + 1 := by
  have hsub : T ⊆ n.primeFactors := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hs p hp]
    decide
  have he : (∏ p ∈ T, (1 + p)) = ∏ p ∈ T, (1 + p ^ n.factorization p) :=
    Finset.prod_congr rfl fun p hp => by rw [hs p hp, pow_one]
  have hd : 2 ^ k ∣ 2 * n := by
    rw [← prod_eq_two_mul hu]
    rw [he] at hc
    exact hc.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hn := hu.2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hd
  rw [padicValNat.mul (by norm_num) hn.ne', padicValNat_self] at hle
  omega

/-- The six simple primes forced in the 607 branch already exclude (v_2(n)=16). -/
theorem six_min {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p ∈ ({3, 5, 7, 19, 31, 607} : Finset ℕ), n.factorization p = 1) :
    17 ≤ padicValNat 2 n := by
  have hb := simple_charge_bound (k := 18) hu _ hs (by decide)
  omega

theorem seven_min {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), n.factorization p = 1) :
    22 ≤ padicValNat 2 n := by
  have hb := simple_charge_bound (k := 23) hu _ hs (by decide)
  omega

theorem six_min_48 {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p ∈ ({3, 5, 7, 19, 31, 607} : Finset ℕ), n.factorization p = 1)
    (h16 : 16 ∣ padicValNat 2 n) (h64 : padicValNat 2 n % 64 ≠ 32) :
    48 ≤ padicValNat 2 n := by
  have := six_min hu hs
  omega

end CoreMinimum607

#print axioms Effective607.explicit_radius
#print axioms CoreMinimum607.six_min_48
