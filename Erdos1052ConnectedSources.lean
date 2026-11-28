import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Multiplicity
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

namespace ParityComponent

private theorem sum_even {α : Type*} (S : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ S, f x % 2 = 0) : (∑ x ∈ S, f x) % 2 = 0 := by
  rw [Finset.sum_nat_mod, Finset.sum_eq_zero h]
  rfl

/-- If all column sums are even, each set of columns has even total incidence.
One row of odd restricted weight therefore forces a different such row. -/
theorem other_odd_row {α β : Type*} (R : Finset α) (Q : Finset β) (w : α → β → ℕ)
    {s : α} (hs : s ∈ R) (hcol : ∀ j ∈ Q, (∑ i ∈ R, w i j) % 2 = 0)
    (hroot : (∑ j ∈ Q, w s j) % 2 = 1) :
    ∃ i ∈ R, i ≠ s ∧ (∑ j ∈ Q, w i j) % 2 = 1 := by
  classical
  have htot : (∑ i ∈ R, ∑ j ∈ Q, w i j) % 2 = 0 := by
    rw [Finset.sum_comm]
    exact sum_even Q _ hcol
  by_contra h
  have he (i) (hi : i ∈ R.erase s) : (∑ j ∈ Q, w i j) % 2 = 0 := by
    obtain ⟨hin,him⟩ := Finset.mem_erase.mp hi
    have hno : (∑ j ∈ Q, w i j) % 2 ≠ 1 := fun hh => h ⟨i,him,hin,hh⟩
    omega
  have hrest := sum_even (R.erase s) _ he
  rw [← Finset.add_sum_erase R _ hs] at htot
  omega

/-- Even entries outside a subset do not change a row's parity. -/
theorem parity_on_subset {β : Type*} [DecidableEq β] {C Q : Finset β} (hQC : Q ⊆ C)
    (f : β → ℕ) (htail : ∀ j ∈ C \ Q, f j % 2 = 0) :
    (∑ j ∈ C, f j) % 2 = (∑ j ∈ Q, f j) % 2 := by
  have he := sum_even (C \ Q) f htail
  have hadd := Finset.sum_sdiff (f := f) hQC
  omega

/-- A set of columns closed under the neighbors of every globally even row
it meets cannot isolate a single odd source. Edges record odd entries.
When Q is the column part of a connected component, closure is automatic. -/
theorem other_odd_row_of_closed_cut {α β : Type*} [DecidableEq β]
    (R : Finset α) {C Q : Finset β} (hQC : Q ⊆ C) (w : α → β → ℕ) {s : α}
    (hs : s ∈ R) (hcol : ∀ j ∈ Q, (∑ i ∈ R, w i j) % 2 = 0)
    (hroot : (∑ j ∈ Q, w s j) % 2 = 1)
    (hclosed : ∀ i ∈ R, (∑ j ∈ C, w i j) % 2 = 0 → (∃ j ∈ Q, w i j % 2 = 1) →
      ∀ j ∈ C \ Q, w i j % 2 = 0) :
    ∃ i ∈ R, i ≠ s ∧ (∑ j ∈ C, w i j) % 2 = 1 ∧ ∃ j ∈ Q, w i j % 2 = 1 := by
  obtain ⟨i,hi,his,hodd⟩ := other_odd_row R Q w hs hcol hroot
  have hit : ∃ j ∈ Q, w i j % 2 = 1 := by
    by_contra h
    have he := sum_even Q (w i) (by
      intro j hj
      have hn : w i j % 2 ≠ 1 := fun hjj => h ⟨j,hj,hjj⟩
      omega)
    omega
  refine ⟨i,hi,his,?_,hit⟩
  by_contra h
  have h0 : (∑ j ∈ C, w i j) % 2 = 0 := by omega
  have := parity_on_subset hQC (w i) (hclosed i hi h0 hit)
  omega

end ParityComponent

#print axioms ParityComponent.other_odd_row_of_closed_cut

namespace ParityComponent

/-- Two rows are adjacent when an odd entry in the same column belongs to both. -/
def ShareOddColumn {α β : Type*} (R : Finset α) (C : Finset β)
    (w : α → β → ℕ) (i k : α) : Prop :=
  i ∈ R ∧ k ∈ R ∧ ∃ j ∈ C, w i j % 2 = 1 ∧ w k j % 2 = 1

/-- Every row of odd total weight can reach another such row along shared
odd-weight columns, provided that each column has even total weight. -/
theorem connected_odd_partner {α β : Type*} (R : Finset α) (C : Finset β)
    (w : α → β → ℕ) {s : α} (hs : s ∈ R)
    (hcol : ∀ j ∈ C, (∑ i ∈ R, w i j) % 2 = 0)
    (hroot : (∑ j ∈ C, w s j) % 2 = 1) :
    ∃ i ∈ R, i ≠ s ∧ (∑ j ∈ C, w i j) % 2 = 1 ∧
      Relation.ReflTransGen (ShareOddColumn R C w) s i := by
  classical
  let reach := Relation.ReflTransGen (ShareOddColumn R C w) s
  let Q := C.filter fun j => ∃ i ∈ R, reach i ∧ w i j % 2 = 1
  have sub : Q ⊆ C := Finset.filter_subset ..
  have hit_reaches {i : α} (hi : i ∈ R) (hit : ∃ j ∈ Q, w i j % 2 = 1) : reach i := by
    obtain ⟨j,hj,hij⟩ := hit
    obtain ⟨hjC,k,hk,hr,hkj⟩ := Finset.mem_filter.mp hj
    exact Relation.ReflTransGen.tail hr ⟨hk,hi,j,hjC,hkj,hij⟩
  have outside {i : α} (hi : i ∈ R) (hr : reach i) (j : β) (hj : j ∈ C \ Q) :
      w i j % 2 = 0 := by
    obtain ⟨hjC,hjQ⟩ := Finset.mem_sdiff.mp hj
    have hne : w i j % 2 ≠ 1 := fun ho => hjQ
      (Finset.mem_filter.mpr ⟨hjC,i,hi,hr,ho⟩)
    omega
  have hsQ : (∑ j ∈ Q, w s j) % 2 = 1 :=
    (parity_on_subset sub _ (outside hs Relation.ReflTransGen.refl)).symm.trans hroot
  obtain ⟨i,hi,his,hval,hit⟩ := other_odd_row_of_closed_cut R sub w hs
    (fun j hj => hcol j (sub hj)) hsQ (fun _ hi _ hit => outside hi (hit_reaches hi hit))
  exact ⟨i,hi,his,hval,hit_reaches hi hit⟩

end ParityComponent
#print axioms ParityComponent.connected_odd_partner

namespace SuccessorParity

/-- Modulo 3, the prime factors in class 2 contribute one sign per occurrence. -/
theorem mod_three_mass {m : ℕ} (h3 : m % 3 ≠ 0) :
    m ≡ 2 ^ (∑ r ∈ m.primeFactors.filter (fun r => r % 3 = 2), m.factorization r) [MOD 3] := by
  classical
  have hn : m ≠ 0 := by rintro rfl; exact h3 rfl
  let v (r : ℕ) := m.factorization r
  let T := m.primeFactors.filter (fun r => r % 3 = 2)
  let U := m.primeFactors.filter (fun r => ¬ r % 3 = 2)
  have ht : (∏ r ∈ T, r ^ v r) ≡ (∏ r ∈ T, 2 ^ v r) [MOD 3] := by
    apply Nat.ModEq.prod
    intro r hr
    exact (show r ≡ 2 [MOD 3] from (Finset.mem_filter.mp hr).2).pow _
  have hu : (∏ r ∈ U, r ^ v r) ≡ 1 [MOD 3] := by
    apply Nat.ModEq.prod_one
    intro r hr
    obtain ⟨hmem,hother⟩ := Finset.mem_filter.mp hr
    have hz : r % 3 ≠ 0 := fun h => h3 <| Nat.mod_eq_zero_of_dvd <|
      (Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hmem)
    have h1 : r ≡ 1 [MOD 3] := by change r % 3 = 1; omega
    simpa using h1.pow (v r)
  have h := ht.mul hu
  rw [mul_one, Finset.prod_pow_eq_pow_sum] at h
  change (∏ r ∈ m.primeFactors with r % 3 = 2, r ^ v r) *
    (∏ r ∈ m.primeFactors with ¬ r % 3 = 2, r ^ v r) ≡ _ [MOD 3] at h
  rw [Finset.prod_filter_mul_prod_filter_not] at h
  simpa only [v, T, ← Nat.prod_primeFactors_pow_factorization hn] using h

theorem residue_two_mass_iff {m : ℕ} (h3 : m % 3 ≠ 0) :
    m % 3 = 2 ↔ (∑ r ∈ m.primeFactors.filter (fun r => r % 3 = 2), m.factorization r) % 2 = 1 := by
  let t := ∑ r ∈ m.primeFactors.filter (fun r => r % 3 = 2), m.factorization r
  change m % 3 = 2 ↔ t % 2 = 1
  have h : m ≡ 2 ^ t [MOD 3] := mod_three_mass h3
  have hpow : ((2 : ℕ)^2) ^ (t/2) ≡ 1 [MOD 3] := by
    simpa using (show (2 : ℕ)^2 ≡ 1 [MOD 3] by decide).pow (t/2)
  by_cases he : t % 2 = 0
  · rw [show t = 2*(t/2) by omega, pow_mul] at h
    have h1 : m % 3 = 1 := h.trans hpow
    omega
  · rw [show t = 2*(t/2)+1 by omega, pow_succ, pow_mul] at h
    have h2 : m % 3 = 2 := h.trans (hpow.mul_right 2)
    omega

theorem residue_two_mass {m : ℕ} (hm : m % 3 = 2) :
    (∑ r ∈ m.primeFactors.filter (fun r => r % 3 = 2), m.factorization r) % 2 = 1 :=
  (residue_two_mass_iff (by omega)).mp hm

/-- An integer congruent to 2 modulo 3 has a prime in that same class with odd valuation. -/
theorem exists_odd_valuation {m : ℕ} (hm : m % 3 = 2) :
    ∃ r, r.Prime ∧ r % 3 = 2 ∧ r ∣ m ∧ m.factorization r % 2 = 1 := by
  classical
  by_contra hx
  have hdiv : 2 ∣ ∑ r ∈ m.primeFactors.filter (fun r => r % 3 = 2), m.factorization r := by
    apply Finset.dvd_sum
    intro r hr
    obtain ⟨hrm,hr3⟩ := Finset.mem_filter.mp hr
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hrm
    apply Nat.dvd_of_mod_eq_zero
    by_contra he
    exact hx ⟨r,hpr,hr3,hd,by omega⟩
  have hm' := residue_two_mass hm
  have := Nat.mod_eq_zero_of_dvd hdiv
  omega

/-- When 2 occurs to positive even valuation in q+1, some odd residual prime
occurs to odd valuation. The factors 4 and r together divide q+1. -/
theorem forced_odd_valuation {q : ℕ} (hq : q % 3 = 1)
    (hpos : 0 < (q+1).factorization 2) (heven : (q+1).factorization 2 % 2 = 0) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ r % 3 = 2 ∧ r ∣ q+1 ∧
      (q+1).factorization r % 2 = 1 ∧ 4*r ≤ q+1 := by
  obtain ⟨r, hr, h3, hd, hv⟩ := exists_odd_valuation (m := q+1) (by omega)
  have hr2 : r ≠ 2 := by rintro rfl; omega
  have h4 : 4 ∣ q+1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : q+1 ≠ 0)).mpr
      (by omega : 2 ≤ (q+1).factorization 2)
  have hcop : Nat.Coprime 4 r := ((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm).pow_left 2
  exact ⟨r, hr, hr2, h3, hd, hv, Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h4 hd)⟩

end SuccessorParity
#print axioms SuccessorParity.forced_odd_valuation

namespace SuccessorParity

theorem odd_successor_dichotomy {q e r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (he : Odd e) (hd : r ∣ q+1) (hv : (q+1).factorization r % 2 = 1) :
    (1+q^e).factorization r % 2 = 1 ∨ (e.factorization r % 2 = 1 ∧ r ∣ e) := by
  letI : Fact r.Prime := ⟨hr⟩
  have hn : ¬r∣q := by
    intro h
    have h1 : r ∣ 1 := (Nat.dvd_add_iff_right h).mpr hd
    have := Nat.le_of_dvd (by decide : 0 < 1) h1
    have := hr.two_le
    omega
  have hlte : (1+q^e).factorization r = (q+1).factorization r + e.factorization r := by
    simpa only [one_pow, Nat.factorization_def _ hr, Nat.add_comm 1 (q^e)] using
      (padicValNat.pow_add_pow (hr.odd_of_ne_two hr2) hd hn (n := e) he)
  by_cases h : (1+q^e).factorization r % 2 = 1
  · exact Or.inl h
  · exact Or.inr ⟨by omega,Nat.dvd_of_factorization_pos (by omega)⟩

end SuccessorParity
#print axioms SuccessorParity.odd_successor_dichotomy

namespace UnitaryParity
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- A prime-power source with odd exponent has the same 2-adic weight as its base plus one. -/
theorem odd_weight {q e : ℕ} (hq : q % 2 = 1) (he : e % 2 = 1) :
    (1 + q ^ e).factorization 2 = (q + 1).factorization 2 := by
  obtain ⟨Q,hQ,hmod⟩ := exists_quot_mod (z := q) (Nat.odd_iff.mpr he)
  have hm : Q ≡ e [MOD (q+1)] := hmod
  have h2 : 2 ∣ q + 1 := by omega
  have hQE : Q % 2 = e % 2 := hm.of_dvd h2
  have hn : Q ≠ 0 := by omega
  have hz : Q.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  rw [hQ,Nat.factorization_mul (by omega) hn,Finsupp.add_apply,hz,add_zero]

/-- For every odd base, an even exponent contributes exactly one factor of two. -/
theorem even_weight {q e : ℕ} (hq : q % 2 = 1) (he : e % 2 = 0) :
    (1 + q ^ e).factorization 2 = 1 := by
  obtain ⟨k,rfl⟩ := Nat.even_iff.mpr he
  obtain ⟨t, ht⟩ := (Nat.odd_iff.mpr hq).pow (n := k)
  have hbreak : 1 + q ^ (k+k) = 2*(2*t^2+2*t+1) := by rw [pow_add,ht]; ring
  have ho : ¬ 2 ∣ 2*t^2+2*t+1 := by omega
  rw [hbreak, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ho, add_zero, Nat.Prime.factorization_self Nat.prime_two]

end UnitaryParity
#print axioms UnitaryParity.odd_weight
#print axioms UnitaryParity.even_weight

namespace UnitaryParity
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-- Odd prime divisors of n in the negative residue class modulo 3. -/
def negCols (n : ℕ) := n.primeFactors.filter fun p => p ≠ 2 ∧ p % 3 = 2

/-- Multiplicity of r in the unitary-divisor-sum factor supplied by p. -/
def sourceWeight (n p r : ℕ) := (1 + p ^ n.factorization p).factorization r

theorem column_sum {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) {r : ℕ} (hr : r ≠ 2) :
    ∑ p ∈ n.primeFactors, sourceWeight n p r = n.factorization r := by
  have h := congrArg (fun x : ℕ => x.factorization r) (prod_eq_two_mul hu)
  have h2 : (2:ℕ).factorization r = 0 := by simp [Nat.Prime.factorization Nat.prime_two, hr.symm]
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization r = (2*n).factorization r at h
  rw [Nat.factorization_prod_apply (g := fun p => 1 + p ^ n.factorization p) (fun _ _ => by omega),
    Nat.factorization_mul (by decide : 2 ≠ 0) hu.2.ne', Finsupp.add_apply, h2, zero_add] at h
  exact h

/-- Omitting 2 from the set of primes congruent to 2 mod 3 subtracts exactly its own valuation. -/
theorem row_parity {n p : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hm : (1 + p ^ n.factorization p) % 3 = 2) :
    (sourceWeight n p 2 + ∑ r ∈ negCols n, sourceWeight n p r) % 2 = 1 := by
  classical
  let m := 1 + p ^ n.factorization p
  let T := m.primeFactors.filter (fun r => r % 3 = 2)
  have hsub : T ⊆ insert 2 (negCols n) := by
    intro r hr
    obtain ⟨hrm,hr3⟩ := Finset.mem_filter.mp hr
    by_cases hr2 : r = 2
    · simp [hr2]
    · have hrp := Nat.prime_of_mem_primeFactors hrm
      have hdn := dvd_of_dvd_two_mul (cop2 hrp hr2)
        (dvd_two_mul_of_src hu hp (Nat.dvd_of_mem_primeFactors hrm))
      exact Finset.mem_insert_of_mem <| Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hrp,hdn,hu.2.ne'⟩,hr2,hr3⟩
  have hsum : ∑ r ∈ T, m.factorization r = ∑ r ∈ insert 2 (negCols n), m.factorization r := by
    apply Finset.sum_subset hsub
    intro r hr hnr
    have hr3 : r % 3 = 2 := by
      rcases Finset.mem_insert.mp hr with h | h
      · subst r; decide
      · exact (Finset.mem_filter.mp h).2.2
    have hnot : r ∉ m.primeFactors := fun h => hnr <| Finset.mem_filter.mpr ⟨h,hr3⟩
    exact Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hnot)
  have htwo : 2 ∉ negCols n := by simp [negCols]
  rw [Finset.sum_insert htwo] at hsum
  have h := SuccessorParity.residue_two_mass hm
  change (∑ r ∈ T, m.factorization r) % 2 = 1 at h
  rwa [hsum] at h

/-- The class-2-prime component of the source 2 contains an odd-exponent prime q
whose successor has strictly positive, even 2-adic valuation. -/
theorem connected_donor {n : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3 : ¬3 ∣ n) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q % 3 = 1 ∧ n.factorization q % 2 = 1 ∧
      0 < (q+1).factorization 2 ∧ (q+1).factorization 2 % 2 = 0 ∧
      Relation.ReflTransGen (ParityComponent.ShareOddColumn n.primeFactors (negCols n) (sourceWeight n)) 2 q ∧
      ∃ r ∈ S, r % 3 = 2 ∧ r ∣ q+1 ∧ (q+1).factorization r % 2 = 1 ∧ 4*r ≤ q+1 := by
  classical
  obtain ⟨_,_,_,he2,_,_,_,_,_,_⟩ := branch_none hu hS h3
  have hn := hu.2.ne'
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hu,hn⟩
  have hres (p) (hp : p ∈ n.primeFactors) : (1 + p ^ n.factorization p) % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := fun hh => h3 ((Nat.dvd_of_mod_eq_zero hh).trans (Nat.dvd_of_mem_primeFactors hp))
    rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h
    · have := pmod_one (e := n.factorization p) h; omega
    · have := pmod_two_even h (he2 p hp h); omega
  have hcols (r) (hr : r ∈ negCols n) : (∑ p ∈ n.primeFactors, sourceWeight n p r) % 2 = 0 := by
    obtain ⟨hrn,hr2,hr3⟩ := Finset.mem_filter.mp hr
    rw [column_sum hu hr2]; exact he2 r hrn hr3
  have he := fact_pos h2
  have he2d : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
  have hroot0 : sourceWeight n 2 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hroot := row_parity hu h2 (hres 2 h2)
  rw [hroot0,zero_add] at hroot
  obtain ⟨q,hq,hq2,hodd,hreach⟩ := ParityComponent.connected_odd_partner _ _ _ h2 hcols hroot
  have hrow := row_parity hu hq (hres q hq)
  have hwe : (1+q^n.factorization q).factorization 2 % 2 = 0 := by
    change ((1+q^n.factorization q).factorization 2 + _) % 2 = 1 at hrow
    omega
  have hqo := (Nat.Prime.mod_two_eq_one_iff_ne_two (Nat.prime_of_mem_primeFactors hq)).mpr hq2
  have hod : n.factorization q % 2 = 1 := by
    by_contra! hz
    have h := even_weight hqo (show n.factorization q % 2 = 0 by omega)
    omega
  rw [odd_weight hqo hod] at hwe
  have hq3 : q % 3 = 1 := by
    have hq0 : q % 3 ≠ 0 := fun hh => h3 ((Nat.dvd_of_mod_eq_zero hh).trans (Nat.dvd_of_mem_primeFactors hq))
    by_contra! h
    have := he2 q hq (by omega)
    omega
  have hvpos : 0 < (q+1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)
  obtain ⟨r,hrp,hr2,hr3,hd,hrv,hlarge⟩ := SuccessorParity.forced_odd_valuation hq3 hvpos hwe
  have hdiv := (Nat.odd_iff.mpr hod).nat_add_dvd_pow_add_pow q 1
  rw [one_pow,add_comm (q ^ n.factorization q)] at hdiv
  have hrn := dvd_of_dvd_two_mul (cop2 hrp hr2) (dvd_two_mul_of_src hu hq (hd.trans hdiv))
  have hrmem := Nat.mem_primeFactors.mpr ⟨hrp,hrn,hn⟩
  have hpos := hrp.factorization_pos_of_dvd hn hrn
  have hev := he2 r hrmem hr3
  have hin := (hS r).mpr ⟨hrp,hr2,(hrp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩
  exact ⟨q,hq,hq2,hq3,hod,hvpos,hwe,hreach,r,hin,hr3,hd,hrv,hlarge⟩

end UnitaryParity
#print axioms UnitaryParity.connected_donor

namespace UnitaryParity

/-- The local divisor of the terminal prime's successor either occurs with odd multiplicity in the full source or divides that terminal prime's exponent to odd multiplicity. -/
theorem connected_donor_lift {n : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3 : ¬3 ∣ n) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q % 3 = 1 ∧ n.factorization q % 2 = 1 ∧
      0 < (q+1).factorization 2 ∧ (q+1).factorization 2 % 2 = 0 ∧
      Relation.ReflTransGen (ParityComponent.ShareOddColumn n.primeFactors (negCols n) (sourceWeight n)) 2 q ∧
      ∃ r ∈ S, r % 3 = 2 ∧ r ∣ q+1 ∧ (q+1).factorization r % 2 = 1 ∧ 4*r ≤ q+1 ∧
        (sourceWeight n q r % 2 = 1 ∨ ((n.factorization q).factorization r % 2 = 1 ∧ r ∣ n.factorization q)) := by
  obtain ⟨q,hq,hq2,hqm,he,hpos,hw,hreach,r,hr,hr3,hd,hv,hl⟩ := connected_donor hu hS h3
  obtain ⟨hrp,hr2,_⟩ := (hS r).mp hr
  exact ⟨q,hq,hq2,hqm,he,hpos,hw,hreach,r,hr,hr3,hd,hv,hl,
    SuccessorParity.odd_successor_dichotomy hrp hr2 (Nat.odd_iff.mpr he) hd hv⟩

end UnitaryParity

#print axioms UnitaryParity.connected_donor_lift

namespace UnitaryPerfectSources

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (pmod_two_odd cop2 dvd_two_mul_of_src dvd_of_dvd_two_mul fact_pos)

/-- A prime 3 modulo 4 can only occur in a source with an odd exponent. -/
theorem odd_exponent_of_source {q p e : ℕ} (hq : q.Prime) (h4 : q % 4 = 3)
    (h : q ∣ 1 + p^e) : e % 2 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  by_contra hodd
  have he : e = (e / 2) * 2 := by omega
  have hz := (ZMod.natCast_eq_zero_iff (1 + p^e) q).mpr h
  push_cast at hz
  apply (ZMod.mod_four_ne_three_of_sq_eq_neg_one (p := q) (y := (p : ZMod q)^(e/2)) ?_) h4
  rw [← pow_mul, ← he]
  exact eq_neg_of_add_eq_zero_right hz

/-- Every 3-mod-4 prime divisor of a 3-free unitary perfect number has an odd-prime
source distinct from itself. The source's exponent is odd and its residue is 1 mod 3. -/
theorem exists_odd_source {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hq : q ∈ n.primeFactors) (h4 : q % 4 = 3) :
    ∃ p ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p % 3 = 1 ∧ n.factorization p % 2 = 1 ∧
      q ∣ 1 + p ^ n.factorization p := by
  obtain ⟨hqprime,hqdiv,hn⟩ := Nat.mem_primeFactors.mp hq
  have hd : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [prod_eq_two_mul h]
    exact dvd_mul_of_dvd_right hqdiv 2
  obtain ⟨p,hp,hsrc⟩ := (hqprime.prime.dvd_finsetProd_iff _).mp hd
  have he := odd_exponent_of_source hqprime h4 hsrc
  have hp3ne : p % 3 ≠ 0 := by
    intro hn3
    exact h3 ((Nat.dvd_of_mod_eq_zero hn3).trans (Nat.dvd_of_mem_primeFactors hp))
  have hp3ne2 : p % 3 ≠ 2 := by
    intro heq
    have hmod := pmod_two_odd heq he
    have hd3 : 3 ∣ 1 + p ^ n.factorization p := Nat.dvd_of_mod_eq_zero (by omega)
    exact h3 (dvd_of_dvd_two_mul (by decide) (dvd_two_mul_of_src h hp hd3))
  have hp3 : p % 3 = 1 := by omega
  refine ⟨p,hp,?_,by omega,hp3,he,hsrc⟩
  rintro rfl
  have hdself : p ∣ p ^ n.factorization p := dvd_pow_self _ (by omega)
  have hone : p ∣ 1 := (Nat.dvd_add_right hdself).mp (by rw [add_comm]; exact hsrc)
  exact hqprime.one_lt.ne' (Nat.dvd_one.mp hone)

private theorem double_le_of_simple {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h4 : q % 4 = 3) (hd : q ∣ p+1) : 2*q ≤ p+1 := by
  have hpo := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hp2)
  obtain ⟨k,hk⟩ := hd
  have hlow : 2 ≤ k := by
    by_contra! hsmall
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp at hk <;> omega
  rw [hk,Nat.mul_comm]
  exact Nat.mul_le_mul_left q hlow

/-- An unconditional consequence for a largest prime factor that is 3 modulo 4:
it requires a strictly smaller prime 1 modulo 3 raised to an odd exponent at least three. -/
theorem maximal_prime_forces_repeat {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n) (hq : q ∈ n.primeFactors) (h4 : q % 4 = 3)
    (hmax : ∀ z ∈ n.primeFactors, z ≤ q) :
    ∃ p ∈ n.primeFactors, p < q ∧ p % 3 = 1 ∧ 3 ≤ n.factorization p ∧
      n.factorization p % 2 = 1 ∧ q ∣ 1 + p ^ n.factorization p := by
  obtain ⟨p,hp,hpq,hp2,hp3,he,hsrc⟩ := exists_odd_source h h3 hq h4
  have hpq' := hmax p hp
  have hqpos := (Nat.prime_of_mem_primeFactors hq).two_le
  have hlarge : 3 ≤ n.factorization p := by
    by_contra! hsmall
    have hs : n.factorization p = 1 := by omega
    have hd : q ∣ p+1 := by simpa [hs, Nat.add_comm] using hsrc
    have hb := double_le_of_simple (Nat.prime_of_mem_primeFactors hp) hp2
      h4 hd
    omega
  exact ⟨p,hp,by omega,hp3,hlarge,he,hsrc⟩

/-- If all odd exponents on odd primes are one, the largest 3-mod-4 prime divisor
forces a simple prime divisor 1 modulo 12 at least twice as large minus one. -/
theorem maximal_three_mod_four {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hq : q ∈ n.primeFactors) (h4 : q % 4 = 3)
    (hmax : ∀ z ∈ n.primeFactors, z % 4 = 3 → z ≤ q)
    (hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p % 2 = 1 → n.factorization p = 1) :
    ∃ p ∈ n.primeFactors, n.factorization p = 1 ∧ p % 12 = 1 ∧ q ∣ p+1 ∧ 2*q ≤ p+1 := by
  obtain ⟨p,hp,_,hp2,hp3,he,hsrc⟩ := exists_odd_source h h3 hq h4
  have hs := hsimple p hp hp2 he
  have hd : q ∣ p+1 := by simpa [hs, Nat.add_comm] using hsrc
  have hb := double_le_of_simple (Nat.prime_of_mem_primeFactors hp) hp2
    h4 hd
  have hpo := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hp).eq_two_or_odd'.resolve_left hp2)
  have hqpos := (Nat.prime_of_mem_primeFactors hq).two_le
  have h4p : p % 4 ≠ 3 := fun hcon => by have := hmax p hp hcon; omega
  exact ⟨p,hp,hs,by omega,hd,hb⟩

/-- A maximal prime 11 modulo 12 in this class requires a simple source whose
successor is at least ten times the original prime. -/
theorem maximal_eleven_mod_twelve {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hq : q ∈ n.primeFactors) (h11 : q % 12 = 11)
    (hmax : ∀ z ∈ n.primeFactors, z % 4 = 3 → z ≤ q)
    (hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p % 2 = 1 → n.factorization p = 1) :
    ∃ p ∈ n.primeFactors, n.factorization p = 1 ∧ p % 12 = 1 ∧
        ∃ k : ℕ, p+1 = q*k ∧ k % 12 = 10 ∧ 10*q ≤ p+1 := by
  obtain ⟨p,hp,hs,h1,⟨k,hk⟩,_⟩ := maximal_three_mod_four h h3 hq (by omega) hmax hsimple
  have hkmod := congrArg (fun t : ℕ => t % 12) hk
  change (p+1) % 12 = (q*k) % 12 at hkmod
  rw [Nat.add_mod,Nat.mul_mod,h1,h11] at hkmod
  have hm : k % 12 = 10 := by omega
  refine ⟨p,hp,hs,h1,k,hk,hm,?_⟩
  rw [hk,Nat.mul_comm]
  exact Nat.mul_le_mul_left q (by omega)

end UnitaryPerfectSources
#print axioms UnitaryPerfectSources.exists_odd_source
#print axioms UnitaryPerfectSources.maximal_three_mod_four

#print axioms UnitaryPerfectSources.maximal_prime_forces_repeat

#print axioms UnitaryPerfectSources.maximal_eleven_mod_twelve
