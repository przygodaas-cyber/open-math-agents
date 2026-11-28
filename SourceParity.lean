import Mathlib.NumberTheory.LegendreSymbol.Basic
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1

namespace UnitaryExceptionalSource

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-- Exact column conservation with the source 2 separated. -/
theorem odd_source_budget {n r : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (hr : r ≠ 2) :
    (2 ^ padicValNat 2 n + 1).factorization r +
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization r =
      n.factorization r := by
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hu, hu.2.ne'⟩
  have h := prod_eq_two_mul hu
  rw [← Finset.mul_prod_erase _ _ h2] at h
  have hz : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have h2r : (2 : ℕ).factorization r = 0 := by simp [Nat.Prime.factorization Nat.prime_two, hr.symm]
  have he := congrArg (fun t : ℕ => t.factorization r) h
  change ((1 + 2 ^ n.factorization 2) * _).factorization r = (2*n).factorization r at he
  have hnon : (1:ℕ) + 2 ^ n.factorization 2 ≠ 0 := ne_of_gt (Nat.add_pos_left Nat.zero_lt_one _)
  rw [Nat.factorization_mul hnon hz, Nat.factorization_mul (by decide : 2 ≠ 0) hu.2.ne',
    Finsupp.add_apply, Finsupp.add_apply, h2r, zero_add, fact2_eq, Nat.add_comm 1 (2 ^ _)] at he
  exact he

/-- The single exceptional prime q is the only column in residue class 2 mod 3
with odd total incoming multiplicity. The assertion includes primes not dividing n. -/
theorem exceptional_column_parity {n q r : ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (hqodd : n.factorization q % 2 = 1)
    (huniq : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q)
    (hr : r ≠ 2) (hr3 : r % 3 = 2) :
    ((2 ^ padicValNat 2 n + 1).factorization r +
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization r) % 2 =
      if r = q then 1 else 0 := by
  rw [odd_source_budget hu hr]
  by_cases heq : r = q
  · simpa [heq] using hqodd
  · rw [if_neg heq]
    by_contra! hne
    have hod : n.factorization r % 2 = 1 := by omega
    have hin : r ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    exact heq (huniq r hin hr3 hod)

/-- A parity discrepancy at the 2-power source is witnessed by a different odd
prime divisor of n contributing to the same column with odd multiplicity. -/
theorem odd_source_of_mismatch {n q r : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hqodd : n.factorization q % 2 = 1)
    (huniq : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q)
    (hrp : r.Prime) (hr2 : r ≠ 2) (hr3 : r % 3 = 2)
    (hdiff : (2 ^ padicValNat 2 n + 1).factorization r % 2 ≠ if r = q then 1 else 0) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ∣ 1 + p ^ n.factorization p ∧
      (1 + p ^ n.factorization p).factorization r % 2 = 1 := by
  classical
  have he := exceptional_column_parity hu hqodd huniq hr2 hr3
  rw [Nat.factorization_prod_apply (g := fun p => 1+p^n.factorization p) (fun _ _ => by omega)] at he
  have hx : ∃ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization r % 2 = 1 := by
    by_contra! hnone
    have heven (p) (hp : p ∈ n.primeFactors.erase 2) : (1+p^n.factorization p).factorization r % 2 = 0 := by
      have := hnone p hp; omega
    have hsum : (∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization r) % 2 = 0 := by
      rw [Finset.sum_nat_mod, Finset.sum_eq_zero heven]; rfl
    rw [Nat.add_mod, hsum,add_zero,Nat.mod_mod] at he
    exact hdiff he
  obtain ⟨p,hp,hval⟩ := hx
  obtain ⟨hp2,hpn⟩ := Finset.mem_erase.mp hp
  have hdiv : r ∣ 1 + p ^ n.factorization p := Nat.dvd_of_factorization_pos (by omega)
  have hne : p ≠ r := by
    rintro rfl
    have hpos := fact_pos hpn
    have hd : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    have h1 := (Nat.dvd_add_left hd).mp hdiv
    exact hrp.one_lt.ne' (Nat.dvd_one.mp h1)
  exact ⟨p,hpn,hp2,hne,hdiv,hval⟩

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

/-- If q is 11 mod 12, its necessary odd-multiplicity source is a distinct prime
in class 1 mod 3 with odd exponent. A simple source has p+1 ≥ 4q. -/
theorem exceptional_eleven_donor {n q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (ht : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 0)
    (hq : q ∈ n.primeFactors) (hqodd : n.factorization q % 2 = 1) (hq11 : q % 12 = 11)
    (huniq : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q) :
    ∃ p ∈ n.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ n.factorization p % 2 = 1 ∧
      (1 + p ^ n.factorization p).factorization q % 2 = 1 ∧
      q ∣ 1 + p ^ n.factorization p ∧ (n.factorization p = 1 → 4*q ≤ p+1) := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hq4 : q % 4 = 3 := by omega
  have hq3 : q % 3 = 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hseed : ¬ q ∣ 2 ^ padicValNat 2 n + 1 := by
    intro h
    have := odd_exponent_of_source hqp hq4 (by simpa [add_comm] using h : q ∣ 1 + 2 ^ padicValNat 2 n)
    omega
  have hz := Nat.factorization_eq_zero_of_not_dvd hseed
  obtain ⟨p,hp,hp2,hpq,hd,hval⟩ := odd_source_of_mismatch hu hqodd huniq hqp hq2 hq3 (by simp [hz])
  have hpe := odd_exponent_of_source hqp hq4 hd
  have hpn3 : p ≠ 3 := by
    rintro rfl
    rw [ht,pow_one] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1+3) hd
    omega
  have hp3 : p % 3 = 1 := by
    have h0 : p % 3 ≠ 0 := fun h => hpn3 <|
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hp)).mp
        (Nat.dvd_of_mod_eq_zero h)).symm
    have h2 : p % 3 ≠ 2 := fun h => hpq (huniq p hp h hpe)
    omega
  refine ⟨p,hp,hpq,hp3,hpe,hval,hd,?_⟩
  intro hs
  rw [hs,pow_one] at hd
  obtain ⟨k,hk⟩ := hd
  have hmod := congrArg (fun t : ℕ => t % 3) hk
  change (1+p)%3=(q*k)%3 at hmod
  rw [Nat.add_mod,Nat.mul_mod,hp3,hq3] at hmod
  have hpodd := (Nat.Prime.mod_two_eq_one_iff_ne_two <| Nat.prime_of_mem_primeFactors hp).mpr hp2
  have h2mod := congrArg (fun t : ℕ => t % 2) hk
  change (1+p)%2=(q*k)%2 at h2mod
  rw [Nat.add_mod,Nat.mul_mod,hpodd,show q%2=1 by omega] at h2mod
  have h4 : 4 ≤ k := by omega
  calc 4*q ≤ k*q := Nat.mul_le_mul_right q h4
       _ = p+1 := by simpa only [Nat.add_comm, Nat.mul_comm] using hk.symm

end UnitaryExceptionalSource

#print axioms UnitaryExceptionalSource.exceptional_eleven_donor
