import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1

namespace UnitaryPrimeLayers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src pmod_two_even)

/-- Cubing adds a new prime divisor to the plus-one factor when the base is one modulo three. -/
private theorem card_lt_cube {y : ℕ} (hy : 2 ≤ y) (hy3 : y % 3 = 1) :
    (y + 1).primeFactors.card < (y ^ 3 + 1).primeFactors.card := by
  obtain ⟨u, rfl⟩ : ∃ u, y = u + 2 := ⟨y - 2, by omega⟩
  let Q := (u + 2 + 1) * u + 3
  have hprod : (u + 2) ^ 3 + 1 = (u + 2 + 1) * Q := by dsimp [Q]; ring
  obtain ⟨p, hp, hpQ⟩ := Nat.exists_prime_and_dvd (n := Q) (by dsimp [Q]; omega)
  have hdiv : (u + 2 + 1) ∣ (u + 2) ^ 3 + 1 := ⟨Q, hprod⟩
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (Nat.primeFactors_mono hdiv (by positivity))).mpr
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, ?_, by positivity⟩, ?_⟩
  · rw [hprod]
    exact dvd_mul_of_dvd_right hpQ _
  · intro hmem
    have hbase := Nat.dvd_of_mem_primeFactors hmem
    have hmul : p ∣ (u + 2 + 1) * u := dvd_mul_of_dvd_left hbase _
    have hthree : p ∣ 3 := (Nat.dvd_add_right hmul).mp hpQ
    have heq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hthree
    subst p
    omega

private theorem layers {x : ℕ} (hx : 2 ≤ x) (hx3 : x % 3 = 1) (t : ℕ) :
    t + 1 ≤ (x ^ (3 ^ t) + 1).primeFactors.card := by
  induction t with
  | zero =>
    simp only [pow_zero, pow_one, zero_add]
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := x + 1) (by omega)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
  | succ t ih =>
    have hmod : x ^ (3 ^ t) % 3 = 1 := by
      rw [Nat.pow_mod, hx3, one_pow]
      decide
    have hlt := card_lt_cube (y := x ^ (3 ^ t))
      (one_lt_pow₀ (by omega : 1 < x) (by positivity)) hmod
    rw [pow_succ 3, pow_mul]
    omega

/-- If three to the power t divides the even dyadic exponent, then n has at least t+3
distinct prime divisors. Two and three are separate from the prime factors of the dyadic sum. -/
theorem three_power_card {n t : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hf3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 0)
    (ht : 3 ^ t ∣ padicValNat 2 n) :
    t + 3 ≤ n.primeFactors.card := by
  let a := padicValNat 2 n
  have hn : n ≠ 0 := h.2.ne'
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  have ha1 : 1 ≤ a := by
    simpa [a, fact2_eq] using fact_pos h2
  obtain ⟨b, hb⟩ : 3 ^ t ∣ a := ht
  have hb1 : b ≠ 0 := by
    rintro rfl
    simp at hb
    omega
  have hodd : (3 ^ t) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3 : ℕ)))
  have hbeven : b % 2 = 0 := by
    change a % 2 = 0 at ha
    rw [hb, Nat.mul_mod, hodd, one_mul, Nat.mod_mod] at ha
    exact ha
  have hcard : t + 1 ≤ (2 ^ a + 1).primeFactors.card := by
    have hL := layers (x := 2 ^ b) (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hb1)
      (pmod_two_even (by decide) hbeven) t
    rwa [← pow_mul, Nat.mul_comm b, ← hb] at hL
  have heven : 2 ∣ 2 ^ a := dvd_pow_self _ (by omega)
  have hnot2 : 2 ∉ (2 ^ a + 1).primeFactors := by
    intro hmem
    have := Nat.dvd_of_mem_primeFactors hmem
    omega
  have hnot3 : 3 ∉ (2 ^ a + 1).primeFactors := by
    intro hmem
    have hpow := pmod_two_even (q := 2) (by decide) ha
    change 2 ^ a % 3 = 1 at hpow
    have := Nat.dvd_of_mem_primeFactors hmem
    omega
  have hsub : (2 ^ a + 1).primeFactors ⊆ n.primeFactors := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by rintro rfl; exact hnot2 hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp', dvd_of_dvd_two_mul (cop2 hp' hp2) (dvd_two_mul_of_src h h2 ?_), hn⟩
    simpa [a, fact2_eq, add_comm] using Nat.dvd_of_mem_primeFactors hp
  have hsub' : insert 2 (insert 3 (2 ^ a + 1).primeFactors) ⊆ n.primeFactors :=
    Finset.insert_subset h2 (Finset.insert_subset h3 hsub)
  have hcard' := Finset.card_le_card hsub'
  have hnot2' : 2 ∉ insert 3 (2 ^ a + 1).primeFactors := by simpa using hnot2
  rw [Finset.card_insert_of_notMem hnot2', Finset.card_insert_of_notMem hnot3] at hcard'
  omega

/-- Valuation form of the prime-count bound. -/
theorem three_adic_card {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hf3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 0) :
    padicValNat 3 (padicValNat 2 n) + 3 ≤ n.primeFactors.card :=
  three_power_card h hf3 ha pow_padicValNat_dvd

end UnitaryPrimeLayers

#print axioms UnitaryPrimeLayers.three_adic_card
