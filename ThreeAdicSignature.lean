import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

namespace UnitaryThreeAdic

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (pmod_one pmod_two_even pmod_two_odd dvd_of_dvd_two_mul dvd_two_mul_of_src)

/-- Prime-power components outside the identity class modulo nine. -/
def exceptionalCount (n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p => p ^ n.factorization p % 9 ≠ 1).card

/-- In (1+x)^2 = 4x + (x-1)^2 the correction is zero or nine modulo 27. -/
private theorem local_square {x : ℕ} (hx : x % 3 = 1) :
    (1 + x) ^ 2 ≡ 4 * x * (if x % 9 ≠ 1 then 10 else 1) [MOD 27] := by
  have hfinite : ∀ i : Fin 27, i.val % 3 = 1 →
      (1 + i.val) ^ 2 ≡ 4 * i.val * (if i.val % 9 ≠ 1 then 10 else 1) [MOD 27] := by decide
  let r : Fin 27 := ⟨x % 27, Nat.mod_lt _ (by decide)⟩
  have hr : (r : ℕ) ≡ x [MOD 27] := Nat.mod_modEq _ _
  have hr3 : r.val % 3 = x % 3 := hr.of_dvd (by decide : 3 ∣ 27)
  have hr9 : r.val % 9 = x % 9 := hr.of_dvd (by decide : 9 ∣ 27)
  have hsmall := hfinite r (hr3.trans hx)
  rw [hr9] at hsmall
  exact (((Nat.ModEq.refl 1).add hr.symm).pow 2).trans
    (hsmall.trans (((Nat.ModEq.refl 4).mul hr).mul (Nat.ModEq.refl _)))

private theorem product_square (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ s, f p % 3 = 1) :
    (∏ p ∈ s, (1 + f p)) ^ 2 ≡ 4 ^ s.card * (∏ p ∈ s, f p) *
      10 ^ (s.filter fun p => f p % 9 ≠ 1).card [MOD 27] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert p s hp ih =>
    have hp' := local_square (hf p (Finset.mem_insert_self p s))
    have hs := ih (fun q hq => hf q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert hp, mul_pow, Finset.prod_insert hp, Finset.card_insert_of_notMem hp,
      Finset.filter_insert, pow_succ]
    by_cases hex : f p % 9 ≠ 1
    · have hnf : p ∉ s.filter (fun j => f j % 9 ≠ 1) := fun hm => hp (Finset.mem_filter.mp hm).1
      rw [if_pos hex, Finset.card_insert_of_notMem hnf, pow_succ]
      rw [if_pos hex] at hp'
      convert (hp'.mul hs) using 1 <;> ring
    · rw [if_neg hex]
      rw [if_neg hex, mul_one] at hp'
      convert (hp'.mul hs) using 1 <;> ring

/-- The odd unit n modulo 27 is determined by the number of prime components and
the number whose residues modulo nine are four or seven. -/
theorem signature_mod27 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    :
    n ≡ 4 ^ (n.primeFactors.card - 1) * 10 ^ exceptionalCount n [MOD 27] := by
  have hn : n ≠ 0 := h.2.ne'
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hf : ∀ p ∈ n.primeFactors, p ^ n.factorization p % 3 = 1 := by
    intro p hp
    have hz : p % 3 ≠ 0 := fun hz => h3 ((Nat.dvd_of_mod_eq_zero hz).trans
      (Nat.dvd_of_mem_primeFactors hp))
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1|h2
    · exact pmod_one h1
    · apply pmod_two_even h2
      by_contra ho
      have hpow := pmod_two_odd (e := n.factorization p) h2 (by omega)
      exact h3 (dvd_of_dvd_two_mul (by decide : Nat.Coprime 3 2)
        (dvd_two_mul_of_src h hp (by omega)))
  have hp := product_square n.primeFactors (fun p => p ^ n.factorization p) hf
  rw [prod_eq_two_mul h, prod_primeFactors_pow_self hn] at hp
  change (2 * n) ^ 2 ≡ 4 ^ n.primeFactors.card * n * 10 ^ exceptionalCount n [MOD 27] at hp
  obtain ⟨k, hk⟩ : ∃ k, n.primeFactors.card = k + 1 :=
    ⟨n.primeFactors.card - 1, by have := Finset.card_pos.mpr ⟨2, h2⟩; omega⟩
  rw [hk, pow_succ] at hp
  rw [hk, Nat.add_sub_cancel]
  have hcop : Nat.Coprime 27 n := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 3
  apply Nat.ModEq.cancel_left_of_coprime (c := 4) (by decide : Nat.gcd 27 4 = 1)
  apply Nat.ModEq.cancel_left_of_coprime (c := n) hcop
  convert hp using 1 <;> ring

/-- The first lift is independent of the exceptional count. -/
theorem signature_mod9 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    :
    n ≡ 4 ^ (n.primeFactors.card - 1) [MOD 9] := by
  have hl := (signature_mod27 h h3).of_dvd (by decide : 9 ∣ 27)
  have hten : 10 ≡ 1 [MOD 9] := by decide
  simpa using hl.trans ((Nat.ModEq.refl _).mul (hten.pow (exceptionalCount n)))

end UnitaryThreeAdic

#print axioms UnitaryThreeAdic.signature_mod9
#print axioms UnitaryThreeAdic.signature_mod27
