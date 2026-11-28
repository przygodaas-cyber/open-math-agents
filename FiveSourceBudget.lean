import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity

namespace FiveSourceBudget
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-- The odd-prime sources of 5 in the unitary divisor sum. -/
def donors (n : ℕ) := (n.primeFactors.erase 2).filter fun p => 5 ∣ 1+p^n.factorization p

/-- If the base has period dividing t modulo m, both the base and the exponent may be reduced. -/
private theorem reduce_pow (b e t m : ℕ) (h : b^t ≡ 1 [MOD m]) :
    b^e ≡ (b%m)^(e%t) [MOD m] := by
  calc b^e = (b^t)^(e/t)*b^(e%t) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
       _ ≡ (1:ℕ)^(e/t)*(b%m)^(e%t) [MOD m] :=
         (h.pow _).mul ((Nat.mod_modEq b m).symm.pow _)
       _ = _ := by simp

private theorem base_nonzero {p e : ℕ} (hd : 5 ∣ 1+p^e) : p%5 ≠ 0 := by
  rintro h
  have hp := Nat.dvd_of_mod_eq_zero h
  rcases Nat.eq_zero_or_pos e with rfl | he
  · norm_num at hd
  · have hpow := hp.trans (dvd_pow_self p he.ne')
    have := (Nat.dvd_add_left hpow).mp hd
    omega

private theorem period_four {p : ℕ} (h : p%5 ≠ 0) : p^4 ≡ 1 [MOD 5] := by
  have check : ∀ x : Fin 5, x.val ≠ 0 → x.val^4%5=1 := by decide
  exact ((Nat.mod_modEq p 5).symm.pow 4).trans (check ⟨_,Nat.mod_lt _ (by decide)⟩ h)

private theorem period_twenty {p : ℕ} (h : p%5 ≠ 0) : p^20 ≡ 1 [MOD 25] := by
  have check : ∀ x : Fin 25, x.val%5 ≠ 0 → x.val^20%25=1 := by decide
  have hm : p%25%5 = p%5 := Nat.mod_mod_of_dvd p (by decide : 5 ∣ 25)
  exact ((Nat.mod_modEq p 25).symm.pow 20).trans (check ⟨_,Nat.mod_lt _ (by decide)⟩ (by simpa [hm]))

/-- The possible local lifting bases for a source divisible by 5. -/
theorem source_classes {p e : ℕ} (hd : 5 ∣ 1+p^e) :
    (e%2=1 ∧ p%5=4) ∨ (e%4=2 ∧ (p%5=2 ∨ p%5=3)) := by
  have h := (Nat.ModEq.refl 1).add (reduce_pow p e 4 5 (period_four (base_nonzero hd)))
  have hl : (1+(p%5)^(e%4))%5=0 := Eq.trans (Eq.symm h) (Nat.mod_eq_zero_of_dvd hd)
  have check : ∀ x : Fin 5, ∀ y : Fin 4, (1+x.val^y.val)%5=0 →
    (y.val%2=1 ∧ x.val=4) ∨ (y.val=2 ∧ (x.val=2 ∨ x.val=3)) := by decide
  have hh := check ⟨_,Nat.mod_lt p (by decide)⟩ ⟨_,Nat.mod_lt e (by decide)⟩ hl
  simpa only [Nat.mod_mod_of_dvd e (by decide : 2 ∣ 4)] using hh

/-- Each second factor of 5 comes from an exponent divisible by 5, or from
one of the three nontrivial fourth roots of unity modulo 25. -/
theorem high_source_classes {p e : ℕ} (hd : 25 ∣ 1+p^e) :
    5 ∣ e ∨ (p%25=24 ∧ e%2=1) ∨ ((p%25=7 ∨ p%25=18) ∧ e%4=2) := by
  have h := (Nat.ModEq.refl 1).add (reduce_pow p e 20 25
    (period_twenty (base_nonzero ((by decide : 5 ∣ 25).trans hd))))
  have hl : (1+(p%25)^(e%20))%25=0 := Eq.trans (Eq.symm h) (Nat.mod_eq_zero_of_dvd hd)
  have check : ∀ x : Fin 25, ∀ y : Fin 20, (1+x.val^y.val)%25=0 →
    y.val%5=0 ∨ (x.val=24 ∧ y.val%2=1) ∨ ((x.val=7 ∨ x.val=18) ∧ y.val%4=2) := by decide
  have hh := check ⟨_,Nat.mod_lt p (by decide)⟩ ⟨_,Nat.mod_lt e (by decide)⟩ hl
  simp only [Nat.mod_mod_of_dvd e (by decide : 5 ∣ 20),Nat.mod_mod_of_dvd e (by decide : 2 ∣ 20),
    Nat.mod_mod_of_dvd e (by decide : 4 ∣ 20)] at hh
  exact hh.imp_left Nat.dvd_of_mod_eq_zero

private theorem five_lift {x t : ℕ} (hd : 5 ∣ x+1) (ht : Odd t) :
    (1+x^t).factorization 5 = (x+1).factorization 5 + t.factorization 5 := by
  have h5 : Nat.Prime 5 := by decide
  let : Fact (Nat.Prime 5) := ⟨h5⟩
  have hx : ¬ 5 ∣ x := by
    intro hh
    have := (Nat.dvd_add_iff_right hh).mpr hd
    omega
  simpa only [one_pow,Nat.factorization_def _ h5,Nat.add_comm 1 (x^t)] using
    (padicValNat.pow_add_pow (by decide : Odd 5) hd hx (n := t) ht)

theorem source_valuation {p e : ℕ} (hd : 5 ∣ 1+p^e) :
    (1+p^e).factorization 5 =
      (if e%2=1 then p+1 else p^2+1).factorization 5 + e.factorization 5 := by
  rcases source_classes hd with ⟨he,hp⟩ | ⟨he,hp⟩
  · rw [if_pos he]
    exact five_lift (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.odd_iff.mpr he)
  · have heven : e%2=0 := by omega
    rw [if_neg (by omega)]
    have hd2 : 5 ∣ p^2+1 := by
      have hc := ((Nat.mod_modEq p 5).symm.pow 2).add (Nat.ModEq.refl 1)
      apply Nat.dvd_of_mod_eq_zero
      exact Eq.trans hc (by rcases hp with hp | hp <;> rw [hp] <;> decide)
    have h := five_lift (x := p^2) hd2 (Nat.odd_iff.mpr (show e/2%2=1 by omega))
    have heq : 2 * (e/2) = e := by omega
    rw [← pow_mul,heq] at h
    have htpos : e/2 ≠ 0 := by omega
    have hf := congrArg (fun b : ℕ => b.factorization 5) heq
    change (2*(e/2)).factorization 5 = _ at hf
    rw [Nat.factorization_mul (by decide : 2 ≠ 0) htpos, Finsupp.add_apply] at hf
    have h25 : (2:ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [h25,zero_add] at hf
    rwa [hf] at h

/-- Exact 5-adic valuation of the dyadic seed in the branch a=2 modulo 4. -/
theorem seed_valuation {a : ℕ} (ha : a%4=2) :
    (2^a+1).factorization 5 = 1 + a.factorization 5 := by
  have hpow := (period_four (p := 2) (by decide))
  have h := (Nat.ModEq.refl 1).add (reduce_pow 2 a 4 5 hpow)
  have hd : 5 ∣ 1+2^a := Nat.dvd_of_mod_eq_zero (Eq.trans h (by rw [ha]; decide))
  have hh := source_valuation hd
  simpa only [if_neg (show ¬a%2=1 by omega), Nat.add_comm 1 (2^a),
    show ((2:ℕ)^2+1).factorization 5=1 from (show Nat.Prime 5 by decide).factorization_self] using hh


/-- Unitary perfection gives an exact identity at 5. The set D removes all nonsources. -/
theorem local_budget {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 4 = 2) :
    n.factorization 5 = 1 + (padicValNat 2 n).factorization 5 +
       ∑ p ∈ donors n, (1 + p ^ n.factorization p).factorization 5 := by
  classical
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hu,hu.2.ne'⟩
  have h := congrArg (fun t : ℕ => t.factorization 5) (prod_eq_two_mul hu)
  have h25 : (2:ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 5 = (2*n).factorization 5 at h
  rw [Nat.factorization_prod_apply (g := fun p => 1+p^n.factorization p) (fun _ _ => by omega),
    Nat.factorization_mul (by decide : 2 ≠ 0) hu.2.ne', Finsupp.add_apply, h25, zero_add,
    ← Finset.add_sum_erase _ _ h2] at h
  have hfilter : ∑ p ∈ donors n, (1 + p ^ n.factorization p).factorization 5 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 5 := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro p hp hn
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hh => hn (Finset.mem_filter.mpr ⟨hp,hh⟩)
  rw [← hfilter, fact2_eq, Nat.add_comm 1 (2 ^ _),seed_valuation ha] at h
  exact h.symm

/-- Separate the compulsory unit contribution from every odd source,
the lift in the base, and the powers of five in the individual exponents. -/
theorem excess_budget {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 4 = 2) :
    n.factorization 5 =
      1 + (padicValNat 2 n).factorization 5 + (donors n).card +
      ∑ p ∈ donors n, (((if n.factorization p%2=1 then p+1 else p^2+1).factorization 5 - 1) +
        (n.factorization p).factorization 5) := by
  classical
  rw [local_budget hu ha]
  let f (p : ℕ) := (if n.factorization p%2=1 then p+1 else p^2+1).factorization 5
  have hsplit (p) (hp : p ∈ donors n) :
      (1+p^n.factorization p).factorization 5 = 1 + ((f p-1) + (n.factorization p).factorization 5) := by
    have hd := (Finset.mem_filter.mp hp).2
    rw [source_valuation hd]
    have hbase : 5 ∣ (if n.factorization p%2=1 then p+1 else p^2+1) := by
      rcases source_classes hd with ⟨he,h5⟩ | ⟨he,h5⟩
      · rw [if_pos he]; omega
      · rw [if_neg (by omega)]
        have hc := ((Nat.mod_modEq p 5).symm.pow 2).add (Nat.ModEq.refl 1)
        apply Nat.dvd_of_mod_eq_zero
        exact Eq.trans hc (by rcases h5 with hh | hh <;> rw [hh] <;> decide)
    have hpos : 0 < f p := (show Nat.Prime 5 by decide).factorization_pos_of_dvd
      (by split <;> omega) hbase
    change f p + _ = _
    omega
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id, f]
  omega

/-- If the valuations exceed the compulsory valuations, some odd source
has exponent divisible by five or one of the three lifted base residues modulo 25. -/
theorem excess_witness {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 4 = 2)
    (hex : 1 + (padicValNat 2 n).factorization 5 + (donors n).card < n.factorization 5) :
    ∃ p ∈ donors n, 25 ∣ 1+p^n.factorization p ∧
      (5 ∣ n.factorization p ∨ (p%25=24 ∧ n.factorization p%2=1) ∨
        ((p%25=7 ∨ p%25=18) ∧ n.factorization p%4=2)) := by
  classical
  have h := local_budget hu ha
  have hx : ∃ p ∈ donors n, 2 ≤ (1+p^n.factorization p).factorization 5 := by
    by_contra! hnot
    have hsum := Finset.sum_le_sum (s := donors n) (g := fun _ => (1:ℕ))
      (fun p hp => Nat.le_of_lt_succ (hnot p hp))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at hsum
    omega
  obtain ⟨p,hp,hh⟩ := hx
  have h25 : 25 ∣ 1 + p^n.factorization p :=
    ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization (by omega)).mpr hh
  exact ⟨p,hp,h25,high_source_classes h25⟩

/-- In the absence of a repeatedly occurring odd donor, an excess
forces a simple prime p ≡ 49 (mod 150), hence p ≥ 199. -/
theorem excess_or_large_simple {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 4 = 2)
    (hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p%3=1)
    (hex : 1 + (padicValNat 2 n).factorization 5 + (donors n).card < n.factorization 5) :
    (∃ p ∈ donors n, 2 ≤ n.factorization p ∧ 25 ∣ 1+p^n.factorization p) ∨
    ∃ p ∈ donors n, n.factorization p = 1 ∧ p%150=49 ∧ 199 ≤ p ∧ 25 ∣ p+1 := by
  obtain ⟨p,hp,h25,hr⟩ := excess_witness hu ha hex
  obtain ⟨hp2,hpn⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hp).1
  have hpos := fact_pos hpn
  by_cases he : n.factorization p = 1
  · have hp3 := hsimple p hpn hp2 he
    have hpprime := Nat.prime_of_mem_primeFactors hpn
    have hpodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hpprime).mpr hp2
    have h25' : 25 ∣ p+1 := by simpa [he,Nat.add_comm] using h25
    have hcon : p%150=49 := by omega
    have h49 : p ≠ 49 := by rintro rfl; norm_num at hpprime
    exact Or.inr ⟨p,hp,he,hcon,by omega,h25'⟩
  · exact Or.inl ⟨p,hp,by omega,h25⟩


/-- On the three-free branch the even exponent at 5 upgrades a parity match
between the exponent valuation and the donor count to a strict excess. -/
theorem excess_of_parity {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 4 = 2)
    (heven : n.factorization 5 % 2 = 0)
    (hmatch : (padicValNat 2 n).factorization 5 % 2 = (donors n).card % 2) :
    1 + (padicValNat 2 n).factorization 5 + (donors n).card < n.factorization 5 := by
  have h := excess_budget hu ha
  omega

/-- In particular, when 5 does not divide a and exactly two odd prime sources
supply 5, one of them supplies at least two copies of 5. -/
theorem two_donors_force_lift {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 4 = 2) (heven : n.factorization 5 % 2 = 0)
    (hfree : ¬5 ∣ padicValNat 2 n) (hcount : (donors n).card = 2)
    (hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p%3=1) :
    (∃ p ∈ donors n, 2 ≤ n.factorization p ∧ 25 ∣ 1+p^n.factorization p) ∨
    ∃ p ∈ donors n, n.factorization p = 1 ∧ p%150=49 ∧ 199 ≤ p ∧ 25 ∣ p+1 := by
  apply excess_or_large_simple hu ha hsimple
  apply excess_of_parity hu ha heven
  rw [Nat.factorization_eq_zero_of_not_dvd hfree, hcount]

end FiveSourceBudget
#print axioms FiveSourceBudget.source_valuation
#print axioms FiveSourceBudget.high_source_classes
#print axioms FiveSourceBudget.seed_valuation

#print axioms FiveSourceBudget.excess_budget
#print axioms FiveSourceBudget.excess_witness
#print axioms FiveSourceBudget.excess_or_large_simple

#print axioms FiveSourceBudget.excess_of_parity
#print axioms FiveSourceBudget.two_donors_force_lift
