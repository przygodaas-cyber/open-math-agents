import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Prime.Factorial

namespace Erdos396Digits

/-- Legendre's formula with digit sums on the additive side. -/
lemma valuation_factorial_digits {p : ℕ} (hp : p.Prime) (j : ℕ) :
    (p - 1) * j.factorial.factorization p + (p.digits j).sum = j := by
  rw [Nat.sub_one_mul_factorization_factorial hp, Nat.sub_add_cancel (Nat.digit_sum_le _ _)]

/-- The prime-by-prime test for the falling factorial to divide the central binomial. -/
theorem valuation_le_iff_digits {p n m : ℕ} (hp : p.Prime) (hm : m ≤ n) :
    (n.descFactorial m).factorization p ≤ n.centralBinom.factorization p ↔
      m + (p.digits (n - m)).sum + (p.digits (2 * n)).sum ≤ 3 * (p.digits n).sum := by
  have hd := congrArg (fun x : ℕ => (p - 1) * x.factorization p)
    (Nat.factorial_mul_descFactorial hm)
  have hc' : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    simpa only [Nat.centralBinom, two_mul] using Nat.add_choose_mul_factorial_mul_factorial n n
  have hc := congrArg (fun x : ℕ => (p - 1) * x.factorization p) hc'
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.descFactorial_pos.mpr hm).ne',
    Finsupp.add_apply, Nat.mul_add] at hd
  simp only [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _), Nat.factorization_mul (Nat.centralBinom_ne_zero _)
    (Nat.factorial_ne_zero _), Finsupp.add_apply, Nat.mul_add] at hc
  have h₁ := valuation_factorial_digits hp n
  have h₂ := valuation_factorial_digits hp (n-m)
  have h₃ := valuation_factorial_digits hp (2*n)
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  constructor
  · intro h
    have := Nat.mul_le_mul_left (p - 1) h
    omega
  · intro h
    apply le_of_not_gt
    intro hrev
    have := Nat.mul_lt_mul_of_pos_left hrev hpos
    omega

/-- The finite digit test is valid for arbitrary natural inputs, including n=0 or m>n. -/
theorem descFactorial_dvd_iff_digits (n m : ℕ) :
    n.descFactorial m ∣ n.centralBinom ↔ m ≤ n ∧
      ∀ p : ℕ, p.Prime → p ≤ n →
        m + (p.digits (n - m)).sum + (p.digits (2 * n)).sum ≤ 3 * (p.digits n).sum := by
  by_cases hm : m ≤ n
  · have hd := (Nat.descFactorial_pos.mpr hm).ne'
    rw [← Nat.factorization_le_iff_dvd hd (Nat.centralBinom_ne_zero _), and_iff_right hm]
    constructor
    · intro h p hp _
      exact (valuation_le_iff_digits hp hm).1 (h p)
    · intro h p
      by_cases hp : p.Prime
      · by_cases hpn : p ≤ n
        · exact (valuation_le_iff_digits hp hm).2 (h p hp hpn)
        · have hnd : ¬p ∣ n.descFactorial m := by
            intro hpd
            apply hpn
            apply hp.dvd_factorial.mp
            rw [← Nat.factorial_mul_descFactorial hm]
            exact dvd_mul_of_dvd_right hpd _
          simp [Nat.factorization_eq_zero_of_not_dvd hnd]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · simp [Nat.descFactorial_of_lt (lt_of_not_ge hm), hm, Nat.centralBinom_ne_zero]

end Erdos396Digits

#print axioms Erdos396Digits.valuation_le_iff_digits
#print axioms Erdos396Digits.descFactorial_dvd_iff_digits
