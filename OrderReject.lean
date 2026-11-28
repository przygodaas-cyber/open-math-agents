import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ReduceModChar

namespace Erdos1052PowerSources

/-- A positive odd period for z^s modulo q precludes -1 at any multiple of s,
provided 1 and -1 are distinct modulo q. The modulus may be composite. -/
theorem odd_period_excludes_seed {q z s e t : ℕ} (hq : 2 < q) (hs : s ∣ e)
    (ht : Odd t) (cert : z ^ (s * t) ≡ 1 [MOD q]) : ¬ q ∣ z^e+1 := by
  rintro hd
  obtain ⟨k,rfl⟩ := hs
  have h1 : z^((s*k)*t) ≡ 1 [MOD q] := by
    simpa only [← pow_mul, one_pow, Nat.mul_right_comm s t k] using cert.pow k
  have hlift : z^(s*k)+1 ∣ z^((s*k)*t)+1 := by
    simpa only [one_pow, ← pow_mul] using ht.nat_add_dvd_pow_add_pow (z^(s*k)) 1
  have h2 : q ∣ 2 := Nat.modEq_zero_iff_dvd.mp
    ((h1.add (Nat.ModEq.refl 1)).symm.trans (hd.trans hlift).modEq_zero_nat)
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hq) h2

/-- ZMod certificates can be supplied directly with the reduce_mod_char tactic. -/
theorem odd_period_excludes_seed_zmod {q z s e t : ℕ} (hq : 2 < q) (hs : s ∣ e)
    (ht : Odd t) (cert : (z : ZMod q) ^ (s*t) = 1) : ¬ q ∣ z^e+1 := by
  apply odd_period_excludes_seed hq hs ht
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_pow, Nat.cast_one] using cert

-- For example, the powers of 13^512 modulo 17 have odd period 1.
example {e : ℕ} (he : 512 ∣ e) : ¬ 17 ∣ 13^e+1 := by
  apply odd_period_excludes_seed_zmod (t := 1) (by decide) he (by decide)
  reduce_mod_char

#print axioms odd_period_excludes_seed
#print axioms odd_period_excludes_seed_zmod
end Erdos1052PowerSources
