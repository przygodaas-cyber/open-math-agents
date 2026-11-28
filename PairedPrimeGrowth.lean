import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Multiplicity
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib.FieldTheory.Finite.Basic

/-! The one-prime lifting lemma is from our preceding event contribution,
commit 02e77c7fe74cfb76d669c4debc8d0701dc601140, DyadicGrowth.lean. -/

namespace UnitarySeedLTE
/-- The contribution to a prime dividing a fixed dyadic source at its odd multiples. -/
theorem odd_multiplier {p b k u : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hd : p ∣ b^k + 1) (hu : Odd u) :
    (b^(k*u)+1).factorization p = (b^k+1).factorization p + u.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬ p ∣ b^k := fun hb => hp.not_dvd_one ((Nat.dvd_add_right hb).mp hd)
  simp only [Nat.factorization_def _ hp, pow_mul]
  simpa only [one_pow] using padicValNat.pow_add_pow hpo hd hn hu
end UnitarySeedLTE

namespace UnitarySeedLTE
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)

/-- Multiplying an exponent by a residue-two prime already in the source
introduces a different residue-two prime, absent from the original source. -/
theorem fresh_prime_of_base {x r : ℕ} (hx2 : x % 2 = 0) (hx3 : x % 3 = 1)
    (hr : r.Prime) (hr3 : r % 3 = 2) (hd : r ∣ x+1) :
    ∃ s : ℕ, s.Prime ∧ s % 3 = 2 ∧ s ∣ x^r+1 ∧ ¬ s ∣ x+1 := by
  have hr2 : r ≠ 2 := by rintro rfl; omega
  have hodd := hr.odd_of_ne_two hr2
  obtain ⟨Q,hQ,hQmod⟩ := exists_quot_mod (z := x) hodd
  have hxQ : x^r+1 = (x+1)*Q := by simpa only [Nat.add_comm 1] using hQ
  have hQnz : Q ≠ 0 := by intro h; simp [h] at hxQ
  have lte := odd_multiplier (p := r) (b := x) (k := 1) (u := r) hr hodd (by simpa using hd) hodd
  simp only [one_mul,pow_one,hr.factorization_self] at lte
  rw [hxQ,Nat.factorization_mul (Nat.succ_ne_zero x) hQnz,Finsupp.add_apply] at lte
  have hQr : Q.factorization r = 1 := Nat.add_left_cancel lte
  have rdiv : r ∣ Q := Nat.dvd_of_factorization_pos (show Q.factorization r ≠ 0 by omega)
  obtain ⟨v,hv⟩ := rdiv
  have hvnz : v ≠ 0 := by intro h; simp [h] at hv; contradiction
  have noR : ¬ r ∣ v := by
    intro hrv
    have hpv := hr.factorization_pos_of_dvd hvnz hrv
    rw [hv,Nat.factorization_mul hr.ne_zero hvnz,Finsupp.add_apply,hr.factorization_self] at hQr
    omega
  have xp : x^r % 3 = 1 := by rw [Nat.pow_mod,hx3,one_pow]; decide
  have base : (x+1) % 3 = 2 := by omega
  have total : (x^r+1) % 3 = 2 := by omega
  rw [hxQ,Nat.mul_mod,base] at total
  have Qthree : Q % 3 = 1 := by omega
  rw [hv,Nat.mul_mod,hr3] at Qthree
  have vthree : v % 3 = 2 := by omega
  obtain ⟨s,hs,hsdiv,hs3⟩ := exists_prime_mod3 v vthree
  have hsQ : s ∣ Q := hv ▸ dvd_mul_of_dvd_right hsdiv _
  refine ⟨s,hs,hs3,hxQ ▸ dvd_mul_of_dvd_right hsQ _,?_⟩
  intro hsx
  have hm : Q ≡ r [MOD (x+1)] := hQmod
  have hm' : Q % s = r % s := hm.of_dvd hsx
  have hsr : s ∣ r := Nat.dvd_of_mod_eq_zero (hm' ▸ Nat.mod_eq_zero_of_dvd hsQ)
  have hsr' : s = r := ((Nat.dvd_prime hr).mp hsr).resolve_left hs.ne_one
  exact noR (hsr' ▸ hsdiv)

/-- Every existing residue-two seed at even positive exponent `a` gives a
fresh one at `a*r`. -/
theorem fresh_prime {a r : ℕ} (ha : 0 < a) (he : a % 2 = 0) (hr : r.Prime)
    (hr3 : r % 3 = 2) (hd : r ∣ 2^a+1) :
    ∃ s : ℕ, s.Prime ∧ s % 3 = 2 ∧ s ∣ 2^(a*r)+1 ∧ ¬ s ∣ 2^a+1 := by
  have hx2 : 2^a % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have hx3 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.pmod_two_even
    (q := 2) (e := a) (by decide) he
  simpa only [pow_mul] using fresh_prime_of_base hx2 hx3 hr hr3 hd

end UnitarySeedLTE
namespace DyadicPrimeGrowth

/-- The prime divisors of a dyadic seed that are congruent to two modulo three. -/
def seedPrimes (b : ℕ) : Finset ℕ :=
  (2^b + 1).primeFactors.filter (fun p => p % 3 = 2)

theorem mem_seed {p b : ℕ} :
    p ∈ seedPrimes b ↔ p.Prime ∧ p % 3 = 2 ∧ p ∣ 2^b+1 := by
  simp only [seedPrimes, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨h,d,_⟩,m⟩
    exact ⟨h,m,d⟩
  · rintro ⟨h,m,d⟩
    exact ⟨⟨h,d,by positivity⟩,m⟩

theorem seed_odd {p b : ℕ} (hb : 0 < b) (hp : p ∈ seedPrimes b) : Odd p := by
  obtain ⟨hp,_,hd⟩ := mem_seed.mp hp
  apply hp.odd_of_ne_two
  rintro rfl
  have h : 2 ∣ 2^b := dvd_pow_self _ hb.ne'
  exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right h).mp hd)

theorem seed_subset {b u : ℕ} (hu : Odd u) : seedPrimes b ⊆ seedPrimes (b*u) := by
  intro p hp
  obtain ⟨h,m,d⟩ := mem_seed.mp hp
  have hd := hu.nat_add_dvd_pow_add_pow (2^b) 1
  rw [one_pow, ← pow_mul] at hd
  exact mem_seed.mpr ⟨h,m,d.trans hd⟩

theorem gain_one {b r : ℕ} (hb : 0 < b) (he : b % 2 = 0)
    (hr : r ∈ seedPrimes b) : (seedPrimes b).card + 1 ≤ (seedPrimes (b*r)).card := by
  have ho := seed_odd hb hr
  obtain ⟨h,m,d⟩ := mem_seed.mp hr
  obtain ⟨s,hs,hm,hd,hnew⟩ := UnitarySeedLTE.fresh_prime hb he h m d
  have hsnew : s ∉ seedPrimes b := fun hi => hnew (mem_seed.mp hi).2.2
  have hsub : insert s (seedPrimes b) ⊆ seedPrimes (b*r) :=
    Finset.insert_subset (mem_seed.mpr ⟨hs,hm,hd⟩) (seed_subset ho)
  simpa only [Finset.card_insert_of_notMem hsnew] using Finset.card_le_card hsub


end DyadicPrimeGrowth

namespace Aurif

def aurPlus (t : ℕ) : ℕ := 2^t+1+2^((t+1)/2)
def aurMinus (t : ℕ) : ℕ := 2^t+1-2^((t+1)/2)

theorem half_le (t : ℕ) : 2^((t+1)/2) ≤ 2^t+1 :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (t+1)/2 ≤ t)) (by omega)

end Aurif

namespace Aurif

private theorem plus_zero (m t : ℕ) : m∣aurPlus t ↔
    (2:ZMod m)^t+1+(2:ZMod m)^((t+1)/2)=0 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp [aurPlus]

private theorem minus_zero (m t : ℕ) : m∣aurMinus t ↔
    (2:ZMod m)^t+1-(2:ZMod m)^((t+1)/2)=0 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp [aurMinus,Nat.cast_sub (half_le t)]

/-- Work modulo either old factor, taking u=1 or u=−1. -/
private theorem signed_embeddings {R : Type*} [CommRing R] (t k : ℕ)
    (ht : Odd t) (u : R) (hu : u^2=1)
    (hold : (2:R)^t+1+u*(2:R)^((t+1)/2)=0) :
    ((2:R)^(t*(8*k+5))+1-u*(2:R)^((t*(8*k+5)+1)/2)=0) ∧
    ((2:R)^(t*(8*k+7))+1+u*(2:R)^((t*(8*k+7)+1)/2)=0) := by
  let x := (2:R)^t
  let y := (2:R)^((t+1)/2)
  change x+1+u*y=0 at hold
  have hy : y^2=2*x := by
    have odd := Nat.odd_iff.mp ht
    dsimp [x,y]
    rw [←pow_mul,show ((t+1)/2)*2=t+1 by omega, pow_succ,mul_comm]
  have hx : x^2 = -1 := by linear_combination (x+1-u*y)*hold+u^2*hy+2*x*hu
  have hx4 : x^4=1 := by linear_combination (x^2-1)*hx
  have hx8 : x^8=1 := by linear_combination (x^4+1)*hx4
  have hx5 : x^5=x := by linear_combination x*hx4
  have hx3 : x^3= -x := by linear_combination x*hx
  have hx7 : x^7= -x := by linear_combination x^3*hx4 + hx3
  have hx85 : x^(8*k+5)=x := by rw [pow_add,pow_mul,hx8,one_pow,one_mul,hx5]
  have hx87 : x^(8*k+7)= -x := by rw [pow_add,pow_mul,hx8,one_pow,one_mul,hx7]
  have hx42 : x^(4*k+2)= -1 := by rw [pow_add,pow_mul,hx4,one_pow,one_mul,hx]
  have hx43 : x^(4*k+3)= -x := by rw [pow_add,pow_mul,hx4,one_pow,one_mul,hx3]
  have half (w:ℕ) : (t*(2*w+1)+1)/2=(t+1)/2+t*w := by
    rw [show t*(2*w+1)+1=(t+1)+(t*w)*2 by ring,Nat.add_mul_div_right _ _ (by decide)]
  have h5 : (t*(8*k+5)+1)/2=(t+1)/2+t*(4*k+2) := by
    rw [show 8*k+5=2*(4*k+2)+1 by omega,half]
  have h7 : (t*(8*k+7)+1)/2=(t+1)/2+t*(4*k+3) := by
    rw [show 8*k+7=2*(4*k+3)+1 by omega,half]
  constructor
  · rw [pow_mul (2:R) t (8*k+5), h5,pow_add (2:R) ((t+1)/2) (t*(4*k+2)),pow_mul (2:R) t (4*k+2)]
    change x^(8*k+5)+1-u*(y*x^(4*k+2))=0
    rw [hx85,hx42]
    linear_combination hold
  · rw [pow_mul (2:R) t (8*k+7), h7,pow_add (2:R) ((t+1)/2) (t*(4*k+3)),pow_mul (2:R) t (4*k+3)]
    change x^(8*k+7)+1+u*(y*x^(4*k+3))=0
    rw [hx87,hx43]
    linear_combination -x*hold+hx

theorem embed7 {t r : ℕ} (ht : Odd t) (hr : r%8=7) :
    aurPlus t ∣ aurPlus (t*r) ∧ aurMinus t ∣ aurMinus (t*r) := by
  let k := r/8
  have he : r=8*k+7 := by dsimp [k]; omega
  rw [he]
  constructor
  · apply (plus_zero ..).mpr
    have old := (plus_zero (aurPlus t) t).mp (dvd_refl _)
    simpa only [one_mul] using (signed_embeddings (R:=ZMod (aurPlus t)) t k ht 1 (by simp) (by simpa using old)).2
  · apply (minus_zero ..).mpr
    have old := (minus_zero (aurMinus t) t).mp (dvd_refl _)
    simpa only [neg_one_mul,←sub_eq_add_neg] using (signed_embeddings (R:=ZMod (aurMinus t)) t k ht (-1) (by simp)
      (by simpa [sub_eq_add_neg] using old)).2

theorem embed5 {t r : ℕ} (ht : Odd t) (hr : r%8=5) :
    aurPlus t ∣ aurMinus (t*r) ∧ aurMinus t ∣ aurPlus (t*r) := by
  let k := r/8
  have he : r=8*k+5 := by dsimp [k]; omega
  rw [he]
  constructor
  · apply (minus_zero ..).mpr
    have old := (plus_zero (aurPlus t) t).mp (dvd_refl _)
    simpa only [one_mul] using (signed_embeddings (R:=ZMod (aurPlus t)) t k ht 1 (by simp) (by simpa using old)).1
  · apply (plus_zero ..).mpr
    have old := (minus_zero (aurMinus t) t).mp (dvd_refl _)
    simpa only [neg_one_mul,sub_neg_eq_add] using (signed_embeddings (R:=ZMod (aurMinus t)) t k ht (-1) (by simp)
      (by simpa [sub_eq_add_neg] using old)).1
end Aurif

namespace Aurif

/-- The two integral Aurifeuillean factors of `2^(2*t)+1` for odd t. -/
theorem prod_parts {t : ℕ} (ht : Odd t) : aurPlus t * aurMinus t = 2^(2*t)+1 := by
  have hs : (t+1)/2+(t+1)/2 = t+1 := by obtain ⟨k,hk⟩ := ht; omega
  have hy : 2^((t+1)/2) * 2^((t+1)/2) = 2 * 2^t := by rw [← pow_add,hs,pow_succ']
  rw [Nat.mul_comm 2 t, pow_mul]
  unfold aurPlus aurMinus
  have hm := congrArg (fun n : ℕ => (2^t+1+2^((t+1)/2))*n) (Nat.sub_add_cancel (half_le t))
  nlinarith only [hm,hy]

/-- The two factors have no common prime: their difference is a power of two,
whereas their product is odd. -/
theorem coprime_parts {t : ℕ} (ht : Odd t) : Nat.Coprime (aurPlus t) (aurMinus t) := by
  by_contra h
  obtain ⟨p,hp,hP,hM⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hd : aurMinus t + 2 * 2^((t+1)/2) = aurPlus t := by
    unfold aurMinus aurPlus
    have hle := Nat.sub_add_cancel (half_le t)
    omega
  have hfactor : p ∣ 2*2^((t+1)/2) := (Nat.dvd_add_right hM).mp (hd ▸ hP)
  rw [← pow_succ'] at hfactor
  have peq := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hfactor)).resolve_left hp.ne_one
  subst p
  have hprod : 2 ∣ 2^(2*t)+1 := prod_parts ht ▸ dvd_mul_of_dvd_left hP _
  have hn : 0 < t := ht.pos
  have he : 2 ∣ 2^(2*t) := dvd_pow_self 2 (by omega)
  omega

/-- A common prime factor of the old source and the quotient for a prime
multiplier must itself be the multiplier. -/
theorem common_prime_quotient {x r P s : ℕ} (hr : r.Prime) (hro : Odd r)
    (hprod : x^r+1 = (x+1)*P) (hs : s.Prime) (hsp : s∣P) (hd : s∣x+1) : s = r := by
  obtain ⟨Q,hQ,hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z := x) hro
  have eq : Q = P := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos x)
    (hQ.symm.trans ((Nat.add_comm 1 (x^r)).trans hprod))
  subst P
  have hmod : Q ≡ r [MOD x+1] := hm
  have hms : Q % s = r % s := hmod.of_dvd hd
  have hsdiv : s ∣ r := Nat.dvd_of_mod_eq_zero (hms ▸ Nat.mod_eq_zero_of_dvd hsp)
  exact ((Nat.dvd_prime hr).mp hsdiv).resolve_left hs.ne_one

/-- An odd prime multiplier r which is 1 modulo 3 cannot be a shared
residue-two prime of the old source and its geometric quotient. -/
theorem fresh_of_quotient {x r P s : ℕ} (hr : r.Prime) (hro : Odd r) (hrs : r%3=1)
    (hprod : x^r+1 = (x+1)*P) (hs : s.Prime) (hs3 : s%3=2) (hsp : s∣P) : ¬s∣x+1 := by
  intro hd
  have heq := common_prime_quotient hr hro hprod hs hsp hd
  omega

end Aurif

namespace Aurif

/-- If the multiplying prime is absent already, every prime factor of the
geometric quotient is fresh. -/
theorem fresh_of_absent {x r P s : ℕ} (hr : r.Prime) (hro : Odd r) (ha : ¬r∣x+1)
    (hprod : x^r+1 = (x+1)*P) (hs : s.Prime) (hsp : s∣P) : ¬s∣x+1 := by
  intro hd
  have eq := common_prime_quotient hr hro hprod hs hsp hd
  exact ha (eq ▸ hd)

/-- For odd t prime to r−1, a prime r>5 cannot divide 4^t+1: otherwise
−4 has order dividing both t and r−1, so r divides 5. -/
theorem absent_of_coprime {t r : ℕ} (ht : Odd t) (hr : r.Prime) (h5 : 5 < r)
    (hc : t.Coprime (r-1)) : ¬r∣2^(2*t)+1 := by
  intro hd
  have : Fact r.Prime := ⟨hr⟩
  have hd' : r ∣ 4^t+1 := by simpa only [pow_mul,show (2:ℕ)^2 = 4 by decide] using hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd'
  push_cast at hz
  have hpow : (-4 : ZMod r)^t = 1 := by rw [ht.neg_pow]; linear_combination -hz
  have hnr : ¬ r ∣ 4 := fun h => (by omega : ¬r ≤ 4) (Nat.le_of_dvd (by decide) h)
  have hfour : (4 : ZMod r) ≠ 0 := by
    intro h
    apply hnr
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num only [Nat.cast_ofNat]; exact h)
  have hboth := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow) (ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr hfour))
  rw [hc.gcd_eq_one] at hboth
  have heq := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hboth)
  have hzero : (5 : ZMod r) = 0 := by linear_combination -heq
  have hr5 : r ∣ 5 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num only [Nat.cast_ofNat]; exact hzero)
  exact (Nat.not_le_of_gt h5) (Nat.le_of_dvd (by decide) hr5)

end Aurif

namespace Aurif

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (pmod_two_odd pmod_two_even)

/-- For odd t, the two signed factors have opposite nonzero residues modulo three. -/
private theorem residue_table {t : ℕ} (ht : t % 2 = 1) :
    aurPlus t % 3 = (if t % 4 = 1 then 2 else 1) ∧
      aurMinus t % 3 = (if t % 4 = 1 then 1 else 2) := by
  have hbase := pmod_two_odd (q := 2) (by decide) ht
  have hle := half_le t
  unfold aurPlus aurMinus
  by_cases ht4 : t % 4 = 1
  · have hhalf := pmod_two_odd (q := 2) (e := (t+1)/2) (by decide) (by omega)
    simp only [ht4, if_true]
    omega
  · have hhalf := pmod_two_even (q := 2) (e := (t+1)/2) (by decide) (by omega)
    simp only [ht4, if_false]
    omega

theorem parts_nonzero {t : ℕ} (ho : Odd t) :
    aurPlus t % 3 ≠ 0 ∧ aurMinus t % 3 ≠ 0 := by
  have ht := Nat.odd_iff.mp ho
  obtain ⟨hplus,hminus⟩ := residue_table ht
  by_cases h : t % 4 = 1 <;> simp [h] at hplus hminus <;> omega

/-- An exponent multiplier seven modulo eight reverses both signs. -/
theorem sign7 {t r : ℕ} (ho : Odd t) (hr : r % 8 = 7) :
    aurPlus (t*r) % 3 = (2 * (aurPlus t % 3)) % 3 ∧
      aurMinus (t*r) % 3 = (2 * (aurMinus t % 3)) % 3 := by
  have ht := Nat.odd_iff.mp ho
  have hr4 : r % 4 = 3 := by omega
  by_cases ht4 : t % 4 = 1
  · have h4 : (t*r) % 4 = 3 := by rw [Nat.mul_mod, ht4, hr4]
    have hnew := residue_table (t := t*r) (by omega)
    have hold := residue_table ht
    simp only [ht4, h4, if_true, if_false, Nat.reduceEqDiff] at hnew hold
    omega
  · have ht3 : t % 4 = 3 := by omega
    have h4 : (t*r) % 4 = 1 := by rw [Nat.mul_mod, ht3, hr4]
    have hnew := residue_table (t := t*r) (by omega)
    have hold := residue_table ht
    simp only [ht4, h4, if_true, if_false] at hnew hold
    omega

/-- An exponent multiplier five modulo eight reverses the two crossed signs. -/
theorem sign5 {t r : ℕ} (ho : Odd t) (hr : r % 8 = 5) :
    aurPlus (t*r) % 3 = (2 * (aurMinus t % 3)) % 3 ∧
      aurMinus (t*r) % 3 = (2 * (aurPlus t % 3)) % 3 := by
  have ht := Nat.odd_iff.mp ho
  have hr4 : r % 4 = 1 := by omega
  have h4 : (t*r) % 4 = t % 4 := by rw [Nat.mul_mod, hr4, mul_one, Nat.mod_mod]
  have hnew := residue_table (t := t*r) (by omega)
  have hold := residue_table ht
  rw [h4] at hnew
  by_cases ht4 : t % 4 = 1 <;> simp only [ht4, if_true, if_false] at hnew hold <;> omega

end Aurif

namespace Aurif

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

theorem quotient_two {A B : ℕ} (hA : A % 3 ≠ 0) (hAB : A ∣ B)
    (hm : B % 3 = (2*(A%3))%3) : ∃ u, B=A*u ∧ u%3=2 := by
  obtain ⟨u,hu⟩ := hAB
  refine ⟨u,hu,?_⟩
  rw [hu,Nat.mul_mod] at hm
  rcases (show A%3=1 ∨ A%3=2 by omega) with h | h <;> rw [h] at hm <;> omega

/-- Each signed quotient supplies its own new prime in the class two modulo three. -/
theorem pair_of_quotients {x r P M P' M' : ℕ} 
    (old : P*M=x+1) (newf : P'*M'=x^r+1) (cop : Nat.Coprime P' M')
    (hp : P%3≠0) (hm : M%3≠0) (dp : P ∣ P') (dm : M ∣ M')
    (mp : P'%3=(2*(P%3))%3) (mm : M'%3=(2*(M%3))%3)
    (fresh : ∀ {Q s : ℕ}, x^r+1=(x+1)*Q → s.Prime → s%3=2 → s∣Q → ¬ s∣x+1) :
    ∃ s t : ℕ, s≠t ∧ s.Prime ∧ s%3=2 ∧ s∣x^r+1 ∧ ¬s∣x+1 ∧
      t.Prime ∧ t%3=2 ∧ t∣x^r+1 ∧ ¬t∣x+1 := by
  obtain ⟨u,hu,h3u⟩ := quotient_two hp dp mp
  obtain ⟨v,hv,h3v⟩ := quotient_two hm dm mm
  obtain ⟨s,hs,hsu,hs3⟩ := exists_prime_mod3 u h3u
  obtain ⟨t,ht,htv,ht3⟩ := exists_prime_mod3 v h3v
  have Q : x^r+1=(x+1)*(u*v) := by rw [←newf,←old,hu,hv]; ac_rfl
  have ds : s∣P' := hu ▸ dvd_mul_of_dvd_right hsu _
  have dt : t∣M' := hv ▸ dvd_mul_of_dvd_right htv _
  have ne : s ≠ t := by
    rintro rfl
    exact hs.ne_one (Nat.eq_one_of_dvd_coprimes cop ds dt)
  exact ⟨s,t,ne,hs,hs3,newf ▸ dvd_mul_of_dvd_left ds _,
    fresh Q hs hs3 (dvd_mul_of_dvd_left hsu _),ht,ht3,newf ▸ dvd_mul_of_dvd_right dt _,
    fresh Q ht ht3 (dvd_mul_of_dvd_right htv _)⟩

end Aurif

namespace Aurif
open DyadicPrimeGrowth

/-- At a prime multiplier in the two indicated classes, both signed quotients
contribute a different prime, new to the entire dyadic seed. -/
theorem double_step {u p : ℕ} (hu : Odd u) (hp : p.Prime) (hp5 : 5 < p)
    (hc : u.Coprime (p-1)) (hm : p%8=5 ∨ p%8=7) :
    (seedPrimes (2*u)).card + 2 ≤ (seedPrimes (2*u*p)).card := by
  have hpo := hp.odd_of_ne_two (by omega)
  have ab := absent_of_coprime hu hp hp5 hc
  have fr {Q s : ℕ} (hQ : (2^(2*u))^p+1=(2^(2*u)+1)*Q) (hs : s.Prime) (_ : s%3=2)
      (hd : s∣Q) : ¬s∣2^(2*u)+1 := fresh_of_absent hp hpo ab hQ hs hd
  have prod := prod_parts (hu.mul hpo)
  have nprod : aurPlus (u*p)*aurMinus (u*p) = (2^(2*u))^p+1 := by
    rw [prod,←pow_mul,Nat.mul_assoc]
  have nz := parts_nonzero hu
  have cop := coprime_parts (hu.mul hpo)
  have pair : ∃ s t : ℕ, s≠t ∧ s.Prime ∧ s%3=2 ∧ s∣(2^(2*u))^p+1 ∧ ¬s∣2^(2*u)+1 ∧
      t.Prime ∧ t%3=2 ∧ t∣(2^(2*u))^p+1 ∧ ¬t∣2^(2*u)+1 := by
    rcases hm with m | m
    · obtain ⟨d1,d2⟩ := embed5 hu m
      obtain ⟨s1,s2⟩ := sign5 hu m
      exact pair_of_quotients ((Nat.mul_comm _ _).trans (prod_parts hu)) nprod cop
        nz.2 nz.1 d2 d1 s1 s2 fr
    · obtain ⟨d1,d2⟩ := embed7 hu m
      obtain ⟨s1,s2⟩ := sign7 hu m
      exact pair_of_quotients (prod_parts hu) nprod cop nz.1 nz.2 d1 d2 s1 s2 fr
  obtain ⟨s,t,hst,hs,hs3,ds,ns,ht,ht3,dt,nt⟩ := pair
  rw [←pow_mul] at ds dt
  have sm := mem_seed.mpr ⟨hs,hs3,ds⟩
  have tm := mem_seed.mpr ⟨ht,ht3,dt⟩
  have sn : s∉insert t (seedPrimes (2*u)) := by
    simp only [Finset.mem_insert,not_or]
    exact ⟨hst,fun h => ns (mem_seed.mp h).2.2⟩
  have tn : t∉seedPrimes (2*u) := fun h => nt (mem_seed.mp h).2.2
  have incl : insert s (insert t (seedPrimes (2*u))) ⊆ seedPrimes (2*u*p) :=
    Finset.insert_subset sm (Finset.insert_subset tm (seed_subset hpo))
  simpa only [Finset.card_insert_of_notMem sn,Finset.card_insert_of_notMem tn] using Finset.card_le_card incl

end Aurif

namespace Aurif
open DyadicPrimeGrowth

/-- For each prime factor of the odd exponent, count the new negative-residue
primes guaranteed by the factorization step. -/
def increment (r : ℕ) : ℕ := if r=5 then 1 else if 5<r ∧ (r%8=5 ∨ r%8=7) then 2 else 0

private theorem odd_list_product (L : List ℕ) (h : ∀ p ∈ L, Odd p) : Odd L.prod := by
  induction L with
  | nil => simp
  | cons p l ih => exact (h p (by simp)).mul (ih fun r hr => h r (List.mem_cons_of_mem p hr))

theorem count_gain {m r : ℕ} (ho : Odd m) (hr : r.Prime) (hor : Odd r)
    (hc : m.Coprime (r-1)) :
    (seedPrimes (2*m)).card + increment r ≤ (seedPrimes (2*m*r)).card := by
  by_cases h5 : r=5
  · subst r
    have hbase : 5 ∈ seedPrimes 2 := mem_seed.mpr ⟨by decide,by decide,by decide⟩
    have h5seed := seed_subset (b := 2) ho hbase
    simpa only [increment,if_true] using gain_one (Nat.mul_pos (by decide) ho.pos)
      (by simp : (2*m)%2=0) h5seed
  · by_cases hbig : 5<r ∧ (r%8=5 ∨ r%8=7)
    · simpa [increment,h5,hbig] using double_step ho hr hbig.1 hc hbig.2
    · simpa [increment,h5,hbig] using Finset.card_le_card (seed_subset (b := 2*m) hor)

/-- Build from the largest prime factor down. Every prime in the old product is at least the next multiplier r,
so that product is coprime to r−1. -/
theorem count_sorted (L : List ℕ) (hL : L.Pairwise (· ≤ ·))
    (hp : ∀ r ∈ L, r.Prime ∧ Odd r) :
    1 + (L.map increment).sum ≤ (seedPrimes (2*L.prod)).card := by
  induction L with
  | nil =>
    simpa using (Finset.card_pos.mpr
      (show (seedPrimes 2).Nonempty from ⟨5,mem_seed.mpr ⟨by decide,by decide,by decide⟩⟩))
  | cons r L ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp hL
    have htail : ∀ p ∈ L, p.Prime ∧ Odd p := fun p h => hp _ (List.mem_cons_of_mem r h)
    have hcop : L.prod.Coprime (r-1) := by
      apply Nat.coprime_list_prod_left_iff.mpr
      intro p h
      apply (htail p h).1.coprime_iff_not_dvd.mpr
      intro d
      have hr := (hp r (by simp)).1.two_le
      have := Nat.le_of_dvd (show 0<r-1 by omega) d
      have := hl p h
      omega
    have step := count_gain (odd_list_product L fun p h => (htail p h).2)
      (hp r (by simp)).1 (hp r (by simp)).2 hcop
    have rest := ih ht htail
    rw [show 2*L.prod*r=2*(r::L).prod by simp only [List.prod_cons]; ac_rfl] at step
    simp only [List.map_cons,List.sum_cons]
    omega

/-- A bound on 4^m+1 for every odd m, independent of unitary perfection. -/
theorem seed_budget {m : ℕ} (hm : Odd m) :
    1 + (m.primeFactorsList.map increment).sum ≤ (seedPrimes (2*m)).card := by
  have h0 : m ≠ 0 := hm.pos.ne'
  have hp : ∀ r ∈ m.primeFactorsList, r.Prime ∧ Odd r := by
    intro r hr
    obtain ⟨hprime,hd⟩ := (Nat.mem_primeFactorsList h0).mp hr
    refine ⟨hprime,hprime.odd_of_ne_two ?_⟩
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd)
  have gain := count_sorted _ (Nat.primeFactorsList_sorted m).pairwise hp
  rw [Nat.prod_primeFactorsList h0] at gain
  exact gain

theorem exponent_budget {n m : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hneg : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p % 2 = 0)
    (hm : Odd m) (ha : padicValNat 2 n = 2*m) :
    1 + (m.primeFactorsList.map increment).sum ≤ (S.filter (fun p => p%3=2)).card := by
  have gain := seed_budget hm
  apply gain.trans
  apply Finset.card_le_card
  intro p hmem
  have ho := seed_odd (Nat.mul_pos (by decide) hm.pos) hmem
  obtain ⟨hpp,h3,hd⟩ := mem_seed.mp hmem
  have h2m := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq n
  have h2in := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h,h.2.ne'⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬Odd 2) ho
  have hd' : p ∣ 1+2^n.factorization 2 := by rw [h2m,ha,add_comm]; exact hd
  have hn := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_of_dvd_two_mul
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.cop2 hpp hp2)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src h h2in hd')
  have hpf := Nat.mem_primeFactors.mpr ⟨hpp,hn,h.2.ne'⟩
  have he := hneg _ hpf h3
  have hpos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hpf
  exact Finset.mem_filter.mpr ⟨(hs p).mpr ⟨hpp,hp2,
    (hpp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩,h3⟩

end Aurif

namespace Aurif
open DyadicPrimeGrowth

/-- The exponent 182 exhibits both qualifying factors, 7 and 13. Its five
listed prime divisors persist at every odd multiple of 182. -/
theorem five_explicit {u : ℕ} (hu : Odd u) :
    ({5,29,53,113,1613} : Finset ℕ) ⊆ seedPrimes (182*u) := by
  refine Finset.Subset.trans ?_ (seed_subset hu)
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply mem_seed.mpr <;>
    norm_num [Nat.dvd_iff_mod_eq_zero]

end Aurif

#print axioms Aurif.double_step
#print axioms Aurif.seed_budget
#print axioms Aurif.exponent_budget
#print axioms Aurif.five_explicit
