import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.NormNum.Prime
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.LegendreSymbol.Basic
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1

namespace UnitarySeedLTE

/-- The contribution to a prime dividing a fixed dyadic source at its odd multiples. -/
theorem odd_multiplier {p b k u : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hd : p ∣ b^k + 1) (hu : Odd u) :
    (b^(k*u)+1).factorization p = (b^k+1).factorization p + u.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬ p ∣ b^k := fun hb => hp.not_dvd_one ((Nat.dvd_add_right hb).mp hd)
  simp only [Nat.factorization_def _ hp, pow_mul]
  simpa only [one_pow] using padicValNat.pow_add_pow hpo hd hn hu

/-- At every odd multiple of ten the two forced primes receive different base
multiplicities. This also records the corrections for factors in the multiplier. -/
theorem ten_valuations {u : ℕ} (hu : Odd u) :
    (2^(10*u)+1).factorization 5 = 2 + u.factorization 5 ∧
    (2^(10*u)+1).factorization 41 = 1 + u.factorization 41 := by
  have h5 := odd_multiplier (p := 5) (b := 2) (k := 10) (by decide) (by decide) (by decide) hu
  have h41 := odd_multiplier (p := 41) (b := 2) (k := 10) (by decide) (by decide) (by decide) hu
  have base : (2^10+1 : ℕ) = 5^2*41 := by decide
  have mul := Nat.factorization_mul (by decide : (5^2 : ℕ) ≠ 0) (by decide : (41 : ℕ) ≠ 0)
  have hf : (5 : ℕ).Prime := by decide
  have hg : (41 : ℕ).Prime := by decide
  have h5base : (2^10+1 : ℕ).factorization 5 = 2 := by
    rw [base,mul,Finsupp.add_apply, hf.factorization_pow,Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 41), add_zero]
  have h41base : (2^10+1 : ℕ).factorization 41 = 1 := by
    rw [base,mul,Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 41 ∣ 5^2),
      hg.factorization_self,zero_add]
  exact ⟨h5.trans (congrArg (· + u.factorization 5) h5base),
    h41.trans (congrArg (· + u.factorization 41) h41base)⟩

/-- If the odd multiplier is prime to 205, the dyadic source contributes
exactly two copies of 5 and exactly one copy of 41. -/
theorem ten_prime_to_seeds {u : ℕ} (hu : Odd u) (h5 : ¬ 5 ∣ u) (h41 : ¬ 41 ∣ u) :
    (2^(10*u)+1).factorization 5 = 2 ∧ (2^(10*u)+1).factorization 41 = 1 := by
  simpa only [Nat.factorization_eq_zero_of_not_dvd h5,Nat.factorization_eq_zero_of_not_dvd h41,
    Nat.add_zero] using ten_valuations hu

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

namespace UnitarySeedLTE

/-- A prime that first appears between two consecutive odd-prime power levels
is 1 modulo twice the new odd-prime power. -/
theorem fresh_order {x r s k : ℕ} (hr : r.Prime) (hro : Odd r)
    (hs : s.Prime) (hso : Odd s) (hd : s ∣ x^(r^(k+1))+1)
    (hnew : ¬ s ∣ x^(r^k)+1) : 2*r^(k+1) ∣ s-1 := by
  have : Fact r.Prime := ⟨hr⟩
  have : Fact s.Prime := ⟨hs⟩
  have criterion (m : ℕ) (hm : Odd m) : (-(x : ZMod s))^m = 1 ↔ s ∣ x^m+1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_pow,Nat.cast_one,hm.neg_pow]
    constructor <;> intro h <;> linear_combination -h
  have hnot : ¬ (-(x : ZMod s))^(r^k) = 1 := fun h => hnew ((criterion _ (hro.pow)).mp h)
  have hfin := (criterion _ (hro.pow (n := k+1))).mpr hd
  have ho := orderOf_eq_prime_pow hnot hfin
  have hz : -(x : ZMod s) ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ hr.ne_zero)] at hfin
    exact zero_ne_one hfin
  have hdiv := ZMod.orderOf_dvd_card_sub_one hz
  rw [ho] at hdiv
  have htwo : 2 ∣ s-1 := by obtain ⟨w,hw⟩ := hso; omega
  exact (hro.pow (n := k+1)).coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hdiv

end UnitarySeedLTE

namespace UnitarySeedLTE

/-- For square bases the fresh-prime progression contains a factor four. -/
theorem fresh_order_square {y r s k : ℕ} (hr : r.Prime) (hro : Odd r)
    (hs : s.Prime) (hso : Odd s) (hd : s ∣ (y^2)^(r^(k+1))+1)
    (hnew : ¬ s ∣ (y^2)^(r^k)+1) : 4*r^(k+1) ∣ s-1 := by
  have : Fact s.Prime := ⟨hs⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have heq : ((y : ZMod s)^(r^(k+1)))^2 = -1 := by
    rw [← pow_mul,Nat.mul_comm (r^(k+1)) 2,pow_mul]
    exact eq_neg_iff_add_eq_zero.mpr hz
  have hmod := ZMod.mod_four_ne_three_of_sq_eq_neg_one heq
  have ho := Nat.odd_iff.mp hso
  have h4 : 4 ∣ s-1 := by omega
  have hcop : Nat.Coprime 4 (r^(k+1)) := (hro.pow (n := k+1)).coprime_two_left.pow_left 2
  exact hcop.mul_dvd_of_dvd_of_dvd h4 ((dvd_mul_left (r^(k+1)) 2).trans (fresh_order hr hro hs hso hd hnew))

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

/-- Each occurrence of an original seed prime can be spent as a multiplier.
Old primes persist, so repetitions count separately. -/
theorem gain_list {b : ℕ} (hb : 0 < b) (he : b % 2 = 0)
    (L : List ℕ) (hL : ∀ p ∈ L, p ∈ seedPrimes b) :
    (seedPrimes b).card + L.length ≤ (seedPrimes (b * L.prod)).card := by
  induction L generalizing b with
  | nil => simp
  | cons r L ih =>
    have hr := hL r (by simp)
    have hp := (mem_seed.mp hr).1.pos
    have ho := seed_odd hb hr
    have hmod : (b*r) % 2 = 0 := by rw [Nat.mul_mod, he]; simp
    have hL' : ∀ p ∈ L, p ∈ seedPrimes (b*r) := by
      intro p h
      exact seed_subset ho (hL _ (List.mem_cons_of_mem _ h))
    have H := ih (Nat.mul_pos hb hp) hmod hL'
    have K := gain_one hb he hr
    simp only [List.prod_cons, List.length_cons, ← Nat.mul_assoc]
    omega

/-- For a general odd multiplier, count its prime factors with multiplicity
whenever they were already divisors of the original seed. -/
theorem gain_filtered (B : Finset ℕ) {b : ℕ} (hb : 0 < b) (he : b % 2 = 0)
    (hB : B ⊆ seedPrimes b) (L : List ℕ) (hodd : ∀ r ∈ L, Odd r) :
    (seedPrimes b).card + (L.filter (fun r => r ∈ B)).length ≤
      (seedPrimes (b * L.prod)).card := by
  induction L generalizing b with
  | nil => simp
  | cons r L ih =>
    have ho := hodd r (by simp)
    have hr : 0 < r := by obtain ⟨j,hj⟩ := ho; omega
    have hev : (b*r) % 2 = 0 := by rw [Nat.mul_mod, he]; simp
    have sub := seed_subset (b := b) ho
    have step := ih (Nat.mul_pos hb hr) hev (hB.trans sub)
      (fun p hp => hodd p (List.mem_cons_of_mem _ hp))
    have V := Finset.card_le_card sub
    by_cases h : r ∈ B
    · have gain := gain_one hb he (hB h)
      simp only [List.filter_cons, decide_eq_true h, if_true, List.length_cons,
        List.prod_cons, ← Nat.mul_assoc]
      omega
    · simp [h, ← Nat.mul_assoc]
      omega

theorem odd_multiplier_bound {b u : ℕ} (hb : 0 < b) (he : b % 2 = 0) (hu : Odd u) :
    (seedPrimes b).card + (u.primeFactorsList.filter (fun r => r ∈ seedPrimes b)).length ≤
      (seedPrimes (b*u)).card := by
  have hu0 : u ≠ 0 := by obtain ⟨j,hj⟩ := hu; omega
  have ho : ∀ r ∈ u.primeFactorsList, Odd r := by
    intro r hr
    obtain ⟨h,d⟩ := (Nat.mem_primeFactorsList hu0).mp hr
    apply h.odd_of_ne_two
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr d)
  simpa only [Nat.prod_primeFactorsList hu0] using
    gain_filtered (seedPrimes b) hb he (Finset.Subset.refl _) u.primeFactorsList ho


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (fermat_src)

/-- In H2 every negative seed divisor is repeated, including the distinguished q. -/
theorem seed_subset_repeated {n q : ℕ} {S : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hqS : q ∈ S)
    (huq : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q) :
    seedPrimes (padicValNat 2 n) ⊆ S.filter (fun p => p % 3 = 2) := by
  intro p hp
  obtain ⟨h,m,d⟩ := mem_seed.mp hp
  apply Finset.mem_filter.mpr
  refine ⟨?_,m⟩
  rcases fermat_src hu hS huq h m d with h | h
  · simpa [h] using hqS
  · exact h

end DyadicPrimeGrowth

namespace DyadicPrimeGrowth

theorem five_power_support {n q k u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (heq : 5 ≤ n.factorization q)
    (huq : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 1 → p = q)
    (hu : Odd u) (ha : padicValNat 2 n = 2*5^k*u) :
    k+1 ≤ (S.filter (fun p => p%3=2)).card := by
  have hqS := (hS q).mpr ⟨Nat.prime_of_mem_primeFactors hq, hq2,
    ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  have h5 : 5 ∈ seedPrimes 2 := mem_seed.mpr ⟨by decide,by decide,by decide⟩
  have hL : ∀ p ∈ List.replicate k 5, p ∈ seedPrimes 2 := by
    intro p hp
    simpa [(List.eq_of_mem_replicate hp)] using h5
  have grow := gain_list (b := 2) (by decide) (by decide) (List.replicate k 5) hL
  simp only [List.length_replicate, List.prod_replicate] at grow
  have start := Finset.card_pos.mpr (show (seedPrimes 2).Nonempty from ⟨5,h5⟩)
  have mid := Finset.card_le_card (seed_subset (b := 2*5^k) hu)
  have last := Finset.card_le_card (seed_subset_repeated hn hS hqS huq)
  rw [ha] at last
  omega

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
/-- Two certificates for three distinct repeated primes. -/
theorem explicit_seeds :
    ({5,41,101} : Finset ℕ) ⊆ seedPrimes 50 ∧ ({5,41,821} : Finset ℕ) ⊆ seedPrimes 410 := by
  constructor <;> intro p hp <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hp <;>
    rcases hp with rfl | rfl | rfl <;> apply mem_seed.mpr <;> norm_num [Nat.dvd_iff_mod_eq_zero]

end DyadicPrimeGrowth

namespace SparseDescent

theorem reduce {a r : ℕ} (ha : 0<a) (hae : a%2=0) (hr : r.Prime)
    (hr2 : r≠2) (hrd : r∣a) (hseed : r∣2^a+1) :
    0<a/r ∧ (a/r)%2=0 ∧ a/r∣a ∧ a/r<a ∧ a=(a/r)*r ∧ r∣2^(a/r)+1 := by
  have hmul := Nat.div_mul_cancel hrd
  have hpos : 0<a/r := Nat.div_pos (Nat.le_of_dvd ha hrd) hr.pos
  have hlt : a/r<a := Nat.div_lt_self ha hr.one_lt
  have hd : a/r∣a := ⟨r,hmul.symm⟩
  have hmod := congrArg (fun t : ℕ => t%2) hmul
  change (a/r*r)%2=a%2 at hmod
  rw [Nat.mul_mod,Nat.odd_iff.mp (hr.odd_of_ne_two hr2),Nat.mul_one,Nat.mod_mod] at hmod
  have hde : (a/r)%2=0 := hmod.trans hae
  let : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr hseed
  push_cast at hz
  have hf : (2 : ZMod r)^a = 2^(a/r) := by
    conv_lhs => rw [←hmul,pow_mul,ZMod.pow_card]
  rw [hf] at hz
  refine ⟨hpos,hde,hd,hlt,hmul.symm,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  exact hz

theorem reduce_seed {a r : ℕ} (ha : 0<a) (hae : a%2=0) (hr : r.Prime)
    (_hr3 : r%3=2) (hrd : r∣a) (hseed : r∣2^a+1) :
    0<a/r ∧ (a/r)%2=0 ∧ a/r∣a ∧ a/r<a ∧ a=(a/r)*r ∧ r∣2^(a/r)+1 := by
  have hr2 : r≠2 := by
    rintro rfl
    have := dvd_pow_self 2 (show a≠0 by omega)
    omega
  exact reduce ha hae hr hr2 hrd hseed

end SparseDescent

namespace SparseDescent

/-- Iterating the one-step upper bound at most K times bounds the starting exponent
whenever all exponents above B admit a descent of strictly smaller natural rank. -/
theorem iterated_seed_bound {a B K : ℕ} (C : ℕ → ℕ)
    (ha : 0 < a) (hae : Even a) (hK : C a ≤ K)
    (down : ∀ x, 0 < x → x ∣ a → Even x → B < x →
      ∃ b, 0 < b ∧ b ∣ a ∧ Even b ∧ b < x ∧ C b < C x ∧ x ≤ b * (2^b + 1)) :
    a ≤ (fun x : ℕ => x * (2^x + 1))^[K] B := by
  let G (x : ℕ) := x * (2^x + 1)
  have monoG : ∀ {x y : ℕ}, x ≤ y → G x ≤ G y := by
    intro x y h
    exact Nat.mul_le_mul h (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) h) 1)
  have grow (x : ℕ) : x ≤ G x := by
    dsimp [G]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left x (Nat.succ_le_succ (Nat.zero_le ((2:ℕ)^x)))
  have base (k : ℕ) : B ≤ G^[k] B := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Nat.le_trans ih (grow _)
  have bounded (k : ℕ) : ∀ x, 0 < x → x ∣ a → Even x → C x ≤ k → x ≤ G^[k] B := by
    induction k with
    | zero =>
      intro x hx hxa hxe hc
      change x ≤ B
      by_contra! h
      obtain ⟨b,_,_,_,_,hb,_⟩ := down x hx hxa hxe h
      omega
    | succ k ih =>
      intro x hx hxa hxe hc
      by_cases hsmall : x ≤ B
      · exact Nat.le_trans hsmall (base _)
      · obtain ⟨b,hb,hba,hbe,_,hr,hs⟩ := down x hx hxa hxe (by omega)
        rw [Function.iterate_succ_apply']
        exact Nat.le_trans hs (monoG (ih b hb hba hbe (by omega)))
  exact bounded K a ha (dvd_refl _) hae hK

end SparseDescent

namespace DyadicPrimeGrowth

/-- Bound an even exponent in terms of its terminal even divisors and the number
of distinct negative-residue seed primes. A terminal divisor has no prime
congruent to two modulo three dividing both itself and its own seed. -/
theorem terminal_bound {a B K : ℕ} (ha : 0 < a) (he : a % 2 = 0)
    (hK : (seedPrimes a).card ≤ K)
    (hB : ∀ b, 0 < b → b ∣ a → b % 2 = 0 →
      (∀ r ∈ seedPrimes b, ¬ r ∣ b) → b ≤ B) :
    a ≤ (fun x : ℕ => x * (2^x+1))^[K] B := by
  apply SparseDescent.iterated_seed_bound (C := fun x => (seedPrimes x).card)
    ha (Nat.even_iff.mpr he) hK
  intro x hx hxa hxe hxB
  have hxe' := Nat.even_iff.mp hxe
  obtain ⟨r,hr,hrx⟩ : ∃ r ∈ seedPrimes x, r ∣ x := by
    by_contra! hnone
    exact (Nat.not_le_of_lt hxB) (hB x hx hxa hxe' hnone)
  obtain ⟨hp,hm,hd⟩ := mem_seed.mp hr
  obtain ⟨hb,hbe,hbx,hlt,heq,hs⟩ :=
    SparseDescent.reduce_seed hx hxe' hp hm hrx hd
  have gain := gain_one hb hbe (mem_seed.mpr ⟨hp,hm,hs⟩)
  rw [← heq] at gain
  refine ⟨x/r,hb,hbx.trans hxa,Nat.even_iff.mpr hbe,hlt,gain,?_⟩
  calc
    x = (x/r)*r := heq
    _ ≤ (x/r)*(2^(x/r)+1) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) hs)

end DyadicPrimeGrowth

#print axioms DyadicPrimeGrowth.odd_multiplier_bound
#print axioms DyadicPrimeGrowth.five_power_support
#print axioms DyadicPrimeGrowth.explicit_seeds

#print axioms DyadicPrimeGrowth.terminal_bound
#print axioms UnitarySeedLTE.fresh_order_square
