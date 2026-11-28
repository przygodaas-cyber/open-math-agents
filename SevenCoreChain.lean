import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A seven-prime balance with one repeated odd prime forces two distinct
large simple odd prime divisors. In the standard dyadic singleton alternatives
their lower bounds are 262147 and 116917561. Everything is proved directly
from the displayed rational balance and the stated prime-size hypotheses. -/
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

end SuccessorParity


namespace SingletonChain

private theorem neg_only {a e z r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p % 3 = 1) (hz : z.Prime)
    (hr : r.Prime) (h3 : r%3=2)
    (hd : r ∣ 2^a*4196191*z^e*∏ p ∈ P, p) : r=2 ∨ r=z := by
  rcases hr.dvd_mul.mp hd with h | h
  · rcases hr.dvd_mul.mp h with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
      · rw [show 4196191=31*223*607 by decide] at h
        rcases hr.dvd_mul.mp h with h | h
        · rcases hr.dvd_mul.mp h with h | h
          · have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h; omega
          · have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 223)).mp h; omega
        · have := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 607)).mp h; omega
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hz).mp (hr.dvd_of_dvd_pow h))
  · obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp h
    have he := (Nat.prime_dvd_prime_iff_eq hr (hP p hp).1).mp hd
    have := (hP p hp).2
    omega

private theorem row {m z : ℕ} (hm : m%3=2) (hz : z≠2) (hz3 : z%3=2)
    (honly : ∀ r, r.Prime → r%3=2 → r∣m → r=2 ∨ r=z) :
    (m.factorization 2 + m.factorization z)%2=1 := by
  let T := m.primeFactors.filter (fun r => r%3=2)
  have hsub : T ⊆ {2,z} := by
    intro r hr
    obtain ⟨hin,h3⟩ := Finset.mem_filter.mp hr
    rcases honly r (Nat.prime_of_mem_primeFactors hin) h3 (Nat.dvd_of_mem_primeFactors hin) with h|h <;> simp [h]
  have he : ∑ r ∈ T, m.factorization r = ∑ r ∈ ({2,z} : Finset ℕ), m.factorization r := by
    apply Finset.sum_subset hsub
    intro r hr hrt
    by_contra hval
    have hin : r ∈ m.primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]; exact hval
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with h | h
    · subst r; exact hrt (Finset.mem_filter.mpr ⟨hin,by decide⟩)
    · subst r
      exact hrt (Finset.mem_filter.mpr ⟨hin,hz3⟩)
  have hm' := SuccessorParity.residue_two_mass hm
  change (∑ r ∈ T, m.factorization r)%2 = 1 at hm'
  rwa [he, Finset.sum_pair hz.symm] at hm'

private theorem root_exclusion {p x e : ℕ} (hp : p.Prime) (h4 : p%4=3) (he : e%2=0) :
    ¬p∣x^e+1 := by
  intro hd
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (x^e+1) p).mpr hd
  push_cast at hz
  apply (ZMod.mod_four_ne_three_of_sq_eq_neg_one (p:=p) (y:=(x:ZMod p)^(e/2)) ?_) h4
  rw [← pow_mul, show e/2*2=e by omega]
  exact eq_neg_of_add_eq_zero_left hz

/-- From a seven-prime balance, every odd-multiplicity donor to z has a
strictly larger simple prime parent. -/
theorem donor_parent {a e z p : ℕ} {P : Finset ℕ}
    (hE : (2^a+1)*4194304*(z^e+1)*(∏ t ∈ P, (t+1)) = 2^a*4196191*z^e*∏ t ∈ P, t)
    (ha : a%2=0) (he : e%2=0) (hz : z.Prime) (hz2 : z≠2) (hz3 : z%3=2)
    (hP : ∀ t ∈ P, t.Prime ∧ t%3=1) (hp : p∈P)
    (hval : (p+1).factorization z%2=1) :
    p%4=3 ∧ 4*z≤p+1 ∧ ∃ q∈P, p∣q+1 ∧ 2*p≤q+1 := by
  have hpp := (hP p hp).1
  have hp3 := (hP p hp).2
  have hd : p+1 ∣ 2^a*4196191*z^e*∏ t ∈ P, t := by
    rw [←hE]
    exact (Finset.dvd_prod_of_mem (fun t => t+1) hp).trans (dvd_mul_left _ _)
  have hrow := row (z:=z) (m:=p+1) (by omega) hz2 hz3
    (fun r hr hr3 hv => neg_only hP hz hr hr3 (hv.trans hd))
  have hp2 : p≠2 := by omega
  have hpodd := hpp.odd_of_ne_two hp2
  have hvpos := Nat.prime_two.factorization_pos_of_dvd (n:=p+1) (by omega)
    (show 2 ∣ p+1 by have := Nat.odd_iff.mp hpodd; omega)
  have hfour : 4∣p+1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr
    (show 2≤(p+1).factorization 2 by omega)
  have hzd : z∣p+1 := Nat.dvd_of_factorization_pos (by omega)
  have hcop : Nat.Coprime 4 z := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => hz2.symm ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp h))).pow_left 2
  have hlarge := Nat.le_of_dvd (by omega : 0<p+1) (hcop.mul_dvd_of_dvd_of_dvd hfour hzd)
  have h4 : p%4=3 := by omega
  refine ⟨h4,hlarge,?_⟩
  have hsrc : p∣(2^a+1)*4194304*(z^e+1)*(∏ t ∈ P, (t+1)) := by
    rw [hE]; exact (Finset.dvd_prod_of_mem (fun t => t) hp).trans (dvd_mul_left _ _)
  rcases hpp.dvd_mul.mp hsrc with h | h
  · rcases hpp.dvd_mul.mp h with h | h
    · rcases hpp.dvd_mul.mp h with h | h
      · exact (root_exclusion hpp h4 ha h).elim
      · rw [show 4194304=2^22 by decide] at h
        exact (hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h))).elim
    · exact (root_exclusion hpp h4 he h).elim
  · obtain ⟨q,hq,hdq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp h
    refine ⟨q,hq,hdq,?_⟩
    have hq3 := (hP q hq).2
    obtain ⟨k,hk⟩ := hdq
    have hk2 : 2≤k := by
      by_contra! hlt
      rcases (show k=0 ∨ k=1 by omega) with rfl | rfl
      · rw [Nat.mul_zero] at hk; omega
      · rw [Nat.mul_one] at hk; omega
    calc 2*p ≤ k*p := Nat.mul_le_mul_right _ hk2
         _ = q+1 := by rw [hk,Nat.mul_comm]

/-- Every singleton balance in the 607 branch contains an odd-valuation
donor and a strictly larger parent in the simple-prime set. -/
theorem chain {a e z : ℕ} {P : Finset ℕ}
    (hE : (2^a+1)*4194304*(z^e+1)*(∏ t ∈ P, (t+1)) = 2^a*4196191*z^e*∏ t ∈ P, t)
    (ha : a%2=0) (ha0 : 0<a) (he : e%2=0) (he0 : 0<e)
    (hz : z.Prime) (hz2 : z≠2) (hz3 : z%3=2)
    (hP : ∀ t ∈ P, t.Prime ∧ t%3=1) :
    ∃ p∈P, ∃ q∈P, p%4=3 ∧ (p+1).factorization z%2=1 ∧ 4*z≤p+1 ∧
      p∣q+1 ∧ 2*p≤q+1 := by
  have hbin : 2^a+1∣2^a*4196191*z^e*∏ t ∈ P, t := by
    rw [← hE]; exact ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hpow : 2^a % 3=1 := by
    rw [show a=2*(a/2) by omega,pow_mul]
    change ((2:ℕ)^2)^(a/2) ≡ 1 [MOD 3]
    simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (a/2)
  have htwo : 2∣2^a := dvd_pow_self 2 (by omega)
  have hbin2 : (2^a+1).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hpar := row (z:=z) (m:=2^a+1) (by omega) hz2 hz3
    (fun r hr hr3 hd => neg_only hP hz hr hr3 (hd.trans hbin))
  rw [hbin2,zero_add] at hpar
  have zero_two : ¬z∣2 := fun h => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp h)
  have zero_power : ¬z∣2^a := fun h => zero_two (hz.dvd_of_dvd_pow h)
  have zero_C : ¬z∣4194304 := by rw [show 4194304=2^22 by decide]; exact fun h => zero_two (hz.dvd_of_dvd_pow h)
  have zero_D : ¬z∣4196191 := by
    rw [show 4196191=31*223*607 by decide]
    intro h
    rcases hz.dvd_mul.mp h with h|h
    · rcases hz.dvd_mul.mp h with h|h
      · have := (Nat.prime_dvd_prime_iff_eq hz (by norm_num : Nat.Prime 31)).mp h; omega
      · have := (Nat.prime_dvd_prime_iff_eq hz (by norm_num : Nat.Prime 223)).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq hz (by norm_num : Nat.Prime 607)).mp h; omega
  have zero_Z : ¬z∣z^e+1 := fun h => hz.not_dvd_one <|
    (Nat.dvd_add_right (dvd_pow_self z (by omega : e≠0))).mp h
  have zero_P : ¬z∣∏ t∈P,t := by
    intro h
    obtain ⟨t,ht,hd⟩ := (Prime.dvd_finsetProd_iff hz.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hz (hP t ht).1).mp hd
    have := (hP t ht).2
    omega
  have pNZ : (∏ t∈P,t) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t ht => (hP t ht).1.ne_zero)
  have sNZ : (∏ t∈P,(t+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => Nat.succ_ne_zero t)
  have hval := congrArg (fun u:ℕ => u.factorization z) hE
  change ((2^a+1)*4194304*(z^e+1)*(∏ t∈P,(t+1))).factorization z =
    (2^a*4196191*z^e*∏ t∈P,t).factorization z at hval
  have hbinNZ : 2^a+1≠0 := by omega
  have hrepNZ : z^e+1≠0 := by omega
  have hbinPowNZ : (2:ℕ)^a≠0 := pow_ne_zero _ (by decide)
  have hrepPowNZ : z^e≠0 := pow_ne_zero _ hz.ne_zero
  have hCNZ : (4194304:ℕ)≠0 := by decide
  have hDNZ : (4196191:ℕ)≠0 := by decide
  rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero hbinNZ hCNZ) hrepNZ) sNZ,
    Nat.factorization_mul (mul_ne_zero hbinNZ hCNZ) hrepNZ,
    Nat.factorization_mul hbinNZ hCNZ,
    Nat.factorization_mul (mul_ne_zero (mul_ne_zero hbinPowNZ hDNZ) hrepPowNZ) pNZ,
    Nat.factorization_mul (mul_ne_zero hbinPowNZ hDNZ) hrepPowNZ,
    Nat.factorization_mul hbinPowNZ hDNZ] at hval
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd zero_power,
    Nat.factorization_eq_zero_of_not_dvd zero_C, Nat.factorization_eq_zero_of_not_dvd zero_D,
    Nat.factorization_eq_zero_of_not_dvd zero_Z, Nat.factorization_eq_zero_of_not_dvd zero_P,
    Nat.factorization_pow_self hz, add_zero, zero_add] at hval
  rw [Nat.factorization_prod_apply (g:=fun t=>t+1) (fun _ _ => by omega)] at hval
  have hex : ∃ p∈P, (p+1).factorization z%2=1 := by
    by_contra! hno
    have hall (p) (hp:p∈P) : (p+1).factorization z%2=0 := by have := hno p hp; omega
    have hs : (∑ t∈P,(t+1).factorization z)%2=0 := by
      rw [Finset.sum_nat_mod,Finset.sum_eq_zero hall]; rfl
    omega
  obtain ⟨p,hp,hv⟩ := hex
  obtain ⟨h4,hl,q,hq,hd,hlq⟩ := donor_parent hE ha he hz hz2 hz3 hP hp hv
  exact ⟨p,hp,q,hq,h4,hv,hl,hd,hlq⟩

end SingletonChain



namespace SingletonChain
def smallSmooth (m : ℕ) : Prop :=
  ∀ t∈m.primeFactors, t=2 ∨ t=31 ∨ t=223 ∨ t=607

instance (m : ℕ) : Decidable (smallSmooth m) := by
  unfold smallSmooth; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem h_options : ∀ h : Fin 894, h.val%4=0 → h.val%3=1 →
    smallSmooth h → h.val=4 ∨ h.val=16 ∨ h.val=64 ∨ h.val=124 ∨
      h.val=256 ∨ h.val=496 ∨ h.val=892 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem k_options : ∀ k : Fin 446, k.val%2=0 → k.val%3=2 →
    smallSmooth k → k.val=2 ∨ k.val=8 ∨ k.val=32 ∨ k.val=62 ∨
      k.val=128 ∨ k.val=248 := by decide +kernel

set_option maxHeartbeats 2500000 in
/-- Among the short multiplier pairs surviving all small-prime restrictions,
no two prime steps occur below 116917561. -/
theorem sieve {p q h k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp4 : p%4=3) (hp3 : p%3=1) (hq3 : q%3=1)
    (hh : p+1=h*65537) (hk : q+1=k*p)
    (H : h<894 → smallSmooth h) (K : k<446 → smallSmooth k) : 116917561 ≤ q := by
  by_contra! hqsmall
  have hp2 : p%2=1 := by omega
  have hq2 := (Nat.Prime.mod_two_eq_one_iff_ne_two hq).mpr (show q≠2 by omega)
  have hk2 : k%2=0 := by
    have hd := congrArg (fun x:ℕ => x%2) hk
    change (q+1)%2=(k*p)%2 at hd
    rw [Nat.mul_mod,hp2,Nat.mul_one,Nat.mod_mod] at hd
    omega
  have hk3 : k%3=2 := by
    have hd := congrArg (fun x:ℕ => x%3) hk
    change (q+1)%3=(k*p)%3 at hd
    rw [Nat.mul_mod,hp3,Nat.mul_one,Nat.mod_mod] at hd
    omega
  have hkt : 2≤k := by omega
  have hv : 2*p≤q+1 := hk ▸ Nat.mul_le_mul_right _ hkt
  have hsmall : h<894 := by omega
  have ho := h_options ⟨h,hsmall⟩ (by change h%4=0; omega)
    (by change h%3=1; omega) (H hsmall)
  change h=4 ∨ h=16 ∨ h=64 ∨ h=124 ∨ h=256 ∨ h=496 ∨ h=892 at ho
  have pval : p=262147 := by
    rcases ho with hl|hl|hl|hl|hl|hl|hl
    · omega
    · exact (Nat.not_prime_of_dvd_of_lt (show 19∣p by omega) (by decide) (by omega) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (show 53∣p by omega) (by decide) (by omega) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (show 7∣p by omega) (by decide) (by omega) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (show 3079∣p by omega) (by decide) (by omega) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (show 61∣p by omega) (by decide) (by omega) hp).elim
    · exact (Nat.not_prime_of_dvd_of_lt (show 839∣p by omega) (by decide) (by omega) hp).elim
  subst p
  have ksmall : k<446 := by omega
  have ko := k_options ⟨k,ksmall⟩ hk2 hk3 (K ksmall)
  change k=2 ∨ k=8 ∨ k=32 ∨ k=62 ∨ k=128 ∨ k=248 at ko
  rcases ko with kl|kl|kl|kl|kl|kl
  · exact Nat.not_prime_of_dvd_of_lt (show 7∣q by omega) (by decide) (by omega) hq
  · exact Nat.not_prime_of_dvd_of_lt (show 5∣q by omega) (by decide) (by omega) hq
  · exact Nat.not_prime_of_dvd_of_lt (show 2017∣q by omega) (by decide) (by omega) hq
  · exact Nat.not_prime_of_dvd_of_lt (show 19∣q by omega) (by decide) (by omega) hq
  · exact Nat.not_prime_of_dvd_of_lt (show 5∣q by omega) (by decide) (by omega) hq
  · exact Nat.not_prime_of_dvd_of_lt (show 5∣q by omega) (by decide) (by omega) hq

/-- A small divisor of the global seven-core denominator has support only
on the four unsaturated small primes. -/
theorem smooth_of_dvd {a e z m : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ 894≤p) (hz : z.Prime) (hzL : 894≤z)
    (hm : m<894) (hm0 : 0<m)
    (hd : m∣2^a*4196191*z^e*∏ p∈P,p) : smallSmooth m := by
  intro r hr
  obtain ⟨hpr,hrm,_⟩ := Nat.mem_primeFactors.mp hr
  have hlt := Nat.le_of_dvd hm0 hrm
  have hd' := hrm.trans hd
  rcases hpr.dvd_mul.mp hd' with h|h
  · rcases hpr.dvd_mul.mp h with h|h
    · rcases hpr.dvd_mul.mp h with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))
      · rw [show 4196191=31*223*607 by decide] at h
        rcases hpr.dvd_mul.mp h with h|h
        · rcases hpr.dvd_mul.mp h with h|h
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpr (by norm_num : Nat.Prime 31)).mp h))
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpr (by norm_num : Nat.Prime 223)).mp h)))
        · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hpr (by norm_num : Nat.Prime 607)).mp h)))
    · have := (Nat.prime_dvd_prime_iff_eq hpr hz).mp (hpr.dvd_of_dvd_pow h); omega
  · obtain ⟨p,hp,hrp⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hpr (hP p hp).1).mp hrp
    have := (hP p hp).2
    omega
end SingletonChain


namespace SingletonChain
/-- Each individual extra prime already satisfies the size bound by comparison
of its own abundancy factor to the complete seven-prime residual ratio. -/
theorem extra_minimum {a e z : ℕ} {P : Finset ℕ}
    (hE : (2^a+1)*4194304*(z^e+1)*(∏ t ∈ P, (t+1)) = 2^a*4196191*z^e*∏ t ∈ P, t)
    (hz : z.Prime) (hp : ∀ t∈P,t.Prime) {p : ℕ} (hpP : p∈P) : 2223≤p := by
  classical
  let Q := P.erase p
  have Qpos : 0 < ∏ t∈Q,t := Finset.prod_pos (fun t ht=> (hp t (Finset.mem_of_mem_erase ht)).pos)
  have Qle : (∏ t∈Q,t) ≤ ∏ t∈Q,(t+1) := Finset.prod_le_prod'
    (fun _ _=> Nat.le_succ _)
  have eqp : (∏ t∈P,t)=p*∏t∈Q,t := (Finset.mul_prod_erase P (fun t=>t) hpP).symm
  have eqs : (∏ t∈P,(t+1))=(p+1)*∏t∈Q,(t+1) := (Finset.mul_prod_erase P (fun t=>t+1) hpP).symm
  rw [eqp,eqs] at hE
  let K := 2^a*z^e*∏ t∈Q,t
  have zpos := hz.pos
  have Kpos : 0<K := by dsimp [K]; positivity
  have hle : 4194304*(p+1)*K ≤ 4196191*p*K := calc
    _ = 2^a*4194304*z^e*((p+1)*∏t∈Q,t) := by dsimp [K]; ring
    _ ≤ (2^a+1)*4194304*(z^e+1)*((p+1)*∏t∈Q,(t+1)) := by gcongr <;> omega
    _ = 4196191*p*K := by rw [hE]; dsimp [K]; ring
  have hc := Nat.le_of_mul_le_mul_right hle Kpos
  omega
end SingletonChain

namespace SingletonChain

private theorem residual_class {a e z : ℕ} {P : Finset ℕ}
    (hE : (2^a+1)*4194304*(z^e+1)*(∏ t ∈ P, (t+1)) = 2^a*4196191*z^e*∏ t ∈ P, t)
    (hz3 : z%3=2) (hP : ∀ t∈P, t.Prime ∧ 894≤t) :
    ∀ p∈P, p%3=1 := by
  intro p hp
  have hthree : Nat.Prime 3 := by decide
  have hnone (t) (ht:t∈P) : ¬3∣t := by
    intro hd; have := (Nat.prime_dvd_prime_iff_eq hthree (hP t ht).1).mp hd
    have := (hP t ht).2; omega
  have hp0 : p%3≠0 := fun h=> hnone p hp (Nat.dvd_of_mod_eq_zero h)
  by_contra h
  have hd : 3∣p+1 := by omega
  have hm : 3∣2^a*4196191*z^e*∏ t∈P,t := by
    rw [←hE]; exact hd.trans ((Finset.dvd_prod_of_mem (fun t=>t+1) hp).trans (dvd_mul_left _ _))
  rcases hthree.dvd_mul.mp hm with ht|ht
  · rcases hthree.dvd_mul.mp ht with ht|ht
    · rcases hthree.dvd_mul.mp ht with ht|ht
      · have := hthree.dvd_of_dvd_pow ht; omega
      · omega
    · have := hthree.dvd_of_dvd_pow ht; omega
  · obtain ⟨t,ht,hd⟩ := (Prime.dvd_finsetProd_iff hthree.prime _).mp ht
    exact hnone t ht hd

private theorem alternate_large {z : ℕ} (hz : z.Prime) (hz3 : z%3=2)
    (hb : z%4194304=1) : 16777217≤z := by
  have h := Nat.mod_add_div z 4194304
  rw [hb] at h
  generalize z/4194304=k at h
  clear hb
  by_cases hk : 4≤k
  · calc 16777217 = 1+4194304*4 := by decide
         _ ≤ 1+4194304*k := Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) 1
         _ = z := h
  · have hks : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by clear h hz hz3; omega
    rcases hks with rfl|rfl|rfl|rfl <;> norm_num at h <;> subst z
    · exact ((by decide : ¬ Nat.Prime 1) hz).elim
    · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 4194305) (by decide) (by decide) hz).elim
    · exact (by decide : ¬ 8388609%3=2) hz3 |>.elim
    · exact (by decide : ¬ 12582913%3=2) hz3 |>.elim

private theorem big_chain {z p q:ℕ} (hz : 16777217≤z) (hp : 4*z≤p+1) (hq : 2*p≤q+1) :
    262147≤p ∧ 116917561≤q := by omega

/-- In either singleton alternative, two distinct additional simple primes are
large. The larger one is at least 116917561. -/
theorem large_chain {a e z : ℕ} {P : Finset ℕ}
    (hE : (2^a+1)*4194304*(z^e+1)*(∏ t ∈ P, (t+1)) = 2^a*4196191*z^e*∏ t ∈ P, t)
    (ha : a%2=0) (ha0 : 0<a) (he : e%2=0) (he0 : 0<e)
    (hz : z.Prime) (hz2 : z≠2) (hz3 : z%3=2)
    (hbranch : z=65537 ∨ z%4194304=1)
    (hprimeP : ∀ t ∈ P, t.Prime) :
    ∃ p∈P, ∃ q∈P, p%4=3 ∧ (p+1).factorization z%2=1 ∧ 4*z≤p+1 ∧
      p∣q+1 ∧ 2*p≤q+1 ∧ 262147≤p ∧ 116917561≤q := by
  have hlargeP (t) (ht:t∈P) : t.Prime ∧ 894≤t :=
    ⟨hprimeP t ht,(by decide : 894≤2223).trans (extra_minimum hE hz hprimeP ht)⟩
  have hP (t) (ht:t∈P) : t.Prime ∧ t%3=1 ∧ 894≤t :=
    ⟨(hlargeP t ht).1,residual_class hE hz3 hlargeP t ht,(hlargeP t ht).2⟩
  obtain ⟨p,hp,q,hq,hp4,hv,hl,hd,hlq⟩ := chain hE ha ha0 he he0 hz hz2 hz3
    (fun t ht=> ⟨(hP t ht).1,(hP t ht).2.1⟩)
  refine ⟨p,hp,q,hq,hp4,hv,hl,hd,hlq,?_⟩
  rcases hbranch with rfl|hb
  · refine ⟨by omega,?_⟩
    have dz : 65537∣p+1 := Nat.dvd_of_factorization_pos (by omega)
    obtain ⟨h,hhe⟩ := dz
    obtain ⟨k,hke⟩ := hd
    have hden (t) (ht:t∈P) : t+1∣2^a*4196191*65537^e*∏ j∈P,j := by
      rw [←hE]; exact (Finset.dvd_prod_of_mem (fun j=>j+1) ht).trans (dvd_mul_left _ _)
    have hD : h∣p+1 := hhe ▸ dvd_mul_left _ _
    have kD : k∣q+1 := hke ▸ dvd_mul_left _ _
    have posh : 0<h := by omega
    have posk : 0<k := by
      by_contra! hn
      have hkz : k=0 := by omega
      simp [hkz] at hke
    apply sieve (hP p hp).1 (hP q hq).1 hp4 (hP p hp).2.1 (hP q hq).2.1
      (hhe.trans (Nat.mul_comm _ _)) (hke.trans (Nat.mul_comm _ _))
    · intro hshort
      exact smooth_of_dvd (fun t ht=> ⟨(hP t ht).1,(hP t ht).2.2⟩) hz (by decide) hshort
        posh (hD.trans (hden p hp))
    · intro kshort
      exact smooth_of_dvd (fun t ht=> ⟨(hP t ht).1,(hP t ht).2.2⟩) hz (by decide)
        (by omega) posk (kD.trans (hden q hq))
  · exact big_chain (alternate_large hz hz3 hb) hl hlq
end SingletonChain

#print axioms SingletonChain.chain
#print axioms SingletonChain.large_chain
