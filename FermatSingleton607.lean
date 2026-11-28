import Mathlib.NumberTheory.LucasPrimality
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

namespace FermatSingleton

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos two_src le_fact_of_sq
  dvd_of_dvd_two_mul dvd_two_mul_of_src cop2)

theorem negative_primes {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (h5 : n.factorization 5=1)
    (hs : ∀ r∈n.primeFactors, r≠2 → 2≤n.factorization r → r=z)
    {r : ℕ} (hr : r.Prime) (hr2 : r≠2) (hres : r%3=2) (hd : r∣n) : r=5 ∨ r=z := by
  classical
  have rmem := Nat.mem_primeFactors.mpr ⟨hr,hd,hu.2.ne'⟩
  by_cases er : 2≤n.factorization r
  · exact Or.inr (hs r rmem hr2 er)
  left
  by_contra ne
  have hr1 : n.factorization r=1 := by have := fact_pos rmem; omega
  have m5 : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,Nat.dvd_of_factorization_pos (by omega),hu.2.ne'⟩
  have two := two_src hu m5 rmem (Ne.symm ne) (c:=3)
    (by rw [h5]; decide) (by rw [hr1,pow_one]; omega)
  have := le_fact_of_sq hu.2.ne' (by decide : Nat.Prime 3) (by decide) two
  omega

/-- A divisor, not necessarily prime, with residue two modulo three and
coprime to the exceptional bases already contradicts a singleton kernel. -/
theorem excluded_layer {n z d c : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (h5 : n.factorization 5=1)
    (hs : ∀ r∈n.primeFactors, r≠2 → 2≤n.factorization r → r=z) (hz : z∈n.primeFactors)
    (hc3 : c%3=2) (hc2 : ¬2∣c) (hc5 : ¬5∣c) (hcz : ¬z∣c)
    (hc : c∣z^d+1) : n.factorization z%(2*d)≠d := by
  intro he
  obtain ⟨r,hr,hrc,hr3⟩ := exists_prime_mod3 c hc3
  have pot := one_add_pow_dvd_of_odd_mul (z:=z) he
  have cdiv : c∣1+z^n.factorization z := (show c∣1+z^d by simpa only [Nat.add_comm 1] using hc).trans pot
  have hnr : r≠2 := fun e => hc2 (e ▸ hrc)
  have hd := dvd_of_dvd_two_mul (cop2 hr hnr) (dvd_two_mul_of_src hu hz (hrc.trans cdiv))
  rcases negative_primes hu h3 h5 hs hr hnr hr3 hd with h|h
  · exact hc5 (h ▸ hrc)
  · exact hcz (h ▸ hrc)

theorem power_128 {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (h5 : n.factorization 5=1)
    (hs : ∀ r∈n.primeFactors, r≠2 → 2≤n.factorization r → r=65537)
    (hz : 65537∈n.primeFactors) (he : Even (n.factorization 65537)) :
    128∣n.factorization 65537 := by
  have H (d c : ℕ) (c3 : c%3=2) (c2 : ¬2∣c) (c5 : ¬5∣c) (cz : ¬65537∣c)
      (cd : c∣65537^d+1) := excluded_layer hu h3 h5 hs hz c3 c2 c5 cz cd
  have h1 := H 2 8681 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := H 4 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3' := H 8 257 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := H 16 4365089 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5' := H 32 1409 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 := H 64 641 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0 := Nat.even_iff.mp he
  omega

end FermatSingleton

namespace UnitarySeedLTE

/-- The contribution to a prime dividing a fixed dyadic source at its odd multiples. -/
theorem odd_multiplier {p b k u : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hd : p ∣ b^k + 1) (hu : Odd u) :
    (b^(k*u)+1).factorization p = (b^k+1).factorization p + u.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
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


end UnitarySeedLTE

namespace FermatSingleton

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq dvd_of_dvd_two_mul dvd_two_mul_of_src cop2)

private theorem lift_odd {x b d k a : ℕ} (ha : a=b*(d*k)) (ho : Odd k) :
    (x^b)^d+1 ∣ x^a+1 := by
  rw [ha,pow_mul,pow_mul]
  simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow ((x^b)^d) 1

/-- The dyadic source supplies the unique repeated prime exactly once. -/
theorem exact_dyadic {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (h5 : n.factorization 5=1)
    (hs : ∀ p∈n.primeFactors, p≠2 → 2≤n.factorization p → p=65537)
    (ha : padicValNat 2 n%32=16) :
    ¬65537∣padicValNat 2 n ∧ (2^padicValNat 2 n+1).factorization 65537=1 := by
  let a := padicValNat 2 n
  let u := a/16
  have hm : a=16*u := by dsimp [u,a]; omega
  have ho : Odd u := Nat.odd_iff.mpr (by dsimp [u,a]; omega)
  have hprime : Nat.Prime 65537 := by norm_num
  have no5 : ¬5∣2^a+1 := by
    rw [hm,pow_mul]
    have hpow : ((2^16)^u)%5=1 := by rw [Nat.pow_mod,show (2^16)%5=1 by decide,one_pow]; decide
    omega
  have no : ¬65537∣u := by
    rintro ⟨k,hk⟩
    have hko : Odd k := (Nat.odd_mul.mp (hk ▸ ho)).2
    obtain ⟨s,hsp,hs3,hin,hnew⟩ := UnitarySeedLTE.fresh_prime_of_base (x:=2^16) (r:=65537)
      (by decide) (by decide) hprime (by decide) (by decide)
    have base : (2^16)^65537+1∣2^a+1 := lift_odd (hm.trans (congrArg (16*·) hk)) hko
    have hd := hin.trans base
    have s2 : s≠2 := by
      rintro rfl
      have d : 2∣2^a := dvd_pow_self 2 (by dsimp [a]; omega)
      omega
    have hp2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
    have dsrc : s∣1+2^n.factorization 2 := by rw [fact2_eq,add_comm]; exact hd
    have sn := dvd_of_dvd_two_mul (cop2 hsp s2) (dvd_two_mul_of_src hn hp2 dsrc)
    rcases negative_primes hn h3 h5 hs hsp s2 hs3 sn with eq|eq
    · exact no5 (eq ▸ hd)
    · exact hnew (eq.symm ▸ (by decide : 65537∣2^16+1))
  have noA : ¬65537∣a := by
    rw [hm]
    intro hd
    rcases hprime.dvd_mul.mp hd with bad|bad
    · exact (by decide : ¬65537∣16) bad
    · exact no bad
  have v := UnitarySeedLTE.odd_multiplier (b:=2) (k:=16) hprime (by decide) (by decide) ho
  have v0 : (2^16+1).factorization 65537=1 := hprime.factorization_self
  rw [v0,Nat.factorization_eq_zero_of_not_dvd no,add_zero] at v
  exact ⟨noA,(congrArg (fun k : ℕ => (2^k+1).factorization 65537) hm).trans v⟩

end FermatSingleton

namespace FermatSingleton
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos le_fact_of_sq dvd_two_mul_of_src)

theorem squarefree_local {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r∈n.primeFactors, r≠2 → 2≤n.factorization r → r=z)
    (hz : z∈n.primeFactors) (h4 : z%4=1) :
    Squarefree (z^n.factorization z+1) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hsq
  have hm : z^n.factorization z %4=1 := by rw [Nat.pow_mod,h4,one_pow]; decide
  by_cases h2 : p=2
  · subst p; omega
  have hd : p*p∣2*n := dvd_two_mul_of_src hu hz (by simpa only [Nat.add_comm 1] using hsq)
  have hv := le_fact_of_sq hu.2.ne' hp h2 hd
  have pf : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_of_factorization_pos (by omega),hu.2.ne'⟩
  have eq := hs p pf h2 hv
  subst p
  have hd1 : z∣z^n.factorization z := dvd_pow_self z (by have := fact_pos hz; omega)
  have hd2 : z∣z^n.factorization z+1 := (dvd_mul_right z z).trans hsq
  exact hp.not_dvd_one ((Nat.dvd_add_right hd1).mp hd2)

theorem square_divides_source_of_overlap {b e p : ℕ} (hp : p.Prime) (h2 : p≠2)
    (hpe : p∣e) (hsrc : p∣b^e+1) : p*p∣b^e+1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hm⟩ := hpe
  have mul : e=m*p := by rw [hm,Nat.mul_comm]
  have hroot : p∣b^m+1 := by
    have h := (ZMod.natCast_eq_zero_iff (b^e+1) p).mpr hsrc
    push_cast at h
    rw [mul,pow_mul,ZMod.pow_card] at h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact h
  have nc : ¬p∣b^m := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hroot)
  have lte := padicValNat.pow_add_pow (hp.odd_of_ne_two h2) hroot nc (hp.odd_of_ne_two h2)
  have val : (b^e+1).factorization p=(b^m+1).factorization p + 1 := by
    rw [mul,pow_mul]
    simpa only [Nat.factorization_def _ hp,one_pow,padicValNat.self hp.one_lt] using lte
  have pos : 0 < (b^m+1).factorization p := hp.factorization_pos_of_dvd (Nat.succ_ne_zero _) hroot
  rw [←pow_two]
  exact (hp.pow_dvd_iff_le_factorization (show b^e+1 ≠ 0 by omega)).mpr (by rw [val]; omega)

theorem exponent_coprime {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r∈n.primeFactors, r≠2 → 2≤n.factorization r → r=z)
    (hz : z∈n.primeFactors) (h4 : z%4=1) :
    (n.factorization z).Coprime ((z^n.factorization z+1)/2) := by
  by_contra nogcd
  obtain ⟨p,hp,he,hsr⟩ := Nat.Prime.not_coprime_iff_dvd.mp nogcd
  have hm : z^n.factorization z %4=1 := by rw [Nat.pow_mod,h4,one_pow]; decide
  have h2 : p≠2 := by rintro rfl; omega
  have hmul : z^n.factorization z+1=2*((z^n.factorization z+1)/2) := by omega
  have hroot : p∣z^n.factorization z+1 := hmul ▸ hsr.mul_left 2
  exact (Nat.squarefree_iff_prime_squarefree.mp (squarefree_local hu hs hz h4) p hp)
    (square_divides_source_of_overlap hp h2 he hroot)

theorem coprime_rows {n z : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r∈n.primeFactors, r≠2 → 2≤n.factorization r → r=z)
    (h2 : 2∈n.primeFactors) (hz : z∈n.primeFactors) (hz2 : z≠2) :
    (2^n.factorization 2+1).Coprime (z^n.factorization z+1) := by
  by_contra neg
  obtain ⟨p,hp,hp2,hpz⟩ := Nat.Prime.not_coprime_iff_dvd.mp neg
  have pn2 : p≠2 := by
    rintro rfl
    have dv : 2∣2^n.factorization 2 := dvd_pow_self 2 (by have := fact_pos h2; omega)
    omega
  have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.two_src hu h2 hz (Ne.symm hz2)
    (by simpa only [Nat.add_comm 1] using hp2) (by simpa only [Nat.add_comm 1] using hpz)
  have hv := le_fact_of_sq hu.2.ne' hp pn2 hd
  have pf : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_of_factorization_pos (by omega),hu.2.ne'⟩
  have pp := hs p pf pn2 hv
  subst p
  have pd : z∣z^n.factorization z := dvd_pow_self z (by have := fact_pos hz; omega)
  exact hp.not_dvd_one ((Nat.dvd_add_right pd).mp hpz)

end FermatSingleton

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


end UnitaryExceptionalSource

namespace FermatSingleton

theorem odd_supply {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (h5 : n.factorization 5=1)
    (hs : ∀ p∈n.primeFactors, p≠2 → 2≤n.factorization p → p=65537)
    (ha : padicValNat 2 n%32=16) (hz : 65537∈n.primeFactors)
    (he : Even (n.factorization 65537)) :
    127 ≤ (∏ p∈n.primeFactors.erase 2, (1+p^n.factorization p)).factorization 65537 := by
  have v := (exact_dyadic hu h3 h5 hs ha).2
  have b := UnitaryExceptionalSource.odd_source_budget hu (by decide : 65537≠2)
  rw [v] at b
  have m := power_128 hu h3 h5 hs hz he
  have hp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hz
  omega

end FermatSingleton

#print axioms FermatSingleton.power_128
#print axioms FermatSingleton.exact_dyadic
#print axioms FermatSingleton.exponent_coprime
#print axioms FermatSingleton.coprime_rows
#print axioms FermatSingleton.odd_supply

namespace FermatSingleton

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos two_src le_fact_of_sq
  dvd_of_dvd_two_mul dvd_two_mul_of_src cop2)

/-- A simple forced factor would provide a second source of five, beside nineteen. -/
theorem fifth_collision {n z r d : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (h5 : n.factorization 5=1) (h19 : n.factorization 19=1)
    (hs : ∀ p∈n.primeFactors, p≠2 → 2≤n.factorization p → p=z)
    (hz : z∈n.primeFactors) (hr : r.Prime) (hr2 : r≠2) (hr19 : r≠19) (hrz : r≠z)
    (hsource : r∣z^d+1) (hfive : 5∣r+1) : n.factorization z%(2*d)≠d := by
  intro he
  have pot := one_add_pow_dvd_of_odd_mul (z:=z) he
  have rdiv : r∣1+z^n.factorization z := (show r∣1+z^d by simpa only [Nat.add_comm 1] using hsource).trans pot
  have hnr := dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src hu hz rdiv)
  have rp := Nat.mem_primeFactors.mpr ⟨hr,hnr,hu.2.ne'⟩
  have h1 : n.factorization r=1 := by
    have := fact_pos rp
    by_contra ng
    exact hrz (hs r rp hr2 (by omega))
  have m19 : 19∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,Nat.dvd_of_factorization_pos (by omega),hu.2.ne'⟩
  have two := two_src hu rp m19 hr19 (c:=5) (by rw [h1,pow_one,add_comm]; exact hfive) (by rw [h19]; decide)
  have := le_fact_of_sq hu.2.ne' (by decide : Nat.Prime 5) (by decide) two
  omega


private theorem even_bit {p n j : ℕ} {a u v : ZMod p} (hj : j=n*2) (h : a^n=u) (hv : u*u=v) :
    a^j=v := by rw [hj,pow_mul,h,pow_two,hv]
private theorem odd_bit {p n j : ℕ} {a u v : ZMod p} (hj : j=n*2+1) (h : a^n=u) (hv : u*u*a=v) :
    a^j=v := by rw [hj,pow_succ,pow_mul,h,pow_two,hv]

set_option maxRecDepth 8192 in
private theorem seventh_prime : Nat.Prime 14379237889 := by
  have v1 : (29 : ZMod 14379237889)^1=29 := by simp
  have v2 : (29 : ZMod 14379237889)^2=841 := @even_bit 14379237889 1 2 29 29 841 (by decide) v1 (by decide)
  have v3 : (29 : ZMod 14379237889)^3=24389 := @odd_bit 14379237889 1 3 29 29 24389 (by decide) v1 (by decide)
  have v4 : (29 : ZMod 14379237889)^4=707281 := @even_bit 14379237889 2 4 29 841 707281 (by decide) v2 (by decide)
  have v6 : (29 : ZMod 14379237889)^6=594823321 := @even_bit 14379237889 3 6 29 24389 594823321 (by decide) v3 (by decide)
  have v8 : (29 : ZMod 14379237889)^8=11352324735 := @even_bit 14379237889 4 8 29 707281 11352324735 (by decide) v4 (by decide)
  have v9 : (29 : ZMod 14379237889)^9=12874183757 := @odd_bit 14379237889 4 9 29 707281 12874183757 (by decide) v4 (by decide)
  have v12 : (29 : ZMod 14379237889)^12=3429105269 := @even_bit 14379237889 6 12 29 594823321 3429105269 (by decide) v6 (by decide)
  have v13 : (29 : ZMod 14379237889)^13=13168625467 := @odd_bit 14379237889 6 13 29 594823321 13168625467 (by decide) v6 (by decide)
  have v17 : (29 : ZMod 14379237889)^17=11693369590 := @odd_bit 14379237889 8 17 29 11352324735 11693369590 (by decide) v8 (by decide)
  have v18 : (29 : ZMod 14379237889)^18=8385246663 := @even_bit 14379237889 9 18 29 12874183757 8385246663 (by decide) v9 (by decide)
  have v25 : (29 : ZMod 14379237889)^25=5329749614 := @odd_bit 14379237889 12 25 29 3429105269 5329749614 (by decide) v12 (by decide)
  have v26 : (29 : ZMod 14379237889)^26=10770359916 := @even_bit 14379237889 13 26 29 13168625467 10770359916 (by decide) v13 (by decide)
  have v35 : (29 : ZMod 14379237889)^35=10395381318 := @odd_bit 14379237889 17 35 29 11693369590 10395381318 (by decide) v17 (by decide)
  have v37 : (29 : ZMod 14379237889)^37=14318289815 := @odd_bit 14379237889 18 37 29 8385246663 14318289815 (by decide) v18 (by decide)
  have v51 : (29 : ZMod 14379237889)^51=6404304131 := @odd_bit 14379237889 25 51 29 5329749614 6404304131 (by decide) v25 (by decide)
  have v53 : (29 : ZMod 14379237889)^53=8184803685 := @odd_bit 14379237889 26 53 29 10770359916 8184803685 (by decide) v26 (by decide)
  have v71 : (29 : ZMod 14379237889)^71=10871543388 := @odd_bit 14379237889 35 71 29 10395381318 10871543388 (by decide) v35 (by decide)
  have v74 : (29 : ZMod 14379237889)^74=7304254661 := @even_bit 14379237889 37 74 29 14318289815 7304254661 (by decide) v37 (by decide)
  have v102 : (29 : ZMod 14379237889)^102=8341574691 := @even_bit 14379237889 51 102 29 6404304131 8341574691 (by decide) v51 (by decide)
  have v107 : (29 : ZMod 14379237889)^107=8206757651 := @odd_bit 14379237889 53 107 29 8184803685 8206757651 (by decide) v53 (by decide)
  have v142 : (29 : ZMod 14379237889)^142=7850700039 := @even_bit 14379237889 71 142 29 10871543388 7850700039 (by decide) v71 (by decide)
  have v143 : (29 : ZMod 14379237889)^143=11981732796 := @odd_bit 14379237889 71 143 29 10871543388 11981732796 (by decide) v71 (by decide)
  have v149 : (29 : ZMod 14379237889)^149=6504265609 := @odd_bit 14379237889 74 149 29 7304254661 6504265609 (by decide) v74 (by decide)
  have v205 : (29 : ZMod 14379237889)^205=10807635535 := @odd_bit 14379237889 102 205 29 8341574691 10807635535 (by decide) v102 (by decide)
  have v214 : (29 : ZMod 14379237889)^214=4855727675 := @even_bit 14379237889 107 214 29 8206757651 4855727675 (by decide) v107 (by decide)
  have v285 : (29 : ZMod 14379237889)^285=724111608 := @odd_bit 14379237889 142 285 29 7850700039 724111608 (by decide) v142 (by decide)
  have v287 : (29 : ZMod 14379237889)^287=5049870990 := @odd_bit 14379237889 143 287 29 11981732796 5049870990 (by decide) v143 (by decide)
  have v298 : (29 : ZMod 14379237889)^298=11264810889 := @even_bit 14379237889 149 298 29 6504265609 11264810889 (by decide) v149 (by decide)
  have v411 : (29 : ZMod 14379237889)^411=1217782870 := @odd_bit 14379237889 205 411 29 10807635535 1217782870 (by decide) v205 (by decide)
  have v428 : (29 : ZMod 14379237889)^428=14356224999 := @even_bit 14379237889 214 428 29 4855727675 14356224999 (by decide) v214 (by decide)
  have v571 : (29 : ZMod 14379237889)^571=11339370656 := @odd_bit 14379237889 285 571 29 724111608 11339370656 (by decide) v285 (by decide)
  have v574 : (29 : ZMod 14379237889)^574=28610047 := @even_bit 14379237889 287 574 29 5049870990 28610047 (by decide) v287 (by decide)
  have v596 : (29 : ZMod 14379237889)^596=5736733469 := @even_bit 14379237889 298 596 29 11264810889 5736733469 (by decide) v298 (by decide)
  have v823 : (29 : ZMod 14379237889)^823=3266557910 := @odd_bit 14379237889 411 823 29 1217782870 3266557910 (by decide) v411 (by decide)
  have v857 : (29 : ZMod 14379237889)^857=9294689891 := @odd_bit 14379237889 428 857 29 14356224999 9294689891 (by decide) v428 (by decide)
  have v1142 : (29 : ZMod 14379237889)^1142=9605637589 := @even_bit 14379237889 571 1142 29 11339370656 9605637589 (by decide) v571 (by decide)
  have v1148 : (29 : ZMod 14379237889)^1148=11051748773 := @even_bit 14379237889 574 1148 29 28610047 11051748773 (by decide) v574 (by decide)
  have v1192 : (29 : ZMod 14379237889)^1192=9894529041 := @even_bit 14379237889 596 1192 29 5736733469 9894529041 (by decide) v596 (by decide)
  have v1647 : (29 : ZMod 14379237889)^1647=1567557230 := @odd_bit 14379237889 823 1647 29 3266557910 1567557230 (by decide) v823 (by decide)
  have v1714 : (29 : ZMod 14379237889)^1714=7909241152 := @even_bit 14379237889 857 1714 29 9294689891 7909241152 (by decide) v857 (by decide)
  have v2285 : (29 : ZMod 14379237889)^2285=3552011981 := @odd_bit 14379237889 1142 2285 29 9605637589 3552011981 (by decide) v1142 (by decide)
  have v2297 : (29 : ZMod 14379237889)^2297=5386644985 := @odd_bit 14379237889 1148 2297 29 11051748773 5386644985 (by decide) v1148 (by decide)
  have v2384 : (29 : ZMod 14379237889)^2384=1556447663 := @even_bit 14379237889 1192 2384 29 9894529041 1556447663 (by decide) v1192 (by decide)
  have v3294 : (29 : ZMod 14379237889)^3294=2242361594 := @even_bit 14379237889 1647 3294 29 1567557230 2242361594 (by decide) v1647 (by decide)
  have v3428 : (29 : ZMod 14379237889)^3428=1436806900 := @even_bit 14379237889 1714 3428 29 7909241152 1436806900 (by decide) v1714 (by decide)
  have v4571 : (29 : ZMod 14379237889)^4571=7517474795 := @odd_bit 14379237889 2285 4571 29 3552011981 7517474795 (by decide) v2285 (by decide)
  have v4594 : (29 : ZMod 14379237889)^4594=8995222162 := @even_bit 14379237889 2297 4594 29 5386644985 8995222162 (by decide) v2297 (by decide)
  have v4769 : (29 : ZMod 14379237889)^4769=401158475 := @odd_bit 14379237889 2384 4769 29 1556447663 401158475 (by decide) v2384 (by decide)
  have v6589 : (29 : ZMod 14379237889)^6589=13924338230 := @odd_bit 14379237889 3294 6589 29 2242361594 13924338230 (by decide) v3294 (by decide)
  have v6856 : (29 : ZMod 14379237889)^6856=12408072657 := @even_bit 14379237889 3428 6856 29 1436806900 12408072657 (by decide) v3428 (by decide)
  have v9142 : (29 : ZMod 14379237889)^9142=7398155731 := @even_bit 14379237889 4571 9142 29 7517474795 7398155731 (by decide) v4571 (by decide)
  have v9189 : (29 : ZMod 14379237889)^9189=5171266996 := @odd_bit 14379237889 4594 9189 29 8995222162 5171266996 (by decide) v4594 (by decide)
  have v9539 : (29 : ZMod 14379237889)^9539=12285746535 := @odd_bit 14379237889 4769 9539 29 401158475 12285746535 (by decide) v4769 (by decide)
  have v13179 : (29 : ZMod 14379237889)^13179=9421526348 := @odd_bit 14379237889 6589 13179 29 13924338230 9421526348 (by decide) v6589 (by decide)
  have v13713 : (29 : ZMod 14379237889)^13713=4207728638 := @odd_bit 14379237889 6856 13713 29 12408072657 4207728638 (by decide) v6856 (by decide)
  have v18284 : (29 : ZMod 14379237889)^18284=12824859851 := @even_bit 14379237889 9142 18284 29 7398155731 12824859851 (by decide) v9142 (by decide)
  have v18379 : (29 : ZMod 14379237889)^18379=8949695579 := @odd_bit 14379237889 9189 18379 29 5171266996 8949695579 (by decide) v9189 (by decide)
  have v19079 : (29 : ZMod 14379237889)^19079=8840274026 := @odd_bit 14379237889 9539 19079 29 12285746535 8840274026 (by decide) v9539 (by decide)
  have v26358 : (29 : ZMod 14379237889)^26358=13373765253 := @even_bit 14379237889 13179 26358 29 9421526348 13373765253 (by decide) v13179 (by decide)
  have v27426 : (29 : ZMod 14379237889)^27426=4367215621 := @even_bit 14379237889 13713 27426 29 4207728638 4367215621 (by decide) v13713 (by decide)
  have v36568 : (29 : ZMod 14379237889)^36568=11057785959 := @even_bit 14379237889 18284 36568 29 12824859851 11057785959 (by decide) v18284 (by decide)
  have v36759 : (29 : ZMod 14379237889)^36759=1671432355 := @odd_bit 14379237889 18379 36759 29 8949695579 1671432355 (by decide) v18379 (by decide)
  have v38158 : (29 : ZMod 14379237889)^38158=8841402075 := @even_bit 14379237889 19079 38158 29 8840274026 8841402075 (by decide) v19079 (by decide)
  have v52716 : (29 : ZMod 14379237889)^52716=8692020609 := @even_bit 14379237889 26358 52716 29 13373765253 8692020609 (by decide) v26358 (by decide)
  have v54852 : (29 : ZMod 14379237889)^54852=4987162463 := @even_bit 14379237889 27426 54852 29 4367215621 4987162463 (by decide) v27426 (by decide)
  have v73136 : (29 : ZMod 14379237889)^73136=3915535980 := @even_bit 14379237889 36568 73136 29 11057785959 3915535980 (by decide) v36568 (by decide)
  have v73519 : (29 : ZMod 14379237889)^73519=13711413499 := @odd_bit 14379237889 36759 73519 29 1671432355 13711413499 (by decide) v36759 (by decide)
  have v76316 : (29 : ZMod 14379237889)^76316=5528679899 := @even_bit 14379237889 38158 76316 29 8841402075 5528679899 (by decide) v38158 (by decide)
  have v105432 : (29 : ZMod 14379237889)^105432=10215452746 := @even_bit 14379237889 52716 105432 29 8692020609 10215452746 (by decide) v52716 (by decide)
  have v109704 : (29 : ZMod 14379237889)^109704=620665535 := @even_bit 14379237889 54852 109704 29 4987162463 620665535 (by decide) v54852 (by decide)
  have v146273 : (29 : ZMod 14379237889)^146273=13933064175 := @odd_bit 14379237889 73136 146273 29 3915535980 13933064175 (by decide) v73136 (by decide)
  have v147039 : (29 : ZMod 14379237889)^147039=13985412456 := @odd_bit 14379237889 73519 147039 29 13711413499 13985412456 (by decide) v73519 (by decide)
  have v152632 : (29 : ZMod 14379237889)^152632=4577972010 := @even_bit 14379237889 76316 152632 29 5528679899 4577972010 (by decide) v76316 (by decide)
  have v210864 : (29 : ZMod 14379237889)^210864=6738418433 := @even_bit 14379237889 105432 210864 29 10215452746 6738418433 (by decide) v105432 (by decide)
  have v219409 : (29 : ZMod 14379237889)^219409=1049438531 := @odd_bit 14379237889 109704 219409 29 620665535 1049438531 (by decide) v109704 (by decide)
  have v292546 : (29 : ZMod 14379237889)^292546=11063782870 := @even_bit 14379237889 146273 292546 29 13933064175 11063782870 (by decide) v146273 (by decide)
  have v294078 : (29 : ZMod 14379237889)^294078=14378750347 := @even_bit 14379237889 147039 294078 29 13985412456 14378750347 (by decide) v147039 (by decide)
  have v305265 : (29 : ZMod 14379237889)^305265=11239931068 := @odd_bit 14379237889 152632 305265 29 4577972010 11239931068 (by decide) v152632 (by decide)
  have v421728 : (29 : ZMod 14379237889)^421728=884885155 := @even_bit 14379237889 210864 421728 29 6738418433 884885155 (by decide) v210864 (by decide)
  have v438819 : (29 : ZMod 14379237889)^438819=7689316418 := @odd_bit 14379237889 219409 438819 29 1049438531 7689316418 (by decide) v219409 (by decide)
  have v585092 : (29 : ZMod 14379237889)^585092=3245769546 := @even_bit 14379237889 292546 585092 29 11063782870 3245769546 (by decide) v292546 (by decide)
  have v588156 : (29 : ZMod 14379237889)^588156=7629395540 := @even_bit 14379237889 294078 588156 29 14378750347 7629395540 (by decide) v294078 (by decide)
  have v610531 : (29 : ZMod 14379237889)^610531=3527154901 := @odd_bit 14379237889 305265 610531 29 11239931068 3527154901 (by decide) v305265 (by decide)
  have v843456 : (29 : ZMod 14379237889)^843456=7571407578 := @even_bit 14379237889 421728 843456 29 884885155 7571407578 (by decide) v421728 (by decide)
  have v877639 : (29 : ZMod 14379237889)^877639=2405354256 := @odd_bit 14379237889 438819 877639 29 7689316418 2405354256 (by decide) v438819 (by decide)
  have v1170185 : (29 : ZMod 14379237889)^1170185=6389870274 := @odd_bit 14379237889 585092 1170185 29 3245769546 6389870274 (by decide) v585092 (by decide)
  have v1176312 : (29 : ZMod 14379237889)^1176312=11830225905 := @even_bit 14379237889 588156 1176312 29 7629395540 11830225905 (by decide) v588156 (by decide)
  have v1221063 : (29 : ZMod 14379237889)^1221063=10436209612 := @odd_bit 14379237889 610531 1221063 29 3527154901 10436209612 (by decide) v610531 (by decide)
  have v1686912 : (29 : ZMod 14379237889)^1686912=6905626515 := @even_bit 14379237889 843456 1686912 29 7571407578 6905626515 (by decide) v843456 (by decide)
  have v1755278 : (29 : ZMod 14379237889)^1755278=10682597216 := @even_bit 14379237889 877639 1755278 29 2405354256 10682597216 (by decide) v877639 (by decide)
  have v2340370 : (29 : ZMod 14379237889)^2340370=12668170803 := @even_bit 14379237889 1170185 2340370 29 6389870274 12668170803 (by decide) v1170185 (by decide)
  have v2352624 : (29 : ZMod 14379237889)^2352624=2594074795 := @even_bit 14379237889 1176312 2352624 29 11830225905 2594074795 (by decide) v1176312 (by decide)
  have v2442126 : (29 : ZMod 14379237889)^2442126=10894063006 := @even_bit 14379237889 1221063 2442126 29 10436209612 10894063006 (by decide) v1221063 (by decide)
  have v3373824 : (29 : ZMod 14379237889)^3373824=3402128787 := @even_bit 14379237889 1686912 3373824 29 6905626515 3402128787 (by decide) v1686912 (by decide)
  have v3510556 : (29 : ZMod 14379237889)^3510556=12333451027 := @even_bit 14379237889 1755278 3510556 29 10682597216 12333451027 (by decide) v1755278 (by decide)
  have v4680741 : (29 : ZMod 14379237889)^4680741=10678625174 := @odd_bit 14379237889 2340370 4680741 29 12668170803 10678625174 (by decide) v2340370 (by decide)
  have v4705248 : (29 : ZMod 14379237889)^4705248=10799144362 := @even_bit 14379237889 2352624 4705248 29 2594074795 10799144362 (by decide) v2352624 (by decide)
  have v4884252 : (29 : ZMod 14379237889)^4884252=707138802 := @even_bit 14379237889 2442126 4884252 29 10894063006 707138802 (by decide) v2442126 (by decide)
  have v6747648 : (29 : ZMod 14379237889)^6747648=12178289710 := @even_bit 14379237889 3373824 6747648 29 3402128787 12178289710 (by decide) v3373824 (by decide)
  have v7021112 : (29 : ZMod 14379237889)^7021112=13012747756 := @even_bit 14379237889 3510556 7021112 29 12333451027 13012747756 (by decide) v3510556 (by decide)
  have v9361483 : (29 : ZMod 14379237889)^9361483=2158707039 := @odd_bit 14379237889 4680741 9361483 29 10678625174 2158707039 (by decide) v4680741 (by decide)
  have v9410496 : (29 : ZMod 14379237889)^9410496=14012909234 := @even_bit 14379237889 4705248 9410496 29 10799144362 14012909234 (by decide) v4705248 (by decide)
  have v9768504 : (29 : ZMod 14379237889)^9768504=11809648370 := @even_bit 14379237889 4884252 9768504 29 707138802 11809648370 (by decide) v4884252 (by decide)
  have v14042224 : (29 : ZMod 14379237889)^14042224=2875591187 := @even_bit 14379237889 7021112 14042224 29 13012747756 2875591187 (by decide) v7021112 (by decide)
  have v18722966 : (29 : ZMod 14379237889)^18722966=12951588800 := @even_bit 14379237889 9361483 18722966 29 2158707039 12951588800 (by decide) v9361483 (by decide)
  have v18820992 : (29 : ZMod 14379237889)^18820992=1404575395 := @even_bit 14379237889 9410496 18820992 29 14012909234 1404575395 (by decide) v9410496 (by decide)
  have v19537008 : (29 : ZMod 14379237889)^19537008=13430665009 := @even_bit 14379237889 9768504 19537008 29 11809648370 13430665009 (by decide) v9768504 (by decide)
  have v28084449 : (29 : ZMod 14379237889)^28084449=7716456551 := @odd_bit 14379237889 14042224 28084449 29 2875591187 7716456551 (by decide) v14042224 (by decide)
  have v37445932 : (29 : ZMod 14379237889)^37445932=10178560501 := @even_bit 14379237889 18722966 37445932 29 12951588800 10178560501 (by decide) v18722966 (by decide)
  have v37641984 : (29 : ZMod 14379237889)^37641984=12319852576 := @even_bit 14379237889 18820992 37641984 29 1404575395 12319852576 (by decide) v18820992 (by decide)
  have v39074016 : (29 : ZMod 14379237889)^39074016=6160982214 := @even_bit 14379237889 19537008 39074016 29 13430665009 6160982214 (by decide) v19537008 (by decide)
  have v56168898 : (29 : ZMod 14379237889)^56168898=3654121072 := @even_bit 14379237889 28084449 56168898 29 7716456551 3654121072 (by decide) v28084449 (by decide)
  have v74891864 : (29 : ZMod 14379237889)^74891864=13550955820 := @even_bit 14379237889 37445932 74891864 29 10178560501 13550955820 (by decide) v37445932 (by decide)
  have v75283968 : (29 : ZMod 14379237889)^75283968=12456385874 := @even_bit 14379237889 37641984 75283968 29 12319852576 12456385874 (by decide) v37641984 (by decide)
  have v78148032 : (29 : ZMod 14379237889)^78148032=2973578290 := @even_bit 14379237889 39074016 78148032 29 6160982214 2973578290 (by decide) v39074016 (by decide)
  have v112337796 : (29 : ZMod 14379237889)^112337796=13175133760 := @even_bit 14379237889 56168898 112337796 29 3654121072 13175133760 (by decide) v56168898 (by decide)
  have v149783728 : (29 : ZMod 14379237889)^149783728=2163175735 := @even_bit 14379237889 74891864 149783728 29 13550955820 2163175735 (by decide) v74891864 (by decide)
  have v156296064 : (29 : ZMod 14379237889)^156296064=4700118762 := @even_bit 14379237889 78148032 156296064 29 2973578290 4700118762 (by decide) v78148032 (by decide)
  have v224675592 : (29 : ZMod 14379237889)^224675592=961381911 := @even_bit 14379237889 112337796 224675592 29 13175133760 961381911 (by decide) v112337796 (by decide)
  have v299567456 : (29 : ZMod 14379237889)^299567456=7430378934 := @even_bit 14379237889 149783728 299567456 29 2163175735 7430378934 (by decide) v149783728 (by decide)
  have v312592128 : (29 : ZMod 14379237889)^312592128=993918045 := @even_bit 14379237889 156296064 312592128 29 4700118762 993918045 (by decide) v156296064 (by decide)
  have v449351184 : (29 : ZMod 14379237889)^449351184=13494009803 := @even_bit 14379237889 224675592 449351184 29 961381911 13494009803 (by decide) v224675592 (by decide)
  have v599134912 : (29 : ZMod 14379237889)^599134912=859662173 := @even_bit 14379237889 299567456 599134912 29 7430378934 859662173 (by decide) v299567456 (by decide)
  have v625184256 : (29 : ZMod 14379237889)^625184256=10851933986 := @even_bit 14379237889 312592128 625184256 29 993918045 10851933986 (by decide) v312592128 (by decide)
  have v898702368 : (29 : ZMod 14379237889)^898702368=368534925 := @even_bit 14379237889 449351184 898702368 29 13494009803 368534925 (by decide) v449351184 (by decide)
  have v1198269824 : (29 : ZMod 14379237889)^1198269824=4062090388 := @even_bit 14379237889 599134912 1198269824 29 859662173 4062090388 (by decide) v599134912 (by decide)
  have v1797404736 : (29 : ZMod 14379237889)^1797404736=6665523578 := @even_bit 14379237889 898702368 1797404736 29 368534925 6665523578 (by decide) v898702368 (by decide)
  have v2396539648 : (29 : ZMod 14379237889)^2396539648=8305030209 := @even_bit 14379237889 1198269824 2396539648 29 4062090388 8305030209 (by decide) v1198269824 (by decide)
  have v3594809472 : (29 : ZMod 14379237889)^3594809472=8834430710 := @even_bit 14379237889 1797404736 3594809472 29 6665523578 8834430710 (by decide) v1797404736 (by decide)
  have v4793079296 : (29 : ZMod 14379237889)^4793079296=8305030208 := @even_bit 14379237889 2396539648 4793079296 29 8305030209 8305030208 (by decide) v2396539648 (by decide)
  have v7189618944 : (29 : ZMod 14379237889)^7189618944=14379237888 := @even_bit 14379237889 3594809472 7189618944 29 8834430710 14379237888 (by decide) v3594809472 (by decide)
  have v14379237888 : (29 : ZMod 14379237889)^14379237888=1 := @even_bit 14379237889 7189618944 14379237888 29 14379237888 1 (by decide) v7189618944 (by decide)
  apply lucas_primality 14379237889 29 v14379237888
  intro q hq hd
  rw [show 14379237889-1 = 2^9*3*23*191*2131 by decide] at hd
  simp only [hq.dvd_mul] at hd
  have eq {x : ℕ} (hx : x.Prime) (d : q∣x) : q=x := (Nat.prime_dvd_prime_iff_eq hq hx).mp d
  rcases hd with (((h|h)|h)|h)|h
  · have := eq Nat.prime_two (hq.dvd_of_dvd_pow h); subst q
    change (29 : ZMod 14379237889)^7189618944≠1
    rw [v7189618944]; decide
  · have := eq (by decide : Nat.Prime 3) h; subst q
    change (29 : ZMod 14379237889)^4793079296≠1
    rw [v4793079296]; decide
  · have := eq (by decide : Nat.Prime 23) h; subst q
    change (29 : ZMod 14379237889)^625184256≠1
    rw [v625184256]; decide
  · have := eq (by norm_num : Nat.Prime 191) h; subst q
    change (29 : ZMod 14379237889)^75283968≠1
    rw [v75283968]; decide
  · have := eq (by norm_num : Nat.Prime 2131) h; subst q
    change (29 : ZMod 14379237889)^6747648≠1
    rw [v6747648]; decide

theorem power_256 {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3=1) (h5 : n.factorization 5=1) (h19 : n.factorization 19=1)
    (hs : ∀ r∈n.primeFactors, r≠2 → 2≤n.factorization r → r=65537)
    (hz : 65537∈n.primeFactors) (he : Even (n.factorization 65537)) :
    256∣n.factorization 65537 := by
  have hlow := power_128 hu h3 h5 hs hz he
  have hex := fifth_collision (d:=128) (r:=14379237889) hu h5 h19 hs hz seventh_prime (by decide)
    (by decide) (by decide) (by decide) (by decide)
  omega

end FermatSingleton
#print axioms FermatSingleton.power_256
