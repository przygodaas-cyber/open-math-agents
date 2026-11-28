import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.NormNum.Prime
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

namespace UnitaryFive

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_none dvd_two_mul_of_src dvd_of_dvd_two_mul cop2 fact_pos fact2_eq)

/-- Primes in either specified class have 5 as a quadratic nonresidue. -/
theorem prime_hits_five {r : ℕ} (hr : r.Prime) (h : r%60=17 ∨ r%60=53) :
    r∣5^(r/2)+1 := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hqr := legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=r) (by decide) (by omega)
  have h5 : legendreSym 5 r = -1 := by
    apply (legendreSym.eq_neg_one_iff' 5).mpr
    rw [←ZMod.natCast_mod r 5]
    rcases (show r%5=2 ∨ r%5=3 by omega) with e | e <;> rw [e] <;> decide
  norm_num only [Nat.cast_ofNat] at hqr
  have hpow := legendreSym.eq_pow r 5
  rw [hqr,h5] at hpow
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast at hpow ⊢
  rw [←hpow]
  simp

theorem source_mem {n z r : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : ¬3∣n) (hz : z∈n.primeFactors)
    (hr : r.Prime) (hr2 : r≠2) (hr3 : r%3=2) (hrd : r∣1+z^n.factorization z) : r∈S := by
  have hn := hu.2.ne'
  have hrn := dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src hu hz hrd)
  have hp := Nat.mem_primeFactors.mpr ⟨hr,hrn,hn⟩
  have hev := (branch_none hu hs h3).2.2.2.1 r hp hr3
  have hpos := fact_pos hp
  exact (hs _).mpr ⟨hr,hr2,(hr.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩

theorem binary_five {n : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : ¬3∣n)
    (ha : padicValNat 2 n%20=10) : 5∈S ∧ 41∈S := by
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hu,hu.2.ne'⟩
  have D : 1+2^10 ∣ 1+2^n.factorization 2 := one_add_pow_dvd_of_odd_mul (by rw [fact2_eq]; omega)
  exact ⟨source_mem hu hs h3 h2 (by decide) (by decide) (by decide) ((by decide : 5∣1+2^10).trans D),
    source_mem hu hs h3 h2 (by decide) (by decide) (by decide) ((by decide : 41∣1+2^10).trans D)⟩

/-- Dirichlet primes 17 and 53 modulo 60 give an entire family of joint
congruence exclusions in the binary and 5-adic exponents. -/
theorem joint_exclusion {n r : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : ¬3∣n)
    (ha : padicValNat 2 n%20=10) (hr : r.Prime) (h : r%60=17 ∨ r%60=53)
    (he : n.factorization 5%(r-1)=r/2) : 3≤S.card := by
  obtain ⟨h5,h41⟩ := binary_five hu hs h3 ha
  have head := (hs 5).mp h5
  have h5pf := Nat.mem_primeFactors.mpr ⟨head.1,(dvd_pow_self 5 (by decide : 2≠0)).trans head.2.2,hu.2.ne'⟩
  have d := prime_hits_five hr h
  have hodd := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hm : 2*(r/2)=r-1 := by omega
  have d' : 1+5^(r/2)∣1+5^n.factorization 5 := one_add_pow_dvd_of_odd_mul (by rw [hm]; exact he)
  have hrS := source_mem hu hs h3 h5pf hr (by omega) (by omega) ((show r∣1+5^(r/2) by simpa only [Nat.add_comm 1] using d).trans d')
  have sub : ({5,41,r} : Finset ℕ) ⊆ S := Finset.insert_subset h5 (Finset.insert_subset h41 (Finset.singleton_subset_iff.mpr hrS))
  have sz := Finset.card_le_card sub
  have h5r : 5≠r := by omega
  have h41r : 41≠r := by omega
  simpa [h5r,h41r] using sz

end UnitaryFive

namespace UnitaryFive

private theorem odd_common_multiple (T : Finset ℕ) (h : ∀ r∈T, Odd (r/4)) :
    ∃ u : ℕ, Odd u ∧ ∀ r∈T, r/4∣u := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert p T hp ih =>
    obtain ⟨u,hu,hd⟩ := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
    refine ⟨(p/4)*u,(h p (Finset.mem_insert_self ..)).mul hu,?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact dvd_mul_right _ _
    · exact (hd r hr).mul_left _

/-- At each support size there is an explicitly structured infinite progression
of 5-exponents requiring more repeated odd primes. Every constructed exponent
is 2 modulo 4. -/
theorem arbitrary_support_progressions (k : ℕ) :
    ∃ E : ℕ, E%4=2 ∧ ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → ¬3∣n → 5∈S →
      n.factorization 5%(2*E)=E → k<S.card := by
  classical
  have pinf := Nat.infinite_setOfPred_prime_and_modEq (q:=120) (a:=53) (by decide) (by decide)
  obtain ⟨T,hT,hcard⟩ := pinf.exists_subset_card_eq k
  have data (p) (hp : p∈T) : p.Prime ∧ p%120=53 := hT hp
  obtain ⟨u,hu,hm⟩ := odd_common_multiple T (fun p hp => Nat.odd_iff.mpr (by have := (data p hp).2; omega))
  refine ⟨2*u,by have := Nat.odd_iff.mp hu; omega,?_⟩
  intro n S hN hS h3 h5 he
  have h5data := (hS 5).mp h5
  have hf := Nat.mem_primeFactors.mpr ⟨h5data.1,(dvd_pow_self 5 (by decide : 2≠0)).trans h5data.2.2,hN.2.ne'⟩
  have finaldiv : 1+5^(2*u) ∣ 1+5^n.factorization 5 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul he
  have sub : T⊆S := by
    intro p hp
    obtain ⟨hprime,hres⟩ := data p hp
    obtain ⟨j,hj⟩ := hm p hp
    have hoj : Odd j := (Nat.odd_mul.mp (hj ▸ hu)).2
    have hey : 2*u = p/2*j := by rw [hj,←Nat.mul_assoc,show 2*(p/4)=p/2 by omega]
    have hy : 5^(p/2)+1 ∣ 1+5^(2*u) := by
      rw [hey,pow_mul]
      simpa only [one_pow,Nat.add_comm 1] using hoj.nat_add_dvd_pow_add_pow (5^(p/2)) 1
    exact source_mem hN hS h3 hf hprime (by omega) (by omega)
      ((prime_hits_five hprime (Or.inr (by omega))).trans (hy.trans finaldiv))
  have hne : 5∉T := by intro h; have := (data 5 h).2; omega
  have hbound := Finset.card_le_card (Finset.insert_subset h5 sub)
  rw [Finset.card_insert_of_notMem hne,hcard] at hbound
  omega

end UnitaryFive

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

namespace UnitaryFive

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none pmod_two_even)
theorem fresh_prime_of_odd_base {x r : ℕ} (hr2 : r ≠ 2) (hx3 : x % 3 = 1)
    (hr : r.Prime) (hr3 : r % 3 = 2) (hd : r ∣ x+1) :
    ∃ s : ℕ, s.Prime ∧ s % 3 = 2 ∧ s ∣ x^r+1 ∧ ¬ s ∣ x+1 := by
  have hodd := hr.odd_of_ne_two hr2
  obtain ⟨Q,hQ,hQmod⟩ := exists_quot_mod (z := x) hodd
  have hxQ : x^r+1 = (x+1)*Q := by simpa only [Nat.add_comm 1] using hQ
  have hQnz : Q ≠ 0 := by intro h; simp [h] at hxQ
  have lte := UnitarySeedLTE.odd_multiplier (p := r) (b := x) (k := 1) (u := r) hr hodd (by simpa using hd) hodd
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

/-- A residue-two odd prime cannot divide both the exceptional 5-exponent and
its local source when at most two odd primes repeat. -/
theorem third_of_overlap {n r : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : ¬3∣n) (h5 : 5∈S)
    (hr : r.Prime) (hr2 : r≠2) (hr3 : r%3=2) (hrd : r∣n.factorization 5)
    (hsrc : r∣5^(n.factorization 5)+1) : 3≤S.card := by
  let e := n.factorization 5
  let b := e/r
  have h5data := (hs 5).mp h5
  have h5pf := Nat.mem_primeFactors.mpr ⟨h5data.1,(dvd_pow_self 5 (by decide : 2≠0)).trans h5data.2.2,hu.2.ne'⟩
  have he : e%2=0 := (branch_none hu hs h3).2.2.2.1 5 h5pf (by decide)
  have hm : b*r=e := Nat.div_mul_cancel hrd
  have hmod := congrArg (fun t : ℕ => t%2) hm
  change (b*r)%2=e%2 at hmod
  rw [Nat.mul_mod,Nat.odd_iff.mp (hr.odd_of_ne_two hr2),Nat.mul_one,Nat.mod_mod] at hmod
  have hbeven : b%2=0 := hmod.trans he
  have hX3 : 5^b%3=1 := pmod_two_even (q:=5) (by decide) hbeven
  have hin : r∣5^b+1 := by
    let : Fact r.Prime := ⟨hr⟩
    have hz := (ZMod.natCast_eq_zero_iff (5^e+1) r).mpr hsrc
    push_cast at hz
    rw [←hm,pow_mul,ZMod.pow_card] at hz
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact hz
  obtain ⟨s,hsprime,hs3,hsd,hsnew⟩ := fresh_prime_of_odd_base hr2 hX3 hr hr3 hin
  rw [←pow_mul,hm] at hsd
  have hs2 : s≠2 := by
    rintro rfl
    exact hsnew (by have hbo := Nat.odd_iff.mp ((by decide : Odd 5).pow (n:=b)); omega)
  have h54 : 5≠r ∧ 5≠s := by
    have hepos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos h5pf
    have hdiv : 5∣5^e := dvd_pow_self 5 (by dsimp [e]; omega)
    constructor
    · rintro rfl
      have hsrc' : 5∣5^e+1 := hsrc
      omega
    · rintro rfl
      omega
  have rs : r≠s := fun h => hsnew (h ▸ hin)
  have mr := source_mem hu hs h3 h5pf hr hr2 hr3 (by simpa only [Nat.add_comm 1] using hsrc)
  have ms := source_mem hu hs h3 h5pf hsprime hs2 hs3 (by simpa only [Nat.add_comm 1] using hsd)
  have sz := Finset.card_le_card (Finset.insert_subset h5 (Finset.insert_subset mr (Finset.singleton_subset_iff.mpr ms)))
  simpa [h54.1,h54.2,rs] using sz

end UnitaryFive

#print axioms UnitaryFive.joint_exclusion
#print axioms UnitaryFive.arbitrary_support_progressions
#print axioms UnitaryFive.third_of_overlap
