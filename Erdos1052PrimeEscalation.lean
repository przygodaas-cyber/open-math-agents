import Erdos1052ConnectedSources
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SuccessorParity

/-- The cyclotomic cofactor for an odd prime exponent contains the prime exactly once. -/
theorem cofactor_data {x r : ℕ} (hx2 : x % 2 = 0) (hx3 : x % 3 = 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ x+1) :
    let c := (x^r+1)/(x+1)
    (x+1)*c = x^r+1 ∧ c % 2 = 1 ∧ c % 3 = 1 ∧ c.factorization r = 1 := by
  let c := (x^r+1)/(x+1)
  have he : Odd r := hr.odd_of_ne_two hr2
  have hd' : x+1 ∣ x^r+1 := by simpa using he.nat_add_dvd_pow_add_pow x 1
  have hmul : (x+1)*c = x^r+1 := Nat.mul_div_cancel' hd'
  have hc0 : c ≠ 0 := by intro h; rw [h, mul_zero] at hmul; omega
  have h1 : x^r % 3 = 1 := by
    change x^r ≡ 1 [MOD 3]
    simpa using (show x ≡ 1 [MOD 3] from hx3).pow r
  have h0 : x^r % 2 = 0 := Nat.mod_eq_zero_of_dvd <|
    (Nat.dvd_of_mod_eq_zero hx2).trans (dvd_pow_self x hr.ne_zero)
  have hc2 : c % 2 = 1 := by
    have h := congrArg (fun a : ℕ => a % 2) hmul
    change ((x+1)*c)%2 = (x^r+1)%2 at h
    rw [Nat.mul_mod, show (x+1)%2=1 by omega, one_mul] at h
    omega
  have hc3 : c % 3 = 1 := by
    have h := congrArg (fun a : ℕ => a % 3) hmul
    change ((x+1)*c)%3 = (x^r+1)%3 at h
    rw [Nat.mul_mod, show (x+1)%3=2 by omega] at h
    omega
  have hn : ¬ r ∣ x := by
    intro hx
    have h := (Nat.dvd_add_iff_right hx).mpr hd
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    have := hr.two_le
    omega
  let : Fact r.Prime := ⟨hr⟩
  have hlte : (x^r+1).factorization r = (x+1).factorization r + 1 := by
    simpa [Nat.factorization_def _ hr, padicValNat.self hr.one_lt] using
      (padicValNat.pow_add_pow he hd hn (n := r) he)
  rw [← hmul, Nat.factorization_mul (by omega) hc0, Finsupp.add_apply] at hlte
  exact ⟨hmul,hc2,hc3,Nat.add_left_cancel hlte⟩

/-- Peeling off the unique r leaves a number that is 2 modulo 3 and odd.
An odd-valuation residue-two prime there differs from r and retains that parity in c. -/
theorem cofactor_witness {x r : ℕ} (hx2 : x % 2 = 0) (hx3 : x % 3 = 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r % 3 = 2) (hd : r ∣ x+1) :
    ∃ s, s.Prime ∧ s ≠ 2 ∧ s ≠ r ∧ s % 3 = 2 ∧ s ∣ (x^r+1)/(x+1) ∧
      ((x^r+1)/(x+1)).factorization s % 2 = 1 := by
  let c := (x^r+1)/(x+1)
  obtain ⟨hmul,hc2,hc3,hv⟩ := cofactor_data hx2 hx3 hr hr2 hd
  change (x+1)*c=x^r+1 at hmul
  change c.factorization r=1 at hv
  change c%2=1 at hc2
  change c%3=1 at hc3
  have hc0 : c ≠ 0 := by omega
  have hrc : r ∣ c := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨d,hd'⟩ := hrc
  have hd0 : d ≠ 0 := by rintro rfl; simp [hd'] at hc0
  have hd3 : d%3 = 2 := by
    rw [hd',Nat.mul_mod,hr3] at hc3
    omega
  obtain ⟨s,hs,hs3,hsd,hsv⟩ := exists_odd_valuation hd3
  have hdc : d ∣ c := hd' ▸ dvd_mul_left d r
  have hs2 : s ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd (hsd.trans hdc)
    omega
  have hv' : c.factorization r = 1 + d.factorization r := by
    rw [hd',Nat.factorization_mul hr.ne_zero hd0, Finsupp.add_apply, hr.factorization_self]
  have hsr : s ≠ r := by rintro rfl; omega
  have hs' : c.factorization s = d.factorization s := by
    have hns : ¬s∣r := fun h => hsr <| (Nat.prime_dvd_prime_iff_eq hs hr).mp h
    rw [hd',Nat.factorization_mul hr.ne_zero hd0,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hns,zero_add]
  exact ⟨s,hs,hs2,hsr,hs3,hsd.trans hdc,hs' ▸ hsv⟩

end SuccessorParity
#print axioms SuccessorParity.cofactor_data
#print axioms SuccessorParity.cofactor_witness

namespace PrimeEscalation

/-- If s divides (X^r+1)/(X+1) and X+1, then s divides r. -/
theorem common_dvd_exponent {X r C s : ℕ} (hr : Odd r)
    (hC : (X+1)*C=X^r+1) (hsC : s ∣ C) (hsX : s ∣ X+1) : s ∣ r := by
  have hgeom := geom_sum_mul (-(X:ℤ)) r
  rw [hr.neg_pow] at hgeom
  have hCZ : ((X:ℤ)+1)*C=(X:ℤ)^r+1 := by exact_mod_cast hC
  have hpoly : (C:ℤ) = ∑ i ∈ Finset.range r, (-(X:ℤ))^i := by
    apply mul_left_cancel₀ (show (X:ℤ)+1≠0 by positivity)
    linear_combination hCZ + hgeom
  have hcast := congrArg (Int.castRingHom (ZMod s)) hpoly
  simp only [map_sum, map_pow, map_neg, eq_intCast, Int.cast_natCast] at hcast
  have minus : -(X:ZMod s) = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff (X+1) s).mpr hsX
    push_cast at hz
    linear_combination -hz
  rw [minus] at hcast
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcast
  exact (ZMod.natCast_eq_zero_iff r s).mp (hcast ▸ (ZMod.natCast_eq_zero_iff C s).mpr hsC)

/-- Any new prime divides the cofactor at exact order r, hence is larger than r. -/
theorem order_of_new_prime {X r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (ho : Odd r) (hq : s ∣ X^r+1) (hold : ¬s∣X+1) :
    orderOf (-(X:ZMod s)) = r ∧ r ∣ s-1 ∧ r < s := by
  have : Fact r.Prime := ⟨hr⟩
  have : Fact s.Prime := ⟨hs⟩
  have hz := (ZMod.natCast_eq_zero_iff (X^r+1) s).mpr hq
  push_cast at hz
  have hpow : (-(X:ZMod s))^r=1 := by rw [ho.neg_pow]; linear_combination -hz
  have hne : -(X:ZMod s)≠1 := by
    intro h
    apply hold
    apply (ZMod.natCast_eq_zero_iff (X+1) s).mp
    push_cast
    linear_combination -h
  have he := orderOf_eq_prime hpow hne
  have hdiv : r ∣ s-1 := by
    rw [←he]
    apply ZMod.orderOf_dvd_card_sub_one
    intro h
    rw [h, zero_pow hr.ne_zero] at hpow
    exact zero_ne_one hpow
  exact ⟨he,hdiv,lt_of_le_of_lt (Nat.le_of_dvd (by have := hs.two_le; omega) hdiv)
    (by have := hs.two_le; omega)⟩

theorem order_of_cofactor_prime {X r C s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (ho : Odd r) (hne : s ≠ r) (hC : (X+1)*C=X^r+1) (hsC : s ∣ C) :
    ¬s∣X+1 ∧ orderOf (-(X:ZMod s)) = r ∧ r ∣ s-1 ∧ r < s := by
  have hold : ¬s∣X+1 := fun hd => hne ((hr.eq_one_or_self_of_dvd s
    (common_dvd_exponent ho hC hsC hd)).resolve_left hs.ne_one)
  exact ⟨hold,order_of_new_prime hr hs ho (hC ▸ hsC.mul_left _) hold⟩

end PrimeEscalation
#print axioms PrimeEscalation.order_of_cofactor_prime

namespace PrimeEscalation
open scoped BigOperators

/-- The two congruences `s = 1 mod (4*r)` and `s = 2 mod 3` imply `8*r < s`
when `r = 2 mod 3`. -/
theorem growth {r s a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r%3=2)
    (hs : s.Prime) (hs2 : s≠2) (hs3 : s%3=2) (ha : 2∣a)
    (hsD : s ∣ 2^a+1) (hdiv : r ∣ s-1) : 8*r+1 ≤ s := by
  obtain ⟨b,rfl⟩ := ha
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt (n:=1) (a:=2^b) hs hs2
    (by simpa [← pow_mul, Nat.mul_comm b 2] using hsD)
  have h4 : 4 ∣ s-1 := ⟨k, by norm_num at hk; omega⟩
  have hcop : Nat.Coprime 4 r := by
    have h := (hr.coprime_iff_not_dvd.mpr (show ¬r∣2 from fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))).symm
    simpa using h.pow_left 2
  obtain ⟨t,ht⟩ := (hcop.mul_dvd_of_dvd_of_dvd h4 hdiv)
  have sp := hs.two_le
  have ht2 : 2 ≤ t := by
    by_contra! hn
    interval_cases t <;> simp_all <;> omega
  have hmul := Nat.mul_le_mul_left (4*r) ht2
  omega

/-- Passing from `a` to `a/r` retains the factor `r` by Fermat's little theorem. -/
theorem reduced_base {a r : ℕ} (ha : 0<a) (hae : a%2=0)
    (hr : r.Prime) (hr2 : r≠2) (hrd : r∣a) (hd : r∣2^a+1) :
    let X := 2^(a/r)
    X%2=0 ∧ X%3=1 ∧ r∣X+1 ∧ X^r=2^a := by
  haveI : Fact r.Prime := ⟨hr⟩
  let b := a/r
  have heq : b*r=a := Nat.div_mul_cancel hrd
  have hb0 : b≠0 := by intro h; simp [h] at heq; omega
  have hrOdd := hr.eq_two_or_odd.resolve_left hr2
  have heven : b%2=0 := by
    have hm := congrArg (fun t : ℕ => t%2) heq
    simp only [Nat.mul_mod,hrOdd,Nat.mul_one,Nat.mod_mod] at hm
    omega
  have hp : (2^b)^r=2^a := by rw [←pow_mul,heq]
  have h3 : 2^b%3=1 := by
    obtain ⟨t,ht⟩ := Nat.even_iff.mpr heven
    have H : (2:ℕ)^b=4^t := by rw [ht,←two_mul,pow_mul]; norm_num
    rw [H,Nat.pow_mod]; simp
  have hx : r∣2^b+1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr hd
    rw [←hp] at hz
    push_cast at hz
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    simpa only [ZMod.pow_card] using hz
  exact ⟨Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hb0),h3,hx,hp⟩

/-- A maximal divisor with residue two exists, lies outside the exponent, and
can be chosen to occur to odd multiplicity. -/
theorem maximal_seed {M a : ℕ}
    (nonempty : ∃ p ∈ M.primeFactors, p≠2 ∧ p%3=2 ∧ M.factorization p%2=1)
    (step : ∀ r ∈ M.primeFactors, r≠2 → r%3=2 → r∣a →
      ∃ s ∈ M.primeFactors, s≠2 ∧ s%3=2 ∧ M.factorization s%2=1 ∧ r<s) :
    ∃ p ∈ M.primeFactors, p≠2 ∧ p%3=2 ∧ M.factorization p%2=1 ∧ ¬p∣a := by
  let P := M.primeFactors.filter (fun p => p≠2 ∧ p%3=2 ∧ M.factorization p%2=1)
  obtain ⟨p,hp,hp'⟩ := nonempty
  have hn : P.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,hp'⟩⟩
  let r := P.max' hn
  obtain ⟨hr,hr2,hr3,hrv⟩ := Finset.mem_filter.mp (P.max'_mem hn)
  refine ⟨r,hr,hr2,hr3,hrv,?_⟩
  intro hd
  obtain ⟨s,hs,hs2,hs3,hsv,hgt⟩ := step r hr hr2 hr3 hd
  exact (Nat.not_lt_of_ge (P.le_max' s (Finset.mem_filter.mpr ⟨hs,hs2,hs3,hsv⟩))) hgt

end PrimeEscalation

namespace PrimeEscalation

/-- Each shared residue-two prime forces a much larger one in the same sum,
to odd multiplicity. No hypothesis on unitary perfect numbers is needed. -/
theorem dyadic_step {a r : ℕ} (ha : 0<a) (he : a%2=0)
    (hr : r.Prime) (hr2 : r≠2) (hr3 : r%3=2) (hra : r∣a) (hrM : r∣2^a+1) :
    ∃ s, s.Prime ∧ s≠2 ∧ s%3=2 ∧ s∣2^a+1 ∧ (2^a+1).factorization s%2=1 ∧
      r∣s-1 ∧ 8*r+1≤s := by
  let X:=2^(a/r)
  let C:=(X^r+1)/(X+1)
  obtain ⟨hx2,hx3,hrX,hX⟩ := reduced_base ha he hr hr2 hra hrM
  change X%2=0 at hx2
  change X%3=1 at hx3
  change r∣X+1 at hrX
  change X^r=2^a at hX
  obtain ⟨s,hs,hs2,hsr,hs3,hsc,hodd⟩ := SuccessorParity.cofactor_witness hx2 hx3 hr hr2 hr3 hrX
  obtain ⟨hm,_,_,_⟩ := SuccessorParity.cofactor_data hx2 hx3 hr hr2 hrX
  change (X+1)*C=X^r+1 at hm
  change s∣C at hsc
  obtain ⟨hprev,_,hdiv,_⟩ := order_of_cofactor_prime hr hs (hr.odd_of_ne_two hr2) hsr hm hsc
  have hfull : (X+1)*C=2^a+1 := by rw [hm,hX]
  have hC : C≠0 := by intro h; simp [h] at hfull
  have hsM : s∣2^a+1 := hfull ▸ hsc.mul_left (X+1)
  have equals : (2^a+1).factorization s = C.factorization s := by
    rw [←hfull,Nat.factorization_mul (by omega) hC,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hprev,zero_add]
  exact ⟨s,hs,hs2,hs3,hsM,equals ▸ hodd,hdiv,growth hr hr2 hr3 hs hs2 hs3
    (Nat.dvd_of_mod_eq_zero he) hsM hdiv⟩

/-- One residue-two odd prime occurs to odd multiplicity and does not divide the exponent. -/
theorem escaping_seed {a : ℕ} (ha : 0<a) (he : a%2=0) :
    ∃ p, p.Prime ∧ p≠2 ∧ p%3=2 ∧ p∣2^a+1 ∧ (2^a+1).factorization p%2=1 ∧ ¬p∣a := by
  have hM : (2^a+1)%3=2 := by
    obtain ⟨k,hk⟩ := Nat.even_iff.mpr he
    have h : (2:ℕ)^a=4^k := by rw [hk,←two_mul,pow_mul]; norm_num
    rw [h,Nat.add_mod,Nat.pow_mod]; simp
  have hM2 : ¬2∣2^a+1 := by
    have h := dvd_pow_self 2 (by omega : a ≠ 0)
    omega
  obtain ⟨p,hp,hp3,hpM,hpv⟩ := SuccessorParity.exists_odd_valuation hM
  have hpos : 2^a+1≠0 := by positivity
  have hne : p≠2 := fun h => hM2 (h ▸ hpM)
  have H := maximal_seed (a:=a) (M:=2^a+1) ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpM,hpos⟩,hne,hp3,hpv⟩
  obtain ⟨q,hq,hq2,hq3,hqv,hqa⟩ := H (by
    intro r hr hr2 hr3 hra
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨s,hs,hs2,hs3,hsD,hsV,_,hle⟩ := dyadic_step ha he pr hr2 hr3 hra hd
    exact ⟨s,Nat.mem_primeFactors.mpr ⟨hs,hsD,hpos⟩,hs2,hs3,hsV,by omega⟩)
  exact ⟨q,Nat.prime_of_mem_primeFactors hq,hq2,hq3,Nat.dvd_of_mem_primeFactors hq,hqv,hqa⟩

end PrimeEscalation
#print axioms PrimeEscalation.dyadic_step
#print axioms PrimeEscalation.escaping_seed

namespace PrimeEscalation

/-- At least k distinct residue-two primes strictly larger than the seed occur to
odd multiplicity after k successive r-th powers. -/
theorem odd_larger_support {Y r : ℕ} (hY2 : Y%2=0) (hY3 : Y%3=1)
    (hr : r.Prime) (hr2 : r≠2) (hr3 : r%3=2) (hseed : r∣Y+1) (k : ℕ) :
    let M := Y^(r^k)+1
    k ≤ (M.primeFactors.filter (fun s => r<s ∧ s%3=2 ∧ M.factorization s % 2=1)).card := by
  classical
  let family (m : ℕ) := m.primeFactors.filter (fun s => r<s ∧ s%3=2 ∧ m.factorization s % 2=1)
  change k ≤ (family (Y^(r^k)+1)).card
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let X := Y^(r^k)
    let C := (X^r+1)/(X+1)
    have ho := hr.odd_of_ne_two hr2
    have hodd : Odd (r^k) := ho.pow
    have he : Y^(r^(k+1))=X^r := by rw [pow_succ, pow_mul]
    have hX2 : X%2=0 := Nat.mod_eq_zero_of_dvd <| (Nat.dvd_of_mod_eq_zero hY2).trans
      (dvd_pow_self Y (pow_ne_zero k hr.ne_zero))
    have hX3 : X%3=1 := by simp [X, Nat.pow_mod Y, hY3]
    have hRX : r∣X+1 := hseed.trans (by simpa [X] using hodd.nat_add_dvd_pow_add_pow Y 1)
    obtain ⟨s,hs,_,hsr,hs3,hsC,hsv⟩ := SuccessorParity.cofactor_witness hX2 hX3 hr hr2 hr3 hRX
    change s∣C at hsC
    change C.factorization s % 2=1 at hsv
    have hprod : (X+1)*C=X^r+1 := (SuccessorParity.cofactor_data hX2 hX3 hr hr2 hRX).1
    have hc0 : C≠0 := by intro eq; rw [eq,mul_zero] at hprod; omega
    obtain ⟨hnew,_,_,hlt⟩ := order_of_cofactor_prime hr hs ho hsr hprod hsC
    have hv (q : ℕ) : (X^r+1).factorization q = (X+1).factorization q + C.factorization q := by
      rw [←hprod,Nat.factorization_mul (by omega) hc0,Finsupp.add_apply]
    have hsnew : s∉family (X+1) := fun ha => hnew (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp ha).1)
    have hsinside : s∈family (X^r+1) := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hs,hprod ▸ hsC.mul_left _,by omega⟩,hlt,hs3,?_⟩
      rw [hv,Nat.factorization_eq_zero_of_not_dvd hnew,zero_add,hsv]
    have hsub : family (X+1) ⊆ family (X^r+1) := by
      intro q hq
      obtain ⟨hqp,hltq,hclass,hoddq⟩ := Finset.mem_filter.mp hq
      have hqd := Nat.dvd_of_mem_primeFactors hqp
      have hqp' := Nat.prime_of_mem_primeFactors hqp
      have qnc : ¬q∣C := by
        intro qC
        exact (order_of_cofactor_prime hr hqp' ho hltq.ne' hprod qC).1 hqd
      refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp',hprod ▸ hqd.mul_right _,by omega⟩,hltq,hclass,?_⟩
      rw [hv,Nat.factorization_eq_zero_of_not_dvd qnc,add_zero,hoddq]
    have hcard := Finset.card_le_card (Finset.insert_subset hsinside hsub)
    rw [Finset.card_insert_of_notMem hsnew] at hcard
    rw [he]
    exact (Nat.succ_le_succ ih).trans hcard

/-- The seed itself adds one further prime in residue class 2. -/
theorem repeated_support {Y r : ℕ} (hY2 : Y%2=0) (hY3 : Y%3=1)
    (hr : r.Prime) (hr2 : r≠2) (hr3 : r%3=2) (hseed : r∣Y+1) (k : ℕ) :
    k+1 ≤ ((Y^(r^k)+1).primeFactors.filter (fun s => s%3=2)).card := by
  classical
  let M := Y^(r^k)+1
  let T := M.primeFactors.filter (fun s => r<s ∧ s%3=2 ∧ M.factorization s % 2=1)
  have h1 : k≤T.card := odd_larger_support hY2 hY3 hr hr2 hr3 hseed k
  have ho : Odd (r^k) := (hr.odd_of_ne_two hr2).pow
  have hd : r∣M := hseed.trans (by simpa [M] using ho.nat_add_dvd_pow_add_pow Y 1)
  have hrmem : r∈M.primeFactors.filter (fun s => s%3=2) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,by simp [M]⟩,hr3⟩
  have hnot : r∉T := fun h => (Nat.lt_irrefl _) (Finset.mem_filter.mp h).2.1
  have hsub : T ⊆ M.primeFactors.filter (fun s => s%3=2) := by
    intro s hs
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp hs).2.2.1⟩
  have hh := Finset.card_le_card (Finset.insert_subset hrmem hsub)
  rw [Finset.card_insert_of_notMem hnot] at hh
  exact (Nat.succ_le_succ h1).trans hh

end PrimeEscalation
#print axioms PrimeEscalation.odd_larger_support
#print axioms PrimeEscalation.repeated_support

namespace PrimeEscalation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none fact2_eq dvd_two_mul_of_src dvd_of_dvd_two_mul cop2)

/-- Every odd residue-two prime in the dyadic source belongs to the event's repeated support. -/
theorem in_repeated {n s : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : ¬3∣n)
    (hs : s.Prime) (hs2 : s≠2) (hs3 : s%3=2) (hd : s∣2^(padicValNat 2 n)+1) : s∈S := by
  have hn := hu.2.ne'
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hu,hn⟩
  have hd' := dvd_two_mul_of_src hu h2 (show s ∣ 1+2^n.factorization 2 by simpa [fact2_eq,add_comm] using hd)
  have hsn := dvd_of_dvd_two_mul (cop2 hs hs2) hd'
  have hse := (branch_none hu hS h3).2.2.2.1 s (Nat.mem_primeFactors.mpr ⟨hs,hsn,hn⟩) hs3
  have hsp := hs.factorization_pos_of_dvd hn hsn
  exact (hS s).mpr ⟨hs,hs2,(hs.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩

/-- Any odd-multiplicity dyadic seed has another odd-multiplicity source when
its target exponent is even. -/
theorem other_source {n r : ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime)
    (hr2 : r≠2) (he : n.factorization r%2=0)
    (hodd : (2^(padicValNat 2 n)+1).factorization r%2=1) :
    ∃ p∈n.primeFactors, p≠2 ∧ (1+p^n.factorization p).factorization r%2=1 := by
  classical
  have hn := hu.2.ne'
  have h2pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hu,hn⟩
  let w (p:ℕ) := (1+p^n.factorization p).factorization r
  have hcon := congrArg (fun m : ℕ => m.factorization r) (prod_eq_two_mul hu)
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization r = (2*n).factorization r at hcon
  have h2 : (2:ℕ).factorization r=0 := by simp [Nat.Prime.factorization Nat.prime_two,hr2.symm]
  rw [Nat.factorization_prod_apply (g := fun p => 1+p^n.factorization p) (fun _ _ => by omega),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn,Finsupp.add_apply,h2,zero_add] at hcon
  change (∑ p ∈ n.primeFactors, w p) = n.factorization r at hcon
  rw [← Finset.add_sum_erase _ _ h2pf] at hcon
  have hw : w 2 % 2 = 1 := by simpa [w,fact2_eq,add_comm] using hodd
  by_contra h
  have hsum : 2 ∣ ∑ p ∈ n.primeFactors.erase 2, w p := by
    apply Finset.dvd_sum
    intro p hp
    obtain ⟨hne,hpf⟩ := Finset.mem_erase.mp hp
    apply Nat.dvd_of_mod_eq_zero
    by_contra hh
    exact h ⟨p,hpf,hne,by change w p % 2=1; omega⟩
  have := Nat.mod_eq_zero_of_dvd hsum
  omega

/-- A repeated seed outside the exponent has two odd-multiplicity sources. -/
theorem escaping_repeated_donor {n : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : ¬3∣n) :
    let a := padicValNat 2 n
    ∃ r∈S, r%3=2 ∧ r∣2^a+1 ∧ (2^a+1).factorization r%2=1 ∧ ¬r∣a ∧
      ∃ p∈n.primeFactors, p≠2 ∧ (1+p^n.factorization p).factorization r%2=1 := by
  obtain ⟨ha,ha2,_,he,_⟩ := branch_none hu hS h3
  obtain ⟨r,hr,hr2,hr3,hd,hv,hra⟩ := escaping_seed (by omega) ha
  have hmem := in_repeated hu hS h3 hr hr2 hr3 hd
  have hrn := ((hS r).mp hmem).2.2
  have hpf := Nat.mem_primeFactors.mpr ⟨hr, (dvd_pow_self r (by decide : 2≠0)).trans hrn,hu.2.ne'⟩
  exact ⟨r,hmem,hr3,hd,hv,hra,other_source hu hr hr2 (he r hpf hr3) hv⟩

end PrimeEscalation
#print axioms PrimeEscalation.escaping_repeated_donor

namespace PrimeEscalation

/-- Remove an entire prime power from the exponent without losing this prime divisor. -/
theorem reduced_power_base {a r k : ℕ} (ha : 0<a) (hae : a%2=0)
    (hr : r.Prime) (hr2 : r≠2) (hrd : r^k∣a) (hd : r∣2^a+1) :
    ∃ Y : ℕ, Y%2=0 ∧ Y%3=1 ∧ r∣Y+1 ∧ Y^(r^k)=2^a := by
  let : Fact r.Prime := ⟨hr⟩
  let b := a/(r^k)
  have heq : b*(r^k)=a := Nat.div_mul_cancel hrd
  have hb0 : b≠0 := by intro h; simp [h] at heq; omega
  have hodd : Odd (r^k) := (hr.odd_of_ne_two hr2).pow
  have heven : b%2=0 := by
    have hm := congrArg (fun t : ℕ => t%2) heq
    simp only [Nat.mul_mod, Nat.odd_iff.mp hodd, Nat.mul_one,Nat.mod_mod] at hm
    omega
  have hp : (2^b)^(r^k)=2^a := by rw [←pow_mul,heq]
  have h3 : 2^b%3=1 := by
    obtain ⟨t,ht⟩ := Nat.even_iff.mpr heven
    have H : (2:ℕ)^b=4^t := by rw [ht,←two_mul,pow_mul]; rfl
    rw [H,Nat.pow_mod]; simp
  have H (y : ZMod r) (j : ℕ) : y^(r^j)=y := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,pow_mul,ZMod.pow_card,ih]
  have hx : r∣2^b+1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr hd
    rw [←hp] at hz
    push_cast at hz
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    simpa only [H] using hz
  exact ⟨2^b,Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hb0),h3,hx,hp⟩

end PrimeEscalation
#print axioms PrimeEscalation.reduced_power_base

namespace PrimeEscalation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_none)

/-- Every prime power r^k in the exponent, with r an odd residue-two divisor of the
2-source, forces at least k+1 repeated primes. At least k are larger than r, occur
with odd multiplicity in the 2-source, and have a further odd-multiplicity source. -/
theorem unitary_seed_tower {n r k : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : ¬3∣n)
    (hr : r.Prime) (hr2 : r≠2) (hr3 : r%3=2)
    (hpow : r^k ∣ padicValNat 2 n) (hseed : r∣2^(padicValNat 2 n)+1) :
    let M := 2^(padicValNat 2 n)+1
    k+1 ≤ S.card ∧ k ≤ (S.filter (fun s => r<s ∧ s%3=2 ∧ M.factorization s%2=1 ∧
      ∃ p∈n.primeFactors, p≠2 ∧ (1+p^n.factorization p).factorization s%2=1)).card := by
  classical
  let a := padicValNat 2 n
  let M := 2^a+1
  obtain ⟨ha,ha2,_,he,_⟩ := branch_none hu hS h3
  obtain ⟨Y,hY2,hY3,hYseed,hYpow⟩ := reduced_power_base (by omega) ha hr hr2 hpow hseed
  have hodd : ¬2∣M := by
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (show a≠0 by dsimp [a]; omega)
    change ¬2∣2^a+1
    omega
  let T := M.primeFactors.filter (fun s => r<s ∧ s%3=2 ∧ M.factorization s%2=1)
  have ht : k≤T.card := by
    simpa only [T,M,a,hYpow] using odd_larger_support hY2 hY3 hr hr2 hr3 hYseed k
  let D := S.filter (fun s => r<s ∧ s%3=2 ∧ M.factorization s%2=1 ∧
    ∃ p∈n.primeFactors, p≠2 ∧ (1+p^n.factorization p).factorization s%2=1)
  have htd : T ⊆ D := by
    intro s hs
    obtain ⟨hp,hlt,hres,hval⟩ := Finset.mem_filter.mp hs
    have hspr := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    have hs2 : s≠2 := fun h => hodd (h ▸ hdiv)
    have hmem := in_repeated hu hS h3 hspr hs2 hres hdiv
    have hsq := ((hS s).mp hmem).2.2
    have hpf := Nat.mem_primeFactors.mpr ⟨hspr,(dvd_pow_self s (by decide : 2≠0)).trans hsq,hu.2.ne'⟩
    exact Finset.mem_filter.mpr ⟨hmem,hlt,hres,hval,other_source hu hspr hs2 (he s hpf hres) hval⟩
  have hD : k ≤ D.card := ht.trans (Finset.card_le_card htd)
  have hrmem := in_repeated hu hS h3 hr hr2 hr3 hseed
  have hrnot : r∉D := fun h => (Nat.lt_irrefl r) (Finset.mem_filter.mp h).2.1
  have hc := Finset.card_le_card (Finset.insert_subset hrmem (Finset.filter_subset _ S : D ⊆ S))
  rw [Finset.card_insert_of_notMem hrnot] at hc
  exact ⟨by omega,hD⟩

/-- Only members of the residue-two class of the repeated support are needed in the count. -/
theorem residue_two_tower_bound {n r k : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : ¬3∣n)
    (hr : r.Prime) (hr2 : r≠2) (hr3 : r%3=2)
    (hpow : r^k ∣ padicValNat 2 n) (hseed : r∣2^(padicValNat 2 n)+1) :
    k+1 ≤ (S.filter (fun p => p%3=2)).card := by
  classical
  have hx := (unitary_seed_tower hu hS h3 hr hr2 hr3 hpow hseed).2
  have hrmem := in_repeated hu hS h3 hr hr2 hr3 hseed
  let D := S.filter (fun s => r<s ∧ s%3=2 ∧ (2^(padicValNat 2 n)+1).factorization s%2=1 ∧
    ∃ p∈n.primeFactors, p≠2 ∧ (1+p^n.factorization p).factorization s%2=1)
  change k ≤ D.card at hx
  have hsub : D ⊆ S.filter (fun p => p%3=2) := fun s hs => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp hs).2.2.1⟩
  have hrnot : r∉D := fun h => (Nat.lt_irrefl r) (Finset.mem_filter.mp h).2.1
  have hc := Finset.card_le_card (Finset.insert_subset (Finset.mem_filter.mpr ⟨hrmem,hr3⟩) hsub)
  rw [Finset.card_insert_of_notMem hrnot] at hc
  omega

/-- The r-adic valuation of the dyadic exponent is strictly smaller than the repeated support. -/
theorem exponent_valuation_lt_support {n r : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : ¬3∣n)
    (hr : r.Prime) (hr2 : r≠2) (hr3 : r%3=2) (hseed : r∣2^(padicValNat 2 n)+1) :
    (padicValNat 2 n).factorization r < S.card :=
  (unitary_seed_tower hu hS h3 hr hr2 hr3 (Nat.ordProj_dvd _ _) hseed).1

/-- In the first Fermat branch every power of five in the dyadic exponent counts. -/
theorem five_adic_support {n : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : ¬3∣n)
    (hclass : padicValNat 2 n % 4 = 2) :
    (padicValNat 2 n).factorization 5 + 1 ≤ (S.filter (fun p => p%3=2)).card := by
  let a := padicValNat 2 n
  have hq : a = 4*(a/4)+2 := by dsimp [a]; omega
  have hmod : ((2:ℕ)^4)^(a/4) ≡ 1 [MOD 5] := by
    simpa using (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (a/4)
  have hfive : 5 ∣ 2^a+1 := by
    have h2a : 2^a ≡ 4 [MOD 5] := by
      calc 2^a = ((2:ℕ)^4)^(a/4)*2^2 := by conv_lhs => rw [hq,pow_add,pow_mul]
           _ ≡ 4 [MOD 5] := hmod.mul_right _
    apply Nat.dvd_of_mod_eq_zero
    exact (h2a.add_right 1).trans (by decide : 4+1 ≡ 0 [MOD 5])
  exact residue_two_tower_bound hu hS h3 (by decide : Nat.Prime 5) (by decide) (by decide)
    (Nat.ordProj_dvd _ _) hfive

/-- The entire progression a = 50 modulo 100 is excluded if only two repeated odd primes exist. -/
theorem three_repeated_at_fifty {n : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : ¬3∣n)
    (hc : padicValNat 2 n % 100 = 50) :
    3 ≤ (S.filter (fun p => p%3=2)).card := by
  have h := five_adic_support hu hS h3 (by omega)
  have h25 : 5^2 ∣ padicValNat 2 n := by change 25∣padicValNat 2 n; omega
  have hpos : padicValNat 2 n ≠ 0 := by omega
  have := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hpos).mp h25
  omega

end PrimeEscalation
#print axioms PrimeEscalation.unitary_seed_tower

namespace TernaryTower

/-- A prime of exact ternary order at every level of an odd exponent.
The prime is taken from x²−x+1 for x=b^(3^i). -/
theorem level (b i : ℕ) (hb : 2 ≤ b) (h3 : b % 3 = 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ b ^ (3 ^ (i+1)) + 1 ∧
      orderOf (-(b : ZMod p)) = 3^(i+1) ∧ 3^(i+1) ∣ p-1 := by
  let x := b ^ (3^i)
  have hx : 2 ≤ x := by
    exact hb.trans (Nat.le_self_pow (by positivity : 3^i ≠ 0) b)
  have hxm : x % 3 = 1 := by simp [x, Nat.pow_mod b, h3]
  let t := x - 1
  have he : t+1=x := Nat.sub_add_cancel (by omega)
  have ht : 1 ≤ t := by omega
  have htm : t % 3 = 0 := by omega
  let C := t*t+t+1
  have hC : 1 < C := by dsimp [C]; nlinarith
  have hCm : C % 3 = 1 := by simp [C, Nat.add_mod, Nat.mul_mod, htm]
  let p := C.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ C := Nat.minFac_dvd _
  have hp3 : p ≠ 3 := by
    intro eq
    rw [eq] at hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have hfac : x^3 + 1 = (x+1)*C := by rw [←he]; dsimp [C]; ring
  have hxp : p ∣ x^3+1 := hfac ▸ hd.mul_left _
  have hbig : b^(3^(i+1))=x^3 := by rw [pow_succ, pow_mul]
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpos : (0:ZMod p) ≠ 1 := zero_ne_one
  have oddpow : Odd (3^i : ℕ) := (by decide : Odd (3:ℕ)).pow
  have negpow : (-(b:ZMod p))^(3^i) = -(x : ZMod p) := by simp [oddpow.neg_pow, x]
  have nzC := (ZMod.natCast_eq_zero_iff C p).mpr hd
  have z3 : (3:ZMod p) ≠ 0 := by
    change ((3:ℕ):ZMod p) ≠ 0
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 3 p).mp h
    exact hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p hdiv).resolve_left hp.ne_one)
  have forbidden : (-(b:ZMod p))^(3^i) ≠ 1 := by
    rw [negpow]
    intro h
    have hxt : (t:ZMod p)+1=(x:ZMod p) := by rw [← Nat.cast_one, ← Nat.cast_add, he]
    change ((t*t+t+1 : ℕ) : ZMod p) = 0 at nzC
    push_cast at nzC
    have htm2 : (t:ZMod p) = -2 := by linear_combination -h + hxt
    rw [htm2] at nzC
    exact z3 (by linear_combination nzC)
  have zpow : (-(b:ZMod p))^(3^(i+1)) = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff (x^3+1) p).mpr hxp
    push_cast at hz
    rw [pow_succ, pow_mul, negpow]
    linear_combination -hz
  have ho : orderOf (-(b:ZMod p)) = 3^(i+1) := orderOf_eq_prime_pow forbidden zpow
  refine ⟨p,hp,hbig ▸ hxp,ho,ho ▸ ZMod.orderOf_dvd_card_sub_one ?_⟩
  intro eq
  rw [eq, zero_pow (by positivity : 3^(i+1) ≠ 0)] at zpow
  exact hpos zpow

end TernaryTower

namespace TernaryTower

/-- Among the prime factors of any multiple of b^(3^k)+1, at least k−r distinct
ones are 1 modulo 3^(r+1). Each one can be distinguished by its exact order. -/
theorem tail_count {b k r n : ℕ} (hb : 2 ≤ b) (h3 : b % 3 = 1)
    (hn : n ≠ 0) (hd : b^(3^k)+1 ∣ n) :
    k-r ≤ (n.primeFactors.filter fun p => 3^(r+1) ∣ p-1).card := by
  classical
  let p (i : ℕ) := (level b i hb h3).choose
  have data (i : ℕ) := (level b i hb h3).choose_spec
  have ord (i : ℕ) : orderOf (-(b:ZMod (p i))) = 3^(i+1) := (data i).2.2.1
  have inj : Function.Injective p := by
    intro i j eq
    have eqv := congrArg (fun q : ℕ => orderOf (-(b:ZMod q))) eq
    change orderOf (-(b:ZMod (p i))) = orderOf (-(b:ZMod (p j))) at eqv
    rw [ord,ord] at eqv
    have := Nat.pow_right_injective (by decide : 2 ≤ 3) eqv
    omega
  have maps : Set.MapsTo p (Finset.Ico r k : Finset ℕ)
      (n.primeFactors.filter fun q => 3^(r+1) ∣ q-1) := by
    intro i hi
    obtain ⟨hri,hik⟩ := Finset.mem_Ico.mp hi
    have hek : k = (i+1) + (k-(i+1)) := by omega
    have odd : Odd (3^(k-(i+1)) : ℕ) := (by decide : Odd (3:ℕ)).pow
    have hplus : b^(3^(i+1))+1 ∣ b^(3^k)+1 := by
      conv_rhs => rw [hek, pow_add, pow_mul]
      simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (b^(3^(i+1))) 1
    have pp := data i
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp.1,pp.2.1.trans (hplus.trans hd),hn⟩,
      (Nat.pow_dvd_pow 3 (by omega : r+1 ≤ i+1)).trans pp.2.2.2⟩
  simpa only [Nat.card_Ico] using Finset.card_le_card_of_injOn p maps inj.injOn

end TernaryTower
#print axioms TernaryTower.level
#print axioms TernaryTower.tail_count
