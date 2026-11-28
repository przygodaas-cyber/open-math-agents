import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.Fermat

namespace BadSeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of fermat_src q_ne_two)

/-- Every odd residue-two prime in q+1 is a repeated prime distinct from q. -/
theorem odd_bad_successor {n q s : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hq : q∈n.primeFactors)
    (hqo : n.factorization q % 2 = 1)
    (huniq : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hs : s.Prime) (hs2 : s≠2) (hs3 : s%3=2) (hsq : s∣q+1) : s≠q ∧ s∈S := by
  have hne : s≠q := by
    rintro rfl
    have hh : s∣1 := (Nat.dvd_add_right (dvd_refl s)).mp hsq
    exact hs.not_dvd_one hh
  have hgeom : q+1 ∣ q ^ n.factorization q+1 := by
    simpa only [one_pow] using (Nat.odd_iff.mpr hqo).nat_add_dvd_pow_add_pow q 1
  have hsrc : s ∣ 1+q^n.factorization q := by rw [add_comm]; exact hsq.trans hgeom
  have hsn := dvd_of_dvd_two_mul (cop2 hs hs2) (dvd_two_mul_of_src hu hq hsrc)
  exact ⟨hne,mem_S_of hu hS huniq hs hs2 hs3 hne hsn⟩

/-- A residue-two seed from the binary source forces a second repeated prime when
it is 8 mod 9 or its successor has an odd prime divisor in residue class two. -/
theorem second_repeated {n q r : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hq : q∈n.primeFactors)
    (hqo : n.factorization q % 2 = 1) (hq9 : q%9≠8)
    (huniq : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hr : r.Prime) (hr3 : r%3=2) (hbin : r∣2^(padicValNat 2 n)+1)
    (hbad : r%9=8 ∨ ∃ s, s.Prime ∧ s≠2 ∧ s%3=2 ∧ s∣r+1) :
    ∃ s ∈ S, s≠q ∧ s%3=2 := by
  by_cases he : r=q
  · subst r
    rcases hbad with h8 | ⟨s,hs,hs2,hs3,hsd⟩
    · exact (hq9 h8).elim
    · obtain ⟨hne,hsS⟩ := odd_bad_successor hu hS hq hqo huniq hs hs2 hs3 hsd
      exact ⟨s,hsS,hne,hs3⟩
  · exact ⟨r,(fermat_src hu hS huniq hr hr3 hbin).resolve_left he,he,hr3⟩

/-- Two of the repeated odd primes of the H2 instance have residue two mod three. -/
theorem two_repeated {n q r : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ha : padicValNat 2 n % 2 = 0)
    (hq : q∈n.primeFactors) (hq3 : q%3=2) (hqo : n.factorization q % 2 = 1)
    (hq9 : q%9≠8) (hqrep : 2≤n.factorization q)
    (huniq : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hr : r.Prime) (hr3 : r%3=2) (hbin : r∣2^(padicValNat 2 n)+1)
    (hbad : r%9=8 ∨ ∃ s, s.Prime ∧ s≠2 ∧ s%3=2 ∧ s∣r+1) :
    2 ≤ (S.filter (fun p => p%3=2)).card := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hqS : q∈S := (hS q).mpr ⟨hp,q_ne_two ha hqo,(hp.pow_dvd_iff_le_factorization hu.2.ne').mpr hqrep⟩
  obtain ⟨s,hsS,hne,hs3⟩ := second_repeated hu hS hq hqo hq9 huniq hr hr3 hbin hbad
  have hsub : ({s,q} : Finset ℕ) ⊆ S.filter (fun p => p%3=2) :=
    Finset.insert_subset (Finset.mem_filter.mpr ⟨hsS,hs3⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hqS,hq3⟩))
  simpa only [Finset.card_pair hne] using Finset.card_le_card hsub

end BadSeed

namespace BadSeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

/-- Every odd prime divisor of a square plus one is one modulo four. -/
theorem mod_four_of_even_binary {a r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (ha : a%2=0) (hbin : r∣2^a+1) : r%4=1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr hbin
  push_cast at hz
  have ee : a=a/2*2 := by omega
  have hx : ((2:ZMod r)^(a/2))^2 = -1 := by
    rw [← pow_mul,←ee]
    linear_combination hz
  have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hx
  have ho := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  omega

/-- For r≡1 mod4 and r≡2 mod9, (r+1)/6 is odd and 2 mod3. -/
theorem obstruction_two_mod_nine {r : ℕ} (h4 : r%4=1) (h9 : r%9=2) :
    ∃ s : ℕ, s.Prime ∧ s≠2 ∧ s%3=2 ∧ s∣r+1 := by
  let d := (r+1)/6
  have h3 : d%3=2 := by dsimp [d]; omega
  have h2 : d%2=1 := by dsimp [d]; omega
  obtain ⟨s,hs,hsd,hs3⟩ := exists_prime_mod3 d h3
  have hs2 : s≠2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hsd
    omega
  have hd : d∣r+1 := ⟨6,by dsimp [d]; omega⟩
  exact ⟨s,hs,hs2,hs3,hsd.trans hd⟩

/-- In the H2 branch, a binary seed in residue 2 or 8 modulo 9 certifies that
at least two repeated odd primes of n have residue two modulo three. -/
theorem two_repeated_mod_nine {n q r : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ha : padicValNat 2 n % 2 = 0)
    (hq : q∈n.primeFactors) (hq3 : q%3=2) (hqo : n.factorization q % 2 = 1)
    (hq9 : q%9≠8) (hqrep : 2≤n.factorization q)
    (huniq : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hr : r.Prime) (hr2 : r≠2) (hbin : r∣2^(padicValNat 2 n)+1)
    (hbad : r%9=2 ∨ r%9=8) : 2 ≤ (S.filter (fun p => p%3=2)).card := by
  apply two_repeated hu hS ha hq hq3 hqo hq9 hqrep huniq hr (by omega) hbin
  rcases hbad with h2 | h8
  · exact Or.inr (obstruction_two_mod_nine (mod_four_of_even_binary hr hr2 ha hbin) h2)
  · exact Or.inl h8

end BadSeed

namespace BadSeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (q_ne_two mem_S_of fermat_src fermat_exists)

/-- The exceptional singleton residue class forces q≡5 mod 36 and q itself
divides the binary source. There are no other odd residue-two primes anywhere
in n, and no odd residue-two prime divides q+1. -/
theorem singleton_seed {n q : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ha : padicValNat 2 n % 2 = 0)
    (hq : q∈n.primeFactors) (hq3 : q%3=2) (hqo : n.factorization q % 2 = 1)
    (hq9 : q%9≠8) (hqrep : 2≤n.factorization q)
    (huniq : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hsingle : (S.filter (fun p => p%3=2)).card ≤ 1) :
    q%36=5 ∧ q∣2^(padicValNat 2 n)+1 ∧
    (∀ s, s.Prime → s≠2 → s%3=2 → s∣n → s=q) ∧
    (∀ s, s.Prime → s≠2 → s%3=2 → ¬s∣q+1) := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hq2 := q_ne_two ha hqo
  have hqS : q∈S := (hS q).mpr ⟨hp,hq2,(hp.pow_dvd_iff_le_factorization hu.2.ne').mpr hqrep⟩
  have only (s : ℕ) (hs : s∈S) (hs3 : s%3=2) : s=q := by
    by_contra hne
    have hsub : ({s,q} : Finset ℕ) ⊆ S.filter (fun p => p%3=2) :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨hs,hs3⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hqS,hq3⟩))
    have hh := (Finset.card_le_card hsub).trans hsingle
    rw [Finset.card_pair hne] at hh
    omega
  obtain ⟨c,hc,hc3,hcd⟩ := fermat_exists hu ha
  have he : c=q := (fermat_src hu hS huniq hc hc3 hcd).elim id (fun h => only c h hc3)
  subst c
  have h4 := mod_four_of_even_binary hp hq2 ha hcd
  have hnine : q%9≠2 := by
    intro hh
    have := two_repeated_mod_nine hu hS ha hq hq3 hqo hq9 hqrep huniq hp hq2 hcd (Or.inl hh)
    omega
  refine ⟨by omega,hcd,?_,?_⟩
  · intro s hs hs2 hs3 hsn
    by_cases he : s=q
    · exact he
    · exact only s (mem_S_of hu hS huniq hs hs2 hs3 he hsn) hs3
  · intro s hs hs2 hs3 hsd
    obtain ⟨hne,hmem⟩ := odd_bad_successor hu hS hq hqo huniq hs hs2 hs3 hsd
    exact hne (only s hmem hs3)

end BadSeed

namespace SparseFermat

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (pmod_two_even dvd_of_dvd_two_mul cop2 dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of)

theorem sparse_local_forcing {n q : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hq : q∈n.primeFactors)
    (he : n.factorization q%2=1) (h3 : q%3=2) (h9 : q%9≠8)
    (huniq : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hs : ∀ r∈S, r%3=2 → r=q) (h4 : q%4=1) : q%9=5 := by
  by_contra hx
  have hm : q%9=2 := by omega
  let N := (q+1)/6
  have hN3 : N%3=2 := by dsimp [N]; omega
  have hN2 : N%2=1 := by dsimp [N]; omega
  have hNN : q+1=6*N := by dsimp [N]; omega
  obtain ⟨r,hr,hrN,hr3⟩ := exists_prime_mod3 N hN3
  have hr2 : r≠2 := by rintro rfl; omega
  have hrq : r∣q+1 := hNN ▸ hrN.mul_left 6
  have hunit : q+1 ∣ 1+q^(n.factorization q) := by
    simpa [Nat.add_comm] using Odd.nat_add_dvd_pow_add_pow q 1 (Nat.odd_iff.mpr he)
  have hrn : r∣n := dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src hu hq (hrq.trans hunit))
  have hrne : r≠q := by
    rintro rfl
    have : r∣1 := (Nat.dvd_add_right (dvd_refl r)).mp hrq
    exact hr.ne_one (Nat.dvd_one.mp this)
  exact hrne (hs r (mem_S_of hu hS huniq hr hr2 hr3 hrne hrn) hr3)

/-- A lone repeated residue-two prime divides the exact Fermat layer. -/
theorem sparse_layer {n q t : ℕ} {S : Finset ℕ}
    (hc : ∀ c, c.Prime → c%3=2 → c∣2^(padicValNat 2 n)+1 → c=q ∨ c∈S)
    (hs : ∀ r∈S, r%3=2 → r=q) (hpos : 0<t)
    (ht : padicValNat 2 n % (2*2^t) = 2^t) :
    q ∣ 2^(2^t)+1 ∧ 2^(t+1) ∣ q-1 := by
  have hte : (2^t)%2=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have hmod := pmod_two_even (q:=2) (by decide) hte
  obtain ⟨r,hr,hd,hr3⟩ := exists_prime_mod3 (2^(2^t)+1) (by omega)
  have hbig : 2^(2^t)+1 ∣ 2^padicValNat 2 n+1 := by
    simpa only [Nat.add_comm 1] using one_add_pow_dvd_of_odd_mul (z:=2) ht
  have hrq := (hc r hr hr3 (hd.trans hbig)).elim id (fun hrS => hs r hrS hr3)
  subst q
  have hr2 : r≠2 := by
    rintro rfl
    have h₁ : 2∣2^(2^t) := dvd_pow_self 2 (by positivity)
    omega
  obtain ⟨u,hu⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 hd
  exact ⟨hd,⟨u,by rw [hu,Nat.add_sub_cancel,Nat.mul_comm]⟩⟩

/-- The whole congruence class with 2-adic valuation five needs a second
negative residue prime. -/
theorem extra_at_fifth_layer {n q : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hq : q∈n.primeFactors)
    (he : n.factorization q%2=1) (h3 : q%3=2) (h9 : q%9≠8)
    (huniq : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hc : ∀ c, c.Prime → c%3=2 → c∣2^(padicValNat 2 n)+1 → c=q ∨ c∈S)
    (h32 : padicValNat 2 n%64=32) : ∃ r∈S, r%3=2 ∧ r≠q := by
  by_contra! hs
  have h641 : 641∣2^padicValNat 2 n+1 := by
    apply Dvd.dvd.trans (by decide : 641∣1+2^32)
    rw [add_comm _ 1]
    exact one_add_pow_dvd_of_odd_mul (by omega)
  have heq := (hc 641 (by norm_num) (by decide) h641).elim id (fun h => hs 641 h (by decide))
  subst q
  have := sparse_local_forcing hu hS hq he h3 h9 huniq hs (by decide)
  norm_num at this

end SparseFermat

namespace SparseFermat
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
/-- When the special prime is the only negative residue in the repeated
support, its residue modulo 36, the exponent residue, and the parity of the
number of prime factors are all fixed. -/
theorem sparse_profile {n q : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hq : q∈n.primeFactors)
    (he : n.factorization q%2=1) (h3 : q%3=2) (h9 : q%9≠8)
    (he3 : n.factorization q%3≠0) (ha : padicValNat 2 n%2=0)
    (huniq : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hd : ∀ d : ℕ, d.Prime → d∣n.factorization q → d%3=2 →
      ∃ r∈S, r≠q ∧ r%3=2 ∧ r∣1+q^d)
    (hF : ∃ c, c.Prime ∧ c%3=2 ∧ c∣2^(padicValNat 2 n)+1 ∧ (c=q ∨ c∈S))
    (hpar : n.primeFactors.card%2=0 ↔ (1+q^n.factorization q)%9=3)
    (hs : ∀ r∈S, r%3=2 → r=q) :
    q%36=5 ∧ n.factorization q%6=1 ∧ n.primeFactors.card%2=1 ∧ q∣2^(padicValNat 2 n)+1 := by
  obtain ⟨c,hc,hc3,hcF,hcor⟩ := hF
  have hcq := hcor.elim id (fun h => hs c h hc3)
  subst c
  have q2 : q≠2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1.q_ne_two ha he
  obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero ha
  have hpow : q ∣ (2^m)^(2^1)+1 := by simpa only [←pow_mul, pow_one, Nat.mul_comm m 2,←hm] using hcF
  obtain ⟨u,hqform⟩ := Nat.pow_pow_add_primeFactors_one_lt hc q2 hpow
  have h4 : q%4=1 := by norm_num at hqform; omega
  have h9' := sparse_local_forcing hu hS hq he h3 h9 huniq hs h4
  have he6 : n.factorization q%6=1 := by
    by_contra hbad
    obtain ⟨d,hd',hde,hd3⟩ := exists_prime_mod3 (n.factorization q) (by omega)
    obtain ⟨r,hr,hrq,hr3,_⟩ := hd d hd' hde hd3
    exact hrq (hs r hr hr3)
  have heq : n.factorization q=6*(n.factorization q/6)+1 := by omega
  have hqres : q^6 ≡ 1 [MOD 9] :=
    ((show q ≡ 5 [MOD 9] from h9').pow 6).trans (by decide)
  have qp : q^n.factorization q ≡ 5 [MOD 9] := by
    rw [heq,pow_succ,pow_mul]
    simpa using (hqres.pow (n.factorization q/6)).mul (show q ≡ 5 [MOD 9] from h9')
  change q^n.factorization q%9=5 at qp
  exact ⟨by omega,he6,by by_contra h; have := hpar.mp (by omega); omega,hcF⟩

end SparseFermat

namespace SparseFermat

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_of_dvd_two_mul cop2 dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1 (mem_S_of)

/-- An odd prime from any divisor of the exceptional exponent can exclude
that divisor, including divisors congruent to one modulo three. -/
theorem exclude_index {n q r d : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hq : q∈n.primeFactors)
    (he : n.factorization q%2=1)
    (huniq : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hs : ∀ r∈S, r%3=2 → r=q) (hr : r.Prime) (hr2 : r≠2) (hr3 : r%3=2)
    (hrq : r≠q) (hd : r∣q^d+1) : ¬ d∣n.factorization q := by
  rintro ⟨k,hk⟩
  have hodd : Odd (d*k) := hk ▸ Nat.odd_iff.mpr he
  have hf : q^d+1 ∣ 1+q^n.factorization q := by
    rw [hk,pow_mul]
    simpa [Nat.add_comm] using Odd.nat_add_dvd_pow_add_pow (q^d) 1 (Nat.odd_mul.mp hodd).2
  have hrn := dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src hu hq (hd.trans hf))
  exact hrq (hs r (mem_S_of hu hS huniq hr hr2 hr3 hrq hrn) hr3)

theorem sparse_small_layers {n q : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hq : q∈n.primeFactors)
    (he : n.factorization q%2=1)
    (huniq : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=1 → p=q)
    (hc : ∀ c, c.Prime → c%3=2 → c∣2^(padicValNat 2 n)+1 → c=q ∨ c∈S)
    (hs : ∀ r∈S, r%3=2 → r=q) :
    (padicValNat 2 n%4=2 → q=5 ∧ ¬7∣n.factorization q ∧ ¬19∣n.factorization q) ∧
    (padicValNat 2 n%16=8 → q=257 ∧ ¬13∣n.factorization q ∧ ¬19∣n.factorization q) := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  constructor
  · intro h2
    have h5 : q∣5 := (sparse_layer (q:=q) (t:=1) hc hs (by decide) h2).1
    have eq := (Nat.prime_dvd_prime_iff_eq hqp (by decide : Nat.Prime 5)).mp h5
    subst q
    exact ⟨rfl,exclude_index hu hS hq he huniq hs (r:=29) (by norm_num) (by decide)
      (by decide) (by decide) (by decide),exclude_index hu hS hq he huniq hs (r:=761)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)⟩
  · intro h8
    have h257 : q∣257 := (sparse_layer (q:=q) (t:=3) hc hs (by decide) h8).1
    have eq := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num : Nat.Prime 257)).mp h257
    subst q
    exact ⟨rfl,exclude_index hu hS hq he huniq hs (r:=57773) (by norm_num) (by decide)
      (by decide) (by decide) (by decide),exclude_index hu hS hq he huniq hs (r:=191)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)⟩

end SparseFermat

#print axioms SparseFermat.sparse_profile
#print axioms BadSeed.singleton_seed
