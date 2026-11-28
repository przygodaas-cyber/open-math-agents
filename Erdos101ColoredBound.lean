import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import FormalConjectures.ErdosProblems.«101»

namespace RetainedPacking

open Finset
open scoped BigOperators

/-- Ordered pairs used by different lines are disjoint whenever two points determine a line. -/
theorem pack {P L : Type*} [DecidableEq P] (X : Finset P) (lines : Finset L)
    (pts : L → Finset P) (inside : ∀ l ∈ lines, pts l ⊆ X)
    (unique : ∀ l ∈ lines, ∀ k ∈ lines, ∀ p ∈ pts l, ∀ q ∈ pts l,
        p ≠ q → p ∈ pts k → q ∈ pts k → l = k) :
    (∑ l ∈ lines, (pts l).card * ((pts l).card - 1)) ≤ X.card * (X.card - 1) := by
  classical
  let pairs (l : L) := (pts l).offDiag
  have disj : (lines : Set L).PairwiseDisjoint pairs := by
    intro l hl k hk ne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have h := Finset.mem_offDiag.mp ha
    have h' := Finset.mem_offDiag.mp hb
    exact ne (unique l hl k hk a.1 h.1 a.2 h.2.1 h.2.2 h'.1 h'.2.1)
  have covered : lines.biUnion pairs ⊆ X.offDiag := by
    intro x hx
    obtain ⟨l, hl, hp⟩ := Finset.mem_biUnion.mp hx
    exact Finset.offDiag_mono (inside l hl) hp
  have cnt (Y : Finset P) : Y.offDiag.card = Y.card * (Y.card - 1) := by
    rw [Finset.offDiag_card,Nat.mul_sub,Nat.mul_one]
  calc ∑ l ∈ lines, (pts l).card * ((pts l).card - 1)
      = ∑ l ∈ lines, (pairs l).card := Finset.sum_congr rfl (fun l _ => (cnt _).symm)
    _ = (lines.biUnion pairs).card := (Finset.card_biUnion disj).symm
    _ ≤ X.offDiag.card := Finset.card_le_card covered
    _ = _ := cnt _

/-- A triple costs six ordered pairs; a surviving quadruple costs a further six.
Melchior supplies two more per surviving quadruple, plus six from the ordinary lines. -/
theorem retained_budget {P L : Type*} [DecidableEq P] [DecidableEq L]
    (X : Finset P) (A O F : Finset L) (pts : L → Finset P) (sub : F ⊆ A)
    (disj : Disjoint A O)
    (ordinary : ∀ l ∈ O, (pts l).card = 2)
    (marked : ∀ l ∈ A, (pts l).card = if l ∈ F then 4 else 3)
    (inside : ∀ l ∈ A ∪ O, pts l ⊆ X)
    (unique : ∀ l ∈ A ∪ O, ∀ k ∈ A ∪ O, ∀ p ∈ pts l, ∀ q ∈ pts l,
        p ≠ q → p ∈ pts k → q ∈ pts k → l = k)
    (melchior : F.card + 3 ≤ O.card) :
    6*A.card + 8*F.card + 6 ≤ X.card*(X.card-1) := by
  classical
  let cost (l : L) := (pts l).card * ((pts l).card-1)
  have hF : ∑ l ∈ F, cost l = F.card*12 := by
    calc _ = ∑ _l ∈ F, 12 := Finset.sum_congr rfl (fun l hl => by simp [cost, marked l (sub hl),hl])
         _ = _ := by simp
  have hrest : ∑ l ∈ A \ F, cost l = (A \ F).card*6 := by
    calc _ = ∑ _l ∈ A \ F, 6 := Finset.sum_congr rfl (fun l hl => by
           obtain ⟨hlA, hlF⟩ := Finset.mem_sdiff.mp hl
           simp [cost,marked l hlA,hlF])
         _ = _ := by simp
  have hO : ∑ l ∈ O, cost l = O.card*2 := by
    calc _ = ∑ _l ∈ O, 2 := Finset.sum_congr rfl (fun l hl => by simp [cost, ordinary _ hl])
         _ = _ := by simp
  have hp := pack X (A ∪ O) pts inside unique
  change ∑ l ∈ A ∪ O, cost l ≤ _ at hp
  rw [Finset.sum_union disj, ← Finset.sum_sdiff sub, hrest, hF, hO] at hp
  have hc := Finset.card_sdiff_add_card_eq_card sub
  omega

end RetainedPacking
#print axioms RetainedPacking.retained_budget

namespace RetainedPacking

open Finset
open scoped BigOperators

/-- A line with three first-colour points and one marked second-colour point
uses three distinct pairs in the Cartesian product of the two colours. -/
theorem cross_pack {P L : Type*} [DecidableEq P] [DecidableEq L] (V R : Finset P)
    (A : Finset L) (first : L → Finset P) (fourth : L → P)
    (inside : ∀ l ∈ A, first l ⊆ V) (outside : ∀ l ∈ A, fourth l ∈ R)
    (size : ∀ l ∈ A, (first l).card = 3)
    (unique : ∀ l ∈ A, ∀ k ∈ A, ∀ p ∈ first l, p ∈ first k → fourth l = fourth k → l = k) :
    3*A.card ≤ V.card*R.card := by
  classical
  let pairs (l : L) := (first l) ×ˢ {fourth l}
  have disj : (A : Set L).PairwiseDisjoint pairs := by
    intro l hl k hk ne
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨hal, hal'⟩ := Finset.mem_product.mp ha
    obtain ⟨hak, hak'⟩ := Finset.mem_product.mp hb
    exact ne (unique l hl k hk a.1 hal hak ((Finset.mem_singleton.mp hal').symm.trans (Finset.mem_singleton.mp hak')))
  have covered : A.biUnion pairs ⊆ V ×ˢ R := by
    intro x hx
    obtain ⟨l, hl, hp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨inside l hl ha, (Finset.mem_singleton.mp hb) ▸ outside l hl⟩
  calc
    3*A.card = ∑ _l ∈ A, 3 := by simp [Nat.mul_comm]
    _ = ∑ l ∈ A, (pairs l).card :=
      Finset.sum_congr rfl (fun l hl => by simp [pairs,size l hl])
    _ = (A.biUnion pairs).card := (Finset.card_biUnion disj).symm
    _ ≤ (V ×ˢ R).card := Finset.card_le_card covered
    _ = V.card * R.card := Finset.card_product _ _

end RetainedPacking

#print axioms RetainedPacking.cross_pack

namespace ColoredMelchior

open Finset
open scoped BigOperators

/-- Multilinear averaging on the Boolean cube. A linear statistic of a sampled set
has coefficient p, and its ordered distinct pairs have coefficient p². -/
theorem thin_pairs {α : Type*} [DecidableEq α] (R : Finset α)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (c : ℝ) (b : α → ℝ) (k : ℝ)
    (h : ∀ T ⊆ R, 0 ≤ c + (∑ x ∈ T, b x) +
      k * (T.card : ℝ) * ((T.card : ℝ) - 1)) :
    0 ≤ c + p * (∑ x ∈ R, b x) + p^2 * k * (R.card : ℝ) * ((R.card : ℝ) - 1) := by
  induction R using Finset.induction_on generalizing c b with
  | empty => simpa using h ∅ (by simp)
  | @insert x R hx ih =>
    have hh (T : Finset α) (hTR : T ⊆ R) :
        0 ≤ (c + p * b x) + (∑ y ∈ T, (b y + 2*p*k)) +
          k * (T.card : ℝ) * ((T.card : ℝ)-1) := by
      have hn : x ∉ T := fun hxt => hx (hTR hxt)
      have h₀ := h T (hTR.trans (Finset.subset_insert x R))
      have h₁ := h (insert x T) (Finset.insert_subset_insert x hTR)
      rw [Finset.sum_insert hn, Finset.card_insert_of_notMem hn, Nat.cast_add_one] at h₁
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at *
      nlinarith only [mul_nonneg (sub_nonneg.mpr hp') h₀, mul_nonneg hp h₁]
    have hsmall := ih (c+p*b x) (fun y => b y + 2*p*k) hh
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsmall
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Nat.cast_add_one]
    nlinarith only [hsmall]

/-- The two-colour form of the sampling estimate. The hypothesis is the finite
Melchior pair budget for each configuration consisting of the v marked points
and an arbitrary subset T of fourth points. The weight of a fourth point counts
the specified lines it completes. -/
theorem sampled_budget {α : Type*} [DecidableEq α] (R : Finset α) (v w : ℝ)
    (weights : α → ℝ) (total : ∑ x ∈ R, weights x = w)
    (h : ∀ T ⊆ R, 6*w + 8*(∑ x ∈ T, weights x) + 6 ≤
      (v + (T.card : ℝ)) * (v + (T.card : ℝ) - 1)) :
    192*w ≤ (4*v + 3*(R.card : ℝ))^2 - 16*v - 9*(R.card : ℝ) - 96 := by
  have hT (T : Finset α) (hTR : T ⊆ R) :
      0 ≤ (v*(v-1)-6*w-6) + (∑ x ∈ T, (2*v - 8*weights x)) +
        (1:ℝ)*(T.card : ℝ)*((T.card : ℝ)-1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    nlinarith only [h T hTR]
  have havg := thin_pairs R (3/4) (by norm_num) (by norm_num)
    (v*(v-1)-6*w-6) (fun x => 2*v - 8 * weights x) 1 hT
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, total] at havg
  nlinarith only [havg]

/-- Combining the sampled and bichromatic pair budgets gives a strict density
ceiling 12/169. Its limiting proportions are v:r=9:4. -/
theorem density {v r w : ℝ} (hv : 0 < v) (hr : 0 ≤ r)
    (hpair : 3*w ≤ v*r)
    (hthin : 192*w ≤ (4*v+3*r)^2 - 16*v - 9*r) :
    169*w < 12*(v+r)^2 := by
  by_cases hc : 4*v ≤ 9*r
  · have hprod : 0 ≤ (9*r-4*v) * (48*(v+r) + 13*(4*v+3*r)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hprod, hthin, hv, hr]
  · have hprod : 0 < (4*v-9*r)*(9*v-4*r) := mul_pos (by linarith) (by linarith)
    nlinarith only [hprod,hpair]

end ColoredMelchior
#print axioms ColoredMelchior.thin_pairs
#print axioms ColoredMelchior.sampled_budget
#print axioms ColoredMelchior.density

namespace ColoredMelchior

open scoped BigOperators

/-- If the fourth point of each line is recorded, summing its fiber sizes gives
the exact number of retained lines for every subset of possible fourth points. -/
theorem sampled_line_budget {P L : Type*} [DecidableEq P]
    (R : Finset P) (A : Finset L) (fourth : L → P)
    (fourth_mem : ∀ l ∈ A, fourth l ∈ R) (v : ℕ) (hv : 1 ≤ v)
    (h : ∀ T ⊆ R, 6*A.card + 8*(A.filter (fun l => fourth l ∈ T)).card + 6 ≤
      (v + T.card) * (v + T.card - 1)) :
    192*A.card + 16*v + 9*R.card + 96 ≤ (4*v+3*R.card)^2 := by
  let weight (p : P) : ℝ := (A.filter (fun l => fourth l = p)).card
  have fibers (T : Finset P) :
      ∑ p ∈ T, weight p = ((A.filter (fun l => fourth l ∈ T)).card : ℝ) := by
    unfold weight
    exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter A T fourth
  have total : ∑ p ∈ R, weight p = (A.card : ℝ) := by
    rw [fibers, Finset.filter_true_of_mem fourth_mem]
  have retained (T : Finset P) (hT : T ⊆ R) :
      6*(A.card : ℝ) + 8*(∑ p ∈ T, weight p) + 6 ≤
      ((v : ℝ) + T.card) * ((v : ℝ) + T.card - 1) := by
    rw [fibers]
    have hone : 1 ≤ v + T.card := by omega
    have hh := h T hT
    have hreal := (Nat.cast_le (α := ℝ)).mpr hh
    push_cast [Nat.cast_sub hone] at hreal
    exact hreal
  have hs := sampled_budget R (v : ℝ) (A.card : ℝ) weight total retained
  exact_mod_cast (show 192*(A.card : ℝ) + 16*(v : ℝ) + 9*(R.card : ℝ) + 96 ≤
    (4*(v : ℝ)+3*(R.card : ℝ))^2 from by linarith only [hs])

end ColoredMelchior

#print axioms ColoredMelchior.sampled_line_budget

namespace ColoredMelchior

/-- Integer color sizes give a linear gain over the asymptotic 12/169 bound. -/
theorem finite_density {v r a : ℕ} (hv : 5 ≤ v) (hpair : 3*a ≤ v*r)
    (hthin : 192*a + 16*v + 9*r + 96 ≤ (4*v+3*r)^2) :
    2704*a + 155*(v+r) + 192 ≤ 192*(v+r)^2 := by
  let n : ℤ := (v : ℤ) + r
  let x : ℤ := 4*(v : ℤ) - 9*r
  have hvi : (5 : ℤ) ≤ v := by exact_mod_cast hv
  have hri : (0 : ℤ) ≤ r := by positivity
  have hni : (5 : ℤ) ≤ n := by dsimp [n]; linarith
  have hp : 3*(a : ℤ) ≤ v*(r : ℤ) := by exact_mod_cast hpair
  have ht : 192*(a : ℤ) + 16*v + 9*r + 96 ≤ (4*v+3*(r : ℤ))^2 := by exact_mod_cast hthin
  have ht' : 32448*(a : ℤ) ≤ (48*n+x)^2 - 2340*n - 91*x - 16224 := by
    dsimp [n,x]
    nlinarith only [ht]
  have hp' : 507*(a : ℤ) ≤ 36*n^2 - 5*n*x - x^2 := by
    dsimp [n,x]
    nlinarith only [hp]
  suffices 2704*(a : ℤ) + 155*n + 192 ≤ 192*n^2 by
    dsimp [n] at this
    exact_mod_cast this
  by_cases hx : x ≤ 5
  · have hx' : 0 ≤ 96*n+x-86 := by dsimp [n,x]; linarith
    have bound := mul_nonneg (sub_nonneg.mpr hx) hx'
    nlinarith only [ht', bound]
  · have h6 : 6 ≤ x := by omega
    have hn' : 0 ≤ n := by omega
    have hx' : 0 ≤ x+6 := by omega
    have h12 := mul_nonneg (sub_nonneg.mpr h6) hx'
    have hnx := mul_nonneg hn' (sub_nonneg.mpr h6)
    nlinarith only [hp',h12,hnx,hni]

end ColoredMelchior

#print axioms ColoredMelchior.finite_density

namespace ColoredMelchior

open EuclideanGeometry
open scoped Classical

/-- The part of Melchior's real-plane inequality used here. -/
def PlaneMelchior : Prop :=
  ∀ X : Finset ℝ², ¬ Collinear ℝ (X : Set ℝ²) →
    (linesWithPointsFor 4 (X : Set ℝ²)).ncard + 3 ≤ (linesWithPointsFor 2 (X : Set ℝ²)).ncard

private lemma lines_finite (X : Finset ℝ²) (k : ℕ) :
    (linesWithPointsFor k (X : Set ℝ²)).Finite := by
  apply (X.finite_toSet.image2 (fun p q => line[ℝ, p, q]) X.finite_toSet).subset
  rintro L ⟨⟨p,hp,q,hq,_,he⟩,_⟩
  exact ⟨p,hp,q,hq,he⟩

private lemma points_eq (X : Finset ℝ²) (l : AffineSubspace ℝ ℝ²) :
    (X.filter (fun p => p ∈ l)).card = ((l : Set ℝ²) ∩ X).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [and_comm]

private lemma determined {X : Finset ℝ²} {k : ℕ} {l : AffineSubspace ℝ ℝ²}
    (hl : l ∈ linesWithPointsFor k (X : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ l) (hq : q ∈ l) (hne : p ≠ q) : line[ℝ, p, q] = l := by
  obtain ⟨⟨a,_,b,_,_,rfl⟩,_⟩ := hl
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Every specified line has exactly three points of V and one point of R.
Melchior is the only unproved geometric input in this bound. -/
theorem plane_bound (melchior : PlaneMelchior) (V R : Finset ℝ²) (disj : Disjoint V R)
    (hv : 5 ≤ V.card) (cap : NonCollinearFor 5 (↑(V ∪ R) : Set ℝ²))
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hline : ∀ l ∈ A, l ∈ linesWithPointsFor 4 (↑(V ∪ R) : Set ℝ²))
    (hthree : ∀ l ∈ A, (V.filter (fun p => p ∈ l)).card = 3) :
    2704*A.card + 155*(V.card+R.card) + 192 ≤ 192*(V.card+R.card)^2 := by
  classical
  let first (l : AffineSubspace ℝ ℝ²) := V.filter (fun p => p ∈ l)
  have split (T : Finset ℝ²) (hT : T ⊆ R) (l : AffineSubspace ℝ ℝ²) :
      ((V ∪ T).filter (fun p => p ∈ l)).card =
      (first l).card + (T.filter (fun p => p ∈ l)).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact (disj.mono_right hT).mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  have hsingle (l) (hl : l ∈ A) : ∃ p, R.filter (fun p => p ∈ l) = {p} := by
    apply Finset.card_eq_one.mp
    have hc := (points_eq (V ∪ R) l).trans (hline l hl).2
    rw [split R (by rfl), show (first l).card = 3 from hthree l hl] at hc
    omega
  let f (l : AffineSubspace ℝ ℝ²) := if hl : l ∈ A then (hsingle l hl).choose else 0
  have hsing (l) (hl : l ∈ A) : R.filter (fun p => p ∈ l) = {f l} := by
    simpa [f,hl] using (hsingle l hl).choose_spec
  have hmem (l) (hl : l ∈ A) : f l ∈ R ∧ f l ∈ l := by
    apply Finset.mem_filter.mp
    rw [hsing l hl]
    simp
  have hon (l) (hl : l ∈ A) (p : ℝ²) (hr : p ∈ R) (hp : p ∈ l) : p = f l := by
    have h : p ∈ R.filter (fun p => p ∈ l) := Finset.mem_filter.mpr ⟨hr,hp⟩
    simpa [hsing l hl] using h
  have hp := RetainedPacking.cross_pack V R A first f (fun l _ => Finset.filter_subset ..)
    (fun l hl => (hmem l hl).1) hthree (by
      intro l hl k hk p hpl hpk eq
      have hne : p ≠ f l := fun he =>
        Finset.disjoint_left.mp disj (Finset.mem_filter.mp hpl).1 (he ▸ (hmem l hl).1)
      exact (determined (hline l hl) (Finset.mem_filter.mp hpl).2 (hmem l hl).2 hne).symm.trans
        (determined (hline k hk) (Finset.mem_filter.mp hpk).2 (eq ▸ (hmem k hk).2) hne))
  apply finite_density hv hp
  apply sampled_line_budget R A f (fun l hl => (hmem l hl).1) V.card (by omega)
  intro T hT
  let X := V ∪ T
  let F := A.filter (fun l => f l ∈ T)
  let O := (lines_finite X 2).toFinset
  let pts (l : AffineSubspace ℝ ℝ²) := X.filter (fun p => p ∈ l)
  have hF : F ⊆ A := Finset.filter_subset ..
  have hO (l) (hl : l ∈ O) : l ∈ linesWithPointsFor 2 (X : Set ℝ²) := by simpa [O] using hl
  have htwo (l) (hl : l ∈ O) : (pts l).card = 2 := (points_eq X l).trans (hO l hl).2
  have hmarked (l) (hl : l ∈ A) : (pts l).card = if l ∈ F then 4 else 3 := by
    change ((V ∪ T).filter (fun p => p ∈ l)).card = _
    rw [split T hT, show (first l).card = 3 from hthree l hl]
    by_cases hh : f l ∈ T
    · have eq : T.filter (fun p => p ∈ l) = {f l} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨ht,hp⟩ => hon l hl p (hT ht) hp, fun eq => eq ▸ ⟨hh,(hmem l hl).2⟩⟩
      simp [F,hl,hh,eq]
    · have eq : T.filter (fun p => p ∈ l) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨ht,hp⟩ := Finset.mem_filter.mp hp
        exact hh (hon l hl p (hT ht) hp ▸ ht)
      simp [F,hl,hh,eq]
  have hF4 : (↑F : Set (AffineSubspace ℝ ℝ²)) ⊆ linesWithPointsFor 4 (X : Set ℝ²) := by
    intro l hl
    have ha := hF hl
    have hfour := hline l ha
    obtain ⟨p,hp,q,hq,hne,hspan⟩ := hfour.1
    have keep (p : ℝ²) (hp : p ∈ V ∪ R) (hpl : p ∈ l) : p ∈ X := by
      rcases Finset.mem_union.mp hp with hv | hr
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ ((hon l ha p hr hpl) ▸ (Finset.mem_filter.mp hl).2)
    have pl : p ∈ l := hspan ▸ left_mem_affineSpan_pair ℝ p q
    have ql : q ∈ l := hspan ▸ right_mem_affineSpan_pair ℝ p q
    refine ⟨⟨p,keep p hp pl,q,keep q hq ql,hne,hspan⟩,(points_eq X l).symm.trans ?_⟩
    simpa [show l ∈ F from hl] using hmarked l ha
  obtain ⟨Y,hY,hcard⟩ := Finset.exists_subset_card_eq hv
  have noncol : ¬ Collinear ℝ (X : Set ℝ²) := by
    intro hc
    have hbig : (↑Y : Set ℝ²) ⊆ (↑(V ∪ R) : Set ℝ²) := hY.trans Finset.subset_union_left
    have hsmall : (↑Y : Set ℝ²) ⊆ (↑X : Set ℝ²) := hY.trans Finset.subset_union_left
    exact cap Y hbig Y.finite_toSet (by simpa) (hc.subset hsmall)
  have hmel : F.card + 3 ≤ O.card := by
    have hcf := Set.ncard_le_ncard hF4 (lines_finite X 4)
    have hmo := melchior X noncol
    rw [Set.ncard_coe_finset] at hcf
    rw [Set.ncard_eq_toFinset_card _ (lines_finite X 2)] at hmo
    exact (Nat.add_le_add_right hcf 3).trans hmo
  have hd : Disjoint A O := by
    apply Finset.disjoint_left.mpr
    intro l ha ho
    have h1 := hmarked l ha
    have h2 := htwo l ho
    split at h1 <;> omega
  have hsp (l) (hl : l ∈ A ∪ O) {p q : ℝ²} (hp : p ∈ pts l) (hq : q ∈ pts l)
      (hne : p ≠ q) : line[ℝ, p, q] = l := by
    rcases Finset.mem_union.mp hl with ha | ho
    · exact determined (hline l ha) (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hne
    · exact determined (hO l ho) (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hne
  have h := RetainedPacking.retained_budget X A O F pts hF hd htwo hmarked
    (fun l _ => Finset.filter_subset ..) (fun l hl k hk _ hpl _ hql hn hpk hqk =>
      (hsp l hl hpl hql hn).symm.trans (hsp k hk hpk hqk hn)) hmel
  simpa only [X, Finset.card_union_of_disjoint (disj.mono_right hT)] using h

/-- The same finite estimate for all n≥5, allowing either color to be small. -/
theorem plane_bound_all (melchior : PlaneMelchior) (V R : Finset ℝ²) (disj : Disjoint V R)
    (hn : 5 ≤ V.card+R.card) (cap : NonCollinearFor 5 (↑(V ∪ R) : Set ℝ²))
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hline : ∀ l ∈ A, l ∈ linesWithPointsFor 4 (↑(V ∪ R) : Set ℝ²))
    (hthree : ∀ l ∈ A, (V.filter (fun p => p ∈ l)).card = 3) :
    2704*A.card + 155*(V.card+R.card) + 192 ≤ 192*(V.card+R.card)^2 := by
  classical
  by_cases hv : 5 ≤ V.card
  · exact plane_bound melchior V R disj hv cap A hline hthree
  have h1 : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro l hl k hk
    let s := V.filter (fun p => p ∈ l)
    let t := V.filter (fun p => p ∈ k)
    have hs : s.card = 3 := hthree l hl
    have ht : t.card = 3 := hthree k hk
    have hun : (s ∪ t).card ≤ V.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..))
    have hcnt := Finset.card_union_add_card_inter s t
    obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp (show 1 < (s ∩ t).card by omega)
    obtain ⟨hpl,hpk⟩ := Finset.mem_inter.mp hp
    obtain ⟨hql,hqk⟩ := Finset.mem_inter.mp hq
    exact (determined (hline l hl) (Finset.mem_filter.mp hpl).2 (Finset.mem_filter.mp hql).2 hne).symm.trans
      (determined (hline k hk) (Finset.mem_filter.mp hpk).2 (Finset.mem_filter.mp hqk).2 hne)
  let n : ℤ := (V.card : ℤ) + R.card
  have hn' : 5 ≤ n := by dsimp [n]; exact_mod_cast hn
  have ha' : (A.card : ℤ) ≤ 1 := by exact_mod_cast h1
  have hpos : 0 ≤ (n-5) * (192*n+805) := mul_nonneg (by omega) (by omega)
  have h : 2704*(A.card : ℤ)+155*n+192 ≤ 192*n^2 := by nlinarith only [hpos,ha']
  dsimp [n] at h
  exact_mod_cast h

end ColoredMelchior
#print axioms ColoredMelchior.plane_bound

#print axioms ColoredMelchior.plane_bound_all
