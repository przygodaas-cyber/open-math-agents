import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import OMAReductions.R_Erdos101_erdos_101_R1
import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace MarkedCore
open scoped Classical

/-- All original incidences of a retained edge survive. Maximizing retained edge count
plus the weights of deleted vertices gives an induced core at the stated deletion cost. -/
theorem weighted_induced_core {α β : Type*} (S : Finset α) (A : Finset β)
    (r : α → β → Prop) (w : α → ℝ) :
    ∃ (T : Finset α) (B : Finset β), T ⊆ S ∧ B ⊆ A ∧
      (∀ b ∈ A, b ∈ B ↔ ∀ x ∈ S, r x b → x ∈ T) ∧
      (A.card : ℝ) ≤ B.card + ∑ x ∈ S \ T, w x ∧
      (∀ W ⊆ T, (∑ x ∈ W, w x) ≤ (B.filter (fun b => ∃ x ∈ W, r x b)).card) ∧
      (T = S ∨ (A.card : ℝ) < B.card + ∑ x ∈ S \ T, w x) := by
  classical
  let E (T : Finset α) := A.filter (fun b => ∀ x ∈ S, r x b → x ∈ T)
  let score (T : Finset α) : ℝ := (E T).card + ∑ x ∈ S \ T, w x
  have hs : S ∈ S.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  obtain ⟨T₀, hT₀, hmax₀⟩ := Finset.exists_max_image S.powerset score ⟨S, hs⟩
  obtain ⟨T, hT, hmax, hprefer⟩ : ∃ T ∈ S.powerset,
      (∀ X ∈ S.powerset, score X ≤ score T) ∧ (T = S ∨ score S < score T) := by
    by_cases h : score S < score T₀
    · exact ⟨T₀, hT₀, hmax₀, Or.inr h⟩
    · exact ⟨S, hs, fun X hX => (hmax₀ X hX).trans (le_of_not_gt h), Or.inl rfl⟩
  have hES : E S = A := Finset.filter_true_of_mem (by intro b _ x hx _; exact hx)
  have hTS := Finset.mem_powerset.mp hT
  refine ⟨T, E T, hTS, Finset.filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · intro b hb
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hb,h⟩⟩
  · simpa only [score, hES, Finset.sdiff_self, Finset.sum_empty, add_zero] using hmax S hs
  · intro W hWT
    let hits (b : β) := ∃ x ∈ W, r x b
    have hE : E (T \ W) = (E T).filter (fun b => ¬hits b) := by
      ext b
      simp only [E,Finset.mem_filter]
      constructor
      · rintro ⟨hb,hkeep⟩
        refine ⟨⟨hb,fun x hx hxb => (Finset.mem_sdiff.mp (hkeep x hx hxb)).1⟩,?_⟩
        rintro ⟨x,hx,hxb⟩
        exact (Finset.mem_sdiff.mp (hkeep x (hTS (hWT hx)) hxb)).2 hx
      · rintro ⟨⟨hb,hkeep⟩,hout⟩
        exact ⟨hb,fun x hx hxb => Finset.mem_sdiff.mpr
          ⟨hkeep x hx hxb,fun hxW => hout ⟨x,hxW,hxb⟩⟩⟩
    have hrem : S \ (T \ W) = (S \ T) ∪ W := by
      ext x
      simp only [Finset.mem_sdiff,Finset.mem_union]
      by_cases hx : x ∈ W
      · simp [hx,hTS (hWT hx)]
      · simp [hx]
    have hdis : Disjoint (S \ T) W := Finset.disjoint_left.mpr
      (fun _ hx hw => (Finset.mem_sdiff.mp hx).2 (hWT hw))
    have hdrop := hmax (T \ W)
      (Finset.mem_powerset.mpr ((Finset.sdiff_subset).trans hTS))
    simp only [score, hE, hrem, Finset.sum_union hdis] at hdrop
    have hsplit := Finset.card_filter_add_card_filter_not (s := E T) (p := hits)
    have hsplit' : (((E T).filter hits).card : ℝ) +
        ((E T).filter fun b => ¬hits b).card = (E T).card := by exact_mod_cast hsplit
    change (∑ x ∈ W, w x) ≤ ((E T).filter hits).card
    linarith
  · simpa only [score, hES, Finset.sdiff_self, Finset.sum_empty, add_zero] using hprefer

end MarkedCore

namespace MarkedCore
open EuclideanGeometry MvPolynomial
open scoped Classical

/-- The induced family retains all four original incidences, including the three marks. -/
theorem retain_four {S U T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hTS : T ⊆ S) (hUS : U ⊆ S) (hr : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hmark : 3 ≤ (U.filter (fun p => p ∈ L)).card)
    (hkeep : ∀ x ∈ S, x ∈ L → x ∈ T) :
    L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ 3 ≤ ((U ∩ T).filter (fun p => p ∈ L)).card := by
  obtain ⟨⟨a,ha,b,hb,hab,heq⟩,hc⟩ := hr
  have hI : (L : Set ℝ²) ∩ T = (L : Set ℝ²) ∩ S := by
    ext x
    exact ⟨fun h => ⟨h.1,hTS h.2⟩,fun h => ⟨h.1,hkeep x h.2 h.1⟩⟩
  refine ⟨⟨⟨a,hkeep a ha (heq ▸ left_mem_affineSpan_pair ℝ a b),
    b,hkeep b hb (heq ▸ right_mem_affineSpan_pair ℝ a b),hab,heq⟩,hI ▸ hc⟩,?_⟩
  apply hmark.trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨hxU,hxL⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxU,hkeep x (hUS hxU) hxL⟩,hxL⟩

/-- Full marked four-line hypotheses survive the restriction. The new density is
at least the original density, and every set of surviving points expands to many lines. -/
theorem regular_core {S U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {δ : ℝ} (_hδ : 0 < δ) (hn : S.Nonempty) (hUS : U ⊆ S)
    (hcap : NonCollinearFor 5 (S : Set ℝ²)) (hd : δ*(S.card : ℝ)^2 ≤ A.card)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      3 ≤ (U.filter (fun p => p ∈ L)).card) :
    ∃ (T : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)), T ⊆ S ∧ B ⊆ A ∧
      1 + 12 * δ * S.card ≤ T.card ∧ NonCollinearFor 5 (T : Set ℝ²) ∧
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        3 ≤ ((U ∩ T).filter (fun p => p ∈ L)).card) ∧
      δ*S.card*T.card ≤ B.card ∧
      ∀ W ⊆ T, δ*S.card*W.card ≤ (B.filter (fun L => ∃ p ∈ W, p ∈ L)).card := by
  classical
  obtain ⟨T,B,hTS,hBA,hretain,hcost,hexpand,hprefer⟩ :=
    weighted_induced_core S A (fun p L => p ∈ L) (fun _ => δ*S.card)
  have hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        3 ≤ ((U ∩ T).filter (fun p => p ∈ L)).card := fun L hL =>
    retain_four hTS hUS (hA L (hBA hL)).1 (hA L (hBA hL)).2 ((hretain L (hBA hL)).mp hL)
  have hpair := OMA.R_Erdos101_erdos_101_R1.pair_bound (fun L hL => (hB L hL).1)
  simp only [Finset.sum_const, nsmul_eq_mul] at hcost hprefer hexpand
  have htpos : 0 < T.card := by
    by_contra! h
    have hzero : T.card = 0 := by omega
    have hbzero : B.card = 0 := by
      have hp : 12 * B.card ≤ 0 := by simpa only [hzero, Nat.zero_mul] using hpair
      omega
    rcases hprefer with hEq | hlt
    · subst T
      have := Finset.card_pos.mpr hn
      omega
    · have hTe := Finset.card_eq_zero.mp hzero
      have hBe := Finset.card_eq_zero.mp hbzero
      subst T
      subst B
      simp only [Finset.card_empty, Nat.cast_zero, zero_add, Finset.sdiff_empty] at hlt
      nlinarith
  have htR : 0 < (T.card : ℝ) := by exact_mod_cast htpos
  have hb : δ*S.card*T.card ≤ B.card := by
    have he := hexpand T (Finset.Subset.refl _)
    have hle : (((B.filter (fun L => ∃ x ∈ T, x ∈ L)).card) : ℝ) ≤ B.card := by
      exact_mod_cast Finset.card_filter_le B _
    exact (mul_comm (δ * S.card) (T.card : ℝ)) ▸ he.trans hle
  have hpR : 12 * (B.card : ℝ) ≤ (T.card : ℝ) * (T.card - 1) := by
    have hp : 12 * (B.card : ℝ) ≤ (T.card : ℝ) * ((T.card - 1 : ℕ) : ℝ) := by exact_mod_cast hpair
    simpa only [Nat.cast_sub (show 1 ≤ T.card by omega), Nat.cast_one] using hp
  refine ⟨T,B,hTS,hBA,?_,NonCollinearFor.subset (Finset.coe_subset.mpr hTS) hcap,hB,hb,?_⟩
  · apply le_of_mul_le_mul_right _ htR
    nlinarith [show 12 * (δ * S.card * T.card) ≤ 12 * B.card from by linarith]
  · intro W hW
    simpa only [mul_comm (W.card : ℝ)] using hexpand W hW

end MarkedCore

#print axioms MarkedCore.regular_core

namespace MarkedCore
open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Marked curve capture restricted to families whose point-to-line incidence
relation has linear expansion on every subset. -/
def ExpandingCapture : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S U : Finset ℝ², N ≤ S.card → U ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ*(S.card : ℝ)^2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        3 ≤ (U.filter (fun p => p ∈ L)).card) →
      (∀ W ⊆ S, δ*S.card*W.card ≤ (A.filter (fun L => ∃ p ∈ W, p ∈ L)).card) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c*S.card ≤ (U.filter (fun p => eval (fun i => p i) F = 0)).card

theorem capture_iff_expanding : OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 ↔ ExpandingCapture := by
  classical
  constructor
  · intro h δ hδ
    obtain ⟨d,c,hc,N,hh⟩ := h δ hδ
    exact ⟨d,c,hc,N,fun S U hN hU hS A hD hA _ => hh S U hN hU hS A hD hA⟩
  · intro h δ hδ
    obtain ⟨d,c,hc,N,hh⟩ := h δ hδ
    have htwelve : 0 < 12*δ := by positivity
    obtain ⟨M,hM⟩ := exists_nat_gt ((N:ℝ)/(12*δ))
    have hM' : (N:ℝ) < M * (12*δ) := (div_lt_iff₀ htwelve).mp hM
    refine ⟨d,c*(12*δ),mul_pos hc htwelve,max M 1,?_⟩
    intro S U hN hU hS A hD hA
    have hpos := (le_max_right M 1).trans hN
    obtain ⟨T,B,hTS,_,hsize,hcap,hBA,hcard,hexp⟩ :=
      regular_core hδ (Finset.card_pos.mp (by omega)) hU hS hD hA
    have hMS : (M : ℝ) ≤ S.card := by exact_mod_cast ((le_max_left M 1).trans hN)
    have hnT : N ≤ T.card := by
      have hmul := mul_le_mul_of_nonneg_right hMS htwelve.le
      have : (N:ℝ) ≤ T.card := by linarith
      exact_mod_cast this
    have hcardTS : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hTS
    have hmul : δ*T.card ≤ δ*S.card := mul_le_mul_of_nonneg_left hcardTS hδ.le
    have hBD : δ*(T.card:ℝ)^2 ≤ B.card := by
      have hb := mul_le_mul_of_nonneg_right hmul (show (0:ℝ) ≤ T.card by positivity)
      nlinarith
    obtain ⟨F,hF,hdeg,hFcard⟩ := hh T (U ∩ T) hnT Finset.inter_subset_right hcap B hBD hBA
      (fun W hW => (mul_le_mul_of_nonneg_right hmul (show (0:ℝ) ≤ W.card by positivity)).trans (hexp W hW))
    have hsub : ((U ∩ T).filter (fun p => eval (fun i => p i) F = 0)) ⊆
        (U.filter (fun p => eval (fun i => p i) F = 0)) :=
      Finset.filter_subset_filter _ Finset.inter_subset_left
    have hf' := hFcard.trans (show (((U ∩ T).filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) ≤
        (U.filter (fun p => eval (fun i => p i) F = 0)).card by exact_mod_cast Finset.card_le_card hsub)
    refine ⟨F,hF,hdeg,?_⟩
    have hmul := mul_le_mul_of_nonneg_left hsize hc.le
    nlinarith

end MarkedCore

#print axioms MarkedCore.capture_iff_expanding

namespace MarkedCore
open scoped Classical

/-- A finite expansion bound gives each retained point its own list of k incident lines.
No line in any list can be used by a second point, or twice by the same point. -/
theorem distinct_incident_assignments {α β : Type*} (T : Finset α) (B : Finset β)
    (inc : α → β → Prop) (k : ℕ)
    (expand : ∀ W ⊆ T, k * W.card ≤ (B.filter (fun b => ∃ p ∈ W, inc p b)).card) :
    ∃ f : (↥T × Fin k) → β, Function.Injective f ∧ ∀ i, f i ∈ B ∧ inc i.1.val (f i) := by
  classical
  let candidates (i : ↥T × Fin k) := B.filter (inc i.1.val)
  have hall : ∀ C : Finset (↥T × Fin k), C.card ≤ (C.biUnion candidates).card := by
    intro C
    let W := C.image (fun i => i.1.val)
    have hWT : W ⊆ T := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact i.1.property
    let pair (i : ↥T × Fin k) : α × Fin k := (i.1.val, i.2)
    have hpair : Function.Injective pair := by
      intro i j eq
      exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (fun d : α × Fin k => d.2) eq)
    have hC : C.image pair ⊆ W ×ˢ (Finset.univ : Finset (Fin k)) := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi, Finset.mem_univ _⟩
    have hsize := Finset.card_le_card hC
    rw [Finset.card_image_of_injective _ hpair, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, Nat.mul_comm] at hsize
    apply hsize.trans ((expand W hWT).trans (Finset.card_le_card ?_))
    intro b hb
    obtain ⟨hbB, p, hp, hpb⟩ := Finset.mem_filter.mp hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hbB,hpb⟩⟩
  obtain ⟨f, hf, hr⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' candidates).mp hall
  exact ⟨f, hf, fun i => Finset.mem_filter.mp (hr i)⟩

end MarkedCore
#print axioms MarkedCore.distinct_incident_assignments

namespace MarkedCore
open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Each point has k distinct assigned lines and all assignments are globally disjoint. -/
def HasAssignedFans (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ) : Prop :=
  ∃ f : (↥S × Fin k) → AffineSubspace ℝ ℝ²,
    Function.Injective f ∧ ∀ i, f i ∈ A ∧ i.1.val ∈ f i

theorem fans_of_expansion {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} {d : ℝ}
    (hd : 0 ≤ d) (h : ∀ W ⊆ S, d*W.card ≤ (A.filter (fun L => ∃ p ∈ W, p ∈ L)).card) :
    HasAssignedFans S A ⌊d⌋₊ := by
  unfold HasAssignedFans
  apply distinct_incident_assignments S A (fun p L => p ∈ L) ⌊d⌋₊
  intro W hW
  have hk := mul_le_mul_of_nonneg_right (Nat.floor_le hd) (show (0 : ℝ) ≤ W.card by positivity)
  exact_mod_cast hk.trans (h W hW)

/-- The assigned event problem restricted to point sets with globally disjoint fans. -/
def FanCapture : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S U : Finset ℝ², N ≤ S.card → U ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ*(S.card : ℝ)^2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        3 ≤ (U.filter (fun p => p ∈ L)).card) →
      HasAssignedFans S A ⌊δ*S.card⌋₊ →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c*S.card ≤ (U.filter (fun p => eval (fun i => p i) F = 0)).card

theorem capture_iff_assigned_fans : OMA.R_Erdos101_erdos_101_R1_H1_R1.H1 ↔ FanCapture := by
  constructor
  · intro h δ hδ
    obtain ⟨d,c,hc,N,hh⟩ := h δ hδ
    exact ⟨d,c,hc,N,fun S U hN hU hS A hD hA _ => hh S U hN hU hS A hD hA⟩
  · intro hf
    apply capture_iff_expanding.mpr
    intro δ hδ
    obtain ⟨d,c,hc,N,hh⟩ := hf δ hδ
    refine ⟨d,c,hc,N,?_⟩
    intro S U hN hU hS A hD hA hexp
    exact hh S U hN hU hS A hD hA (fans_of_expansion (by positivity) hexp)

end MarkedCore
#print axioms MarkedCore.capture_iff_assigned_fans
