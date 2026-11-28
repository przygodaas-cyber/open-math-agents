import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace QuarticGrid
open Finset

/-- Equal-norm points in the first quadrant are ordered in opposite directions. -/
theorem reverse_y {x y u v : ℕ} (h : x^2+y^2 = u^2+v^2) (hx : x < u) : v < y := by
  by_contra! hy
  nlinarith [Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0),Nat.pow_le_pow_left hy 2]

/-- A fixed southeast displacement occurs at most once among first-quadrant chords of a circle. -/
theorem chord_unique {x y u v d k C : ℕ} (hd : 0 < d)
    (h₁ : x^2 + (y+k)^2 = C) (h₂ : (x+d)^2 + y^2 = C)
    (h₃ : u^2 + (v+k)^2 = C) (h₄ : (u+d)^2 + v^2 = C) :
    x = u ∧ y = v := by
  have eq : x*d + v*k = u*d + y*k := by nlinarith
  have hx : x = u := by
    rcases lt_trichotomy x u with hu|hu|hu
    · have hv := reverse_y (h₂.trans h₄.symm) (by omega)
      nlinarith [Nat.mul_lt_mul_of_pos_right hu hd,Nat.mul_le_mul_right k hv.le]
    · exact hu
    · have hv := reverse_y (h₄.trans h₂.symm) (by omega)
      nlinarith [Nat.mul_lt_mul_of_pos_right hu hd,Nat.mul_le_mul_right k hv.le]
  refine ⟨hx,?_⟩
  subst u
  have hy : y^2 = v^2 := by omega
  exact le_antisymm (by by_contra! h; have := Nat.pow_lt_pow_left h (by decide : 2≠0); omega)
    (by by_contra! h; have := Nat.pow_lt_pow_left h (by decide : 2≠0); omega)

/-- Number of first-quadrant lattice points on a radius-independent circle inside the M-square. -/
theorem circle_count (P : Finset (ℕ × ℕ)) (M C h : ℕ) (hh : 0<h)
    (hP : ∀ p ∈ P, p.1 ≤ M ∧ p.2 ≤ M ∧ p.1^2+p.2^2=C) :
    P.card ≤ (2*M/h+1) + h*h := by
  classical
  let b := fun p : ℕ × ℕ => (p.1+(M-p.2))/h
  let lo := fun p : ℕ × ℕ => ∃ q ∈ P, b q=b p ∧ q.1<p.1
  let A := P.filter (fun p => ¬lo p)
  let B := P.filter lo
  have ha : A.card ≤ 2*M/h+1 := by
    have hc : A.card ≤ (Finset.range (2*M/h+1)).card := by
      apply Finset.card_le_card_of_injOn b
      · intro p hp
        obtain ⟨hpP,_⟩ := Finset.mem_filter.mp hp
        obtain ⟨h₁,h₂,_⟩ := hP p hpP
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : p.1+(M-p.2) ≤ 2*M)))
      · intro p hp q hq eq
        obtain ⟨hpP,mp⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqP,mq⟩ := Finset.mem_filter.mp hq
        have hx : p.1=q.1 := by
          rcases lt_trichotomy p.1 q.1 with hx|hx|hx
          · exact False.elim (mq ⟨p,hpP,eq,hx⟩)
          · exact hx
          · exact False.elim (mp ⟨q,hqP,eq.symm,hx⟩)
        apply Prod.ext hx
        have hn := (hP p hpP).2.2.trans (hP q hqP).2.2.symm
        rw [hx] at hn
        have hy := Nat.add_left_cancel hn
        exact le_antisymm (by by_contra! ht; have := Nat.pow_lt_pow_left ht (by decide : 2≠0); omega)
          (by by_contra! ht; have := Nat.pow_lt_pow_left ht (by decide : 2≠0); omega)
    simpa using hc
  have findq (p) (hp : p ∈ B) : ∃ q ∈ P, b q=b p ∧ q.1<p.1 := (Finset.mem_filter.mp hp).2
  let prev := fun (p : ℕ×ℕ) => if hp : p ∈ B then (findq p hp).choose else p
  have pr (p) (hp : p ∈ B) : prev p ∈ P ∧ b (prev p)=b p ∧ (prev p).1<p.1 := by
    simpa [prev,hp] using (findq p hp).choose_spec
  let dx := fun p : ℕ×ℕ => p.1-(prev p).1
  let dy := fun p : ℕ×ℕ => (prev p).2-p.2
  have gaps (p) (hp : p ∈ B) :
      0<dx p ∧ (prev p).1 + dx p=p.1 ∧ p.2 + dy p=(prev p).2 ∧ dx p+dy p<h := by
    obtain ⟨hq,hb,hx⟩ := pr p hp
    obtain ⟨xp,yp,np⟩ := hP p (Finset.mem_filter.mp hp).1
    obtain ⟨xq,yq,nq⟩ := hP _ hq
    have hy := reverse_y (nq.trans np.symm) hx
    dsimp [b] at hb
    have ap := Nat.div_add_mod (p.1+(M-p.2)) h
    have aq := Nat.div_add_mod ((prev p).1+(M-(prev p).2)) h
    rw [hb] at aq
    have rp := Nat.mod_lt (p.1+(M-p.2)) hh
    dsimp [dx,dy]
    omega
  have hz : B.card ≤ (Finset.range h ×ˢ Finset.range h).card := by
    apply Finset.card_le_card_of_injOn (fun p => (dx p,dy p))
    · intro p hp
      have hg := (gaps p hp).2.2.2
      change (dx p,dy p) ∈ _
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by change dx p < h; omega),Finset.mem_range.mpr (by change dy p < h; omega)⟩
    · intro p hp q hq he
      have ed := congrArg Prod.fst he
      have ek := congrArg Prod.snd he
      change dx p = dx q at ed
      change dy p = dy q at ek
      obtain ⟨hd,p₁,p₂,_⟩ := gaps p hp
      obtain ⟨_,q₁,q₂,_⟩ := gaps q hq
      have e := chord_unique (x := (prev p).1) (y := p.2) (u := (prev q).1) (v := q.2) (k := dy p) (C := C) hd
        (by rw [p₂]; exact (hP _ (pr p hp).1).2.2)
        (by rw [p₁]; exact (hP p (Finset.mem_filter.mp hp).1).2.2)
        (by rw [ek,q₂]; exact (hP _ (pr q hq).1).2.2)
        (by rw [ed,q₁]; exact (hP q (Finset.mem_filter.mp hq).1).2.2)
      exact Prod.ext (by omega) e.2
  have hb : B.card ≤ h*h := by simpa using hz
  have hab := Finset.card_filter_add_card_filter_not (s := P) lo
  change B.card+A.card=P.card at hab
  omega

end QuarticGrid

namespace QuarticGrid
open Finset

@[ext] structure Four where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq

def Four.sorted (r : Four) (M : ℕ) : Prop := r.a < r.b ∧ r.b < r.c ∧ r.c < r.d ∧ r.d ≤ M
def Four.sum (r : Four) := r.a+r.b+r.c+r.d
def Four.moment (r : Four) := r.a^2+r.b^2+r.c^2+r.d^2

theorem four_count (T : Finset Four) (M S Q h : ℕ) (hh : 0<h)
    (ht : ∀ r ∈ T, r.sorted M ∧ r.sum = S ∧ r.moment = Q) :
    T.card ≤ (2*M+1)*(2*M/h+1+h*h) := by
  classical
  let f := fun r : Four => r.a+r.b
  let g := fun r : Four => (r.b-r.a,r.d-r.c)
  have mapf : ∀ r ∈ T, f r ∈ range (2*M+1) := by
    intro r hr
    have ⟨⟨ha,hb,hc,hd⟩,_,_⟩ := ht r hr
    exact mem_range.mpr (by dsimp [f]; omega)
  have hfiber (k) (_hk : k ∈ range (2*M+1)) :
      (T.filter (fun r => f r=k)).card ≤ 2*M/h+1+h*h := by
    let B := T.filter (fun r => f r=k)
    let P := B.image g
    have data (r) (hr : r ∈ B) : r.sorted M ∧ r.sum=S ∧ r.moment=Q ∧ r.a+r.b=k := by
      obtain ⟨hrT,he⟩ := mem_filter.mp hr
      exact ⟨(ht r hrT).1,(ht r hrT).2.1,(ht r hrT).2.2,he⟩
    have hcard : B.card ≤ P.card := by
      apply card_le_card_of_injOn g (fun r hr => mem_image_of_mem g hr)
      intro r hr t ht he
      obtain ⟨⟨r1,r2,r3,r4⟩,rS,_,rk⟩ := data r hr
      obtain ⟨⟨t1,t2,t3,t4⟩,tS,_,tk⟩ := data t ht
      have u : r.b-r.a=t.b-t.a := congrArg Prod.fst he
      have v : r.d-r.c=t.d-t.c := congrArg Prod.snd he
      dsimp [Four.sum] at rS tS
      apply Four.ext <;> omega
    have hnorm (r) (hr : r ∈ B) :
        (g r).1^2+(g r).2^2 + k^2+(S-k)^2 = 2*Q := by
      obtain ⟨⟨r1,r2,r3,_⟩,rS,rQ,rk⟩ := data r hr
      dsimp [Four.sum] at rS
      dsimp [Four.moment] at rQ
      have hcd : S-k = r.c+r.d := by omega
      have hu : r.b = r.a + (r.b-r.a) := by omega
      have hv : r.d = r.c + (r.d-r.c) := by omega
      rw [hcd, ←rk]
      dsimp [g]
      rw [←rQ]
      nlinarith only [congrArg (fun x : ℕ => x^2) hu, congrArg (fun x : ℕ => x^2) hv,
        congrArg (fun x : ℕ => r.a*x) hu, congrArg (fun x : ℕ => r.c*x) hv]
    have hP (p) (hp : p ∈ P) : p.1 ≤ M ∧ p.2 ≤ M ∧ p.1^2+p.2^2 = 2*Q-(k^2+(S-k)^2) := by
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      have ⟨⟨r1,r2,r3,r4⟩,_,_,_⟩ := data r hr
      have he := hnorm r hr
      refine ⟨?_,?_,by omega⟩ <;> dsimp [g] <;> omega
    exact hcard.trans (circle_count P M _ h hh hP)
  simpa [Nat.mul_comm (2*M/h+1+h*h) (2*M+1)] using
    (card_le_mul_card_image_of_maps_to mapf (2*M/h+1+h*h) hfiber)

/-- Vieta's first two power sums for the four roots of a monic quartic minus a line. -/
theorem four_root_moments (A B J K a b c d : ℝ)
    (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hroot : ∀ x ∈ [a,b,c,d], x^4 + A*x^3 + B*x^2 + J*x + K=0) :
    a+b+c+d = -A ∧ a^2+b^2+c^2+d^2 = A^2-2*B := by
  let g := fun x : ℝ => x^4 + A*x^3 + B*x^2 + J*x + K
  let h := fun x y : ℝ => x^3+x^2*y+x*y^2+y^3 + A*(x^2+x*y+y^2) + B*(x+y)+J
  let t := fun x y z : ℝ => x^2+y^2+z^2+x*y+y*z+x*z + A*(x+y+z)+B
  have hzero {x y} (hxy : x≠y) (hx : g x=0) (hy : g y=0) : h x y=0 := by
    apply (mul_eq_zero.mp (show (x-y)*h x y=0 from ?_)).resolve_left (sub_ne_zero.mpr hxy)
    calc (x-y)*h x y = g x-g y := by dsimp [h,g]; ring
         _ = 0 := by rw [hx,hy,sub_self]
  have tri {x y z} (hyz : y≠z) (hu : h x y=0) (hv : h x z=0) : t x y z=0 := by
    apply (mul_eq_zero.mp (show (y-z)*t x y z=0 from ?_)).resolve_left (sub_ne_zero.mpr hyz)
    calc (y-z)*t x y z = h x y-h x z := by dsimp [t,h]; ring
         _ = 0 := by rw [hu,hv,sub_self]
  have ha := hroot a (by simp)
  have hb := hroot b (by simp)
  have hc := hroot c (by simp)
  have hd := hroot d (by simp)
  have e1 := hzero hab.ne ha hb
  have e2 := hzero (hab.trans hbc).ne ha hc
  have e3 := hzero ((hab.trans hbc).trans hcd).ne ha hd
  have t1 := tri hbc.ne e1 e2
  have t2 := tri (hbc.trans hcd).ne e1 e3
  have eq : (c-d)*(a+b+c+d+A)=0 := by
    calc (c-d)*(a+b+c+d+A) = t a b c-t a b d := by dsimp [t]; ring
         _ = 0 := by rw [t1,t2,sub_self]
  have H := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hcd.ne)
  refine ⟨by linarith,?_⟩
  have hd' : d= -A-a-b-c := by linarith
  rw [hd']
  dsimp [t] at t1
  linear_combination 2*t1

end QuarticGrid

namespace QuarticGrid
open Finset

/-- A nonvertical four-line is recorded by its slope and intercept. For a quartic
graph a vertical line meets the graph at most once. The four selected points need
only belong to a subset of the grid indices 0,...,M. -/
theorem four_line_grid_bound (A B C D : ℝ) (L : Finset (ℝ × ℝ)) (M h : ℕ) (hh : 0<h)
    (rich : ∀ l ∈ L, ∃ r : Four, r.sorted M ∧ ∀ i ∈ [r.a,r.b,r.c,r.d],
      (i:ℝ)^4 + A*(i:ℝ)^3 + B*(i:ℝ)^2 + C*(i:ℝ) + D = l.1*(i:ℝ)+l.2) :
    L.card ≤ (2*M+1)*(2*M/h+1+h*h) := by
  classical
  let r := fun l : ℝ×ℝ => if hl : l ∈ L then (rich l hl).choose else ⟨0,0,0,0⟩
  have spec (l) (hl : l∈L) : (r l).sorted M ∧ ∀ i ∈ [(r l).a,(r l).b,(r l).c,(r l).d],
      (i:ℝ)^4 + A*(i:ℝ)^3 + B*(i:ℝ)^2 + C*(i:ℝ) + D = l.1*(i:ℝ)+l.2 := by
    simpa only [r,dif_pos hl] using (rich l hl).choose_spec
  have inj : (L : Set (ℝ×ℝ)).InjOn r := by
    intro l hl k hk eq
    obtain ⟨hs,he⟩ := spec l hl
    obtain ⟨_,hf⟩ := spec k hk
    rw [←eq] at hf
    have v := (he _ (List.mem_cons_self ..)).symm.trans (hf _ (List.mem_cons_self ..))
    have vb := (he (r l).b (by simp)).symm.trans (hf (r l).b (by simp))
    have hne : ((r l).a:ℝ) ≠ (r l).b := by exact_mod_cast hs.1.ne
    have e : (l.1-k.1)*((r l).a-(r l).b:ℝ)=0 := by linarith
    have t := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hne))
    exact Prod.ext t (by rw [t] at v; linarith)
  have hmom (l) (hl : l∈L) :
      ((r l).sum:ℝ) = -A ∧ ((r l).moment:ℝ)=A^2-2*B := by
    obtain ⟨⟨ab,bc,cd,_⟩,values⟩ := spec l hl
    have all (i) (hi : i ∈ [(r l).a,(r l).b,(r l).c,(r l).d]) :
        (i:ℝ)^4 + A*(i:ℝ)^3 + B*(i:ℝ)^2 + (C-l.1)*(i:ℝ) + (D-l.2)=0 := by
      linear_combination values i hi
    have e := four_root_moments A B (C-l.1) (D-l.2)
      (r l).a (r l).b (r l).c (r l).d (by exact_mod_cast ab) (by exact_mod_cast bc)
      (by exact_mod_cast cd) (fun x hx => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with h | h | h | h <;> subst x <;> apply all <;> simp)
    simpa only [Four.sum,Four.moment,Nat.cast_add,Nat.cast_pow] using e
  by_cases hL : L.Nonempty
  · obtain ⟨l0,hl0⟩ := hL
    let T := L.image r
    have ht (t) (htt : t∈T) : t.sorted M ∧ t.sum = (r l0).sum ∧ t.moment=(r l0).moment := by
      obtain ⟨l,hl,rfl⟩ := mem_image.mp htt
      refine ⟨(spec l hl).1,?_,?_⟩
      · exact_mod_cast (hmom l hl).1.trans (hmom l0 hl0).1.symm
      · exact_mod_cast (hmom l hl).2.trans (hmom l0 hl0).2.symm
    have ans := four_count T M (r l0).sum (r l0).moment h hh ht
    rwa [show T.card=L.card from card_image_of_injOn inj] at ans
  · simp [Finset.not_nonempty_iff_eq_empty.mp hL]

end QuarticGrid

#print axioms QuarticGrid.four_line_grid_bound
