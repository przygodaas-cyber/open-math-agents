import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Four-point lines on two vertical translates of the integer parabola. -/
namespace ParallelParabolas

/-- The abscissas at which the line y = m x + b meets the sampled parabola. -/
noncomputable def roots (X : Finset ℕ) (h m b : ℝ) : Finset ℕ := by
  classical
  exact X.filter fun x => (x:ℝ)^2 + h = m*x+b

theorem roots_mem {X : Finset ℕ} {x : ℕ} {h m b : ℝ} :
    x ∈ roots X h m b ↔ x ∈ X ∧ (x:ℝ)^2 + h = m*x+b := by
  classical
  simp [roots]

theorem secant_coefficients {x y h m b : ℝ} (hne : x ≠ y)
    (hx : x^2+h = m*x+b) (hy : y^2+h=m*y+b) : m=x+y ∧ b=h-x*y := by
  have hz : (x-y)*(m-(x+y))=0 := by nlinarith
  have hm := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  have he := sub_eq_zero.mp hm
  refine ⟨he,?_⟩
  rw [he] at hx
  nlinarith

theorem roots_of_pair {X : Finset ℕ} {h m b : ℝ} {x y : ℕ} (hlt : x<y)
    (hx : x∈roots X h m b) (hy : y∈roots X h m b) :
    roots X h m b = {x,y} := by
  classical
  obtain ⟨hm,hb⟩ := secant_coefficients (show (x:ℝ)≠y by exact_mod_cast hlt.ne)
    (roots_mem.mp hx).2 (roots_mem.mp hy).2
  ext z
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hz
    have hr := (roots_mem.mp hz).2
    rw [hm,hb] at hr
    have hzero : ((z:ℝ)-x)*(z-y)=0 := by nlinarith
    rcases mul_eq_zero.mp hzero with h|h
    · left; exact_mod_cast (sub_eq_zero.mp h)
    · right; exact_mod_cast (sub_eq_zero.mp h)
  · rintro (rfl|rfl) <;> assumption

theorem exists_pair {A : Finset ℕ} (hA : 2 ≤ A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x<y := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  rcases lt_or_gt_of_ne hxy with h|h
  · exact ⟨x,hx,y,hy,h⟩
  · exact ⟨y,hy,x,hx,h⟩

theorem card_roots_le (X : Finset ℕ) (h m b : ℝ) : (roots X h m b).card ≤ 2 := by
  by_contra! hc
  obtain ⟨x,hx,y,hy,hxy⟩ := exists_pair (by omega : 2 ≤ (roots X h m b).card)
  rw [roots_of_pair hxy hx hy,Finset.card_pair hxy.ne] at hc
  omega

/-- Ordered outer abscissas and an inner secant with the same line. -/
def chords (X Y : Finset ℕ) (H : ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ X).filter fun w => w.1 < w.2 ∧
    ∃ u ∈ Y, ∃ v ∈ Y, u<v ∧ u+v=w.1+w.2 ∧ u*v=w.1*w.2+H

/-- The increment k is the shorter side of a rectangle of area H. -/
def parameters (X Y : Finset ℕ) (H : ℕ) : Finset (ℕ × ℕ) :=
  (X ×ˢ H.divisors).filter fun w =>
    w.2<H/w.2 ∧ w.1+w.2∈Y ∧ w.1+H/w.2∈Y ∧ w.1+w.2+H/w.2∈X

def outer (H : ℕ) (w : ℕ × ℕ) : ℕ × ℕ := (w.1,w.1+w.2+H/w.2)

theorem increments {x y u v H : ℕ} (hh : 0<H) (hxy : x<y) (huv : u<v)
    (hs : u+v=x+y) (hp : u*v=x*y+H) :
    ∃ k t : ℕ, 0<k ∧ k<t ∧ H=k*t ∧ u=x+k ∧ v=x+t ∧ y=x+k+t := by
  have hin : x<u := by
    by_contra! h
    have h' : u ≤ y := h.trans hxy.le
    have a : (0:ℤ) ≤ (x:ℤ)-u := by exact_mod_cast (sub_nonneg.mpr (show (u:ℤ) ≤ x by exact_mod_cast h))
    have b : (0:ℤ) ≤ (y:ℤ)-u := by exact_mod_cast (sub_nonneg.mpr (show (u:ℤ) ≤ y by exact_mod_cast h'))
    have s' : (u:ℤ)+v=x+y := by exact_mod_cast hs
    have p' : (u:ℤ)*v=x*y+H := by exact_mod_cast hp
    have pos : 0<(H:ℤ) := by exact_mod_cast hh
    nlinarith [mul_nonneg a b,congrArg (fun z : ℤ => z*u) s']
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hin.le
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (hin.trans huv).le
  have hy : y=x+k+t := by omega
  refine ⟨k,t,by omega,by omega,?_,hk,ht,hy⟩
  rw [hk,ht,hy] at hp
  nlinarith

theorem chords_eq {X Y : Finset ℕ} {H : ℕ} (hh : 0<H) :
    chords X Y H = (parameters X Y H).image (outer H) := by
  classical
  ext ⟨x,y⟩
  constructor
  · intro h
    obtain ⟨hX,hxy,u,hu,v,hv,huv,hs,hp⟩ := Finset.mem_filter.mp h
    obtain ⟨k,t,hk,hkt,hH,rfl,rfl,hy⟩ := increments hh hxy huv hs hp
    have hd : H/k=t := by rw [hH,Nat.mul_div_cancel_left _ hk]
    have hX' := Finset.mem_product.mp hX
    exact Finset.mem_image.mpr ⟨(x,k),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hX'.1,Nat.mem_divisors.mpr ⟨⟨t,hH⟩,hh.ne'⟩⟩,
      by simpa [hd] using hkt,hu,by simpa [hd] using hv,by simpa [hd,←hy] using hX'.2⟩,
      by simp only [outer,hd,Prod.mk.injEq,true_and]; exact hy.symm⟩
  · intro h
    obtain ⟨⟨a,k⟩,hw,hout⟩ := Finset.mem_image.mp h
    obtain ⟨ha,hlt,hu,hv,hy⟩ := Finset.mem_filter.mp hw
    obtain ⟨hx,hk⟩ := Finset.mem_product.mp ha
    have hkd := (Nat.mem_divisors.mp hk).1
    have area := Nat.mul_div_cancel' hkd
    change (a,a+k+H/k) = (x,y) at hout
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hout
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,by dsimp at *; omega,
      a+k,hu,a+H/k,hv,by dsimp at *; omega,by dsimp; omega,by dsimp; nlinarith⟩

end ParallelParabolas

namespace ParallelParabolas

noncomputable def coefficient (w : ℕ × ℕ) : ℝ × ℝ :=
  ((w.1:ℝ)+w.2,-((w.1:ℝ)*w.2))

/-- Exact parametrization of all real nonvertical lines meeting the two sampled
parabolas in at least four points. A vertical line meets them in at most two. -/
theorem four_line_iff (X Y : Finset ℕ) {H : ℕ} (hH : 0 < H) (m b : ℝ) :
    4 ≤ (roots X 0 m b).card + (roots Y H m b).card ↔
    (m,b) ∈ ((parameters X Y H).image (outer H)).image coefficient := by
  classical
  rw [← chords_eq hH]
  constructor
  · intro h
    have ha := card_roots_le X 0 m b
    have hb := card_roots_le Y H m b
    obtain ⟨x,hx,y,hy,hxy⟩ := exists_pair (by omega : 2 ≤ (roots X 0 m b).card)
    obtain ⟨u,hu,v,hv,huv⟩ := exists_pair (by omega : 2 ≤ (roots Y H m b).card)
    obtain ⟨xX,xE⟩ := roots_mem.mp hx
    obtain ⟨yX,yE⟩ := roots_mem.mp hy
    obtain ⟨uY,uE⟩ := roots_mem.mp hu
    obtain ⟨vY,vE⟩ := roots_mem.mp hv
    obtain ⟨m1,b1⟩ := secant_coefficients (show (x:ℝ) ≠ y by exact_mod_cast hxy.ne) xE yE
    obtain ⟨m2,b2⟩ := secant_coefficients (show (u:ℝ) ≠ v by exact_mod_cast huv.ne) uE vE
    have hs : (u:ℝ)+v=x+y := by linarith
    have hp : (u:ℝ)*v=x*y+H := by linarith
    refine Finset.mem_image.mpr ⟨(x,y), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨xX,yX⟩,hxy,u,uY,v,vY,huv,by exact_mod_cast hs,by exact_mod_cast hp⟩,?_⟩
    simp [coefficient,m1,b1]
  · intro h
    obtain ⟨⟨x,y⟩,hw,he⟩ := Finset.mem_image.mp h
    obtain ⟨hX,hxy,u,hu,v,hv,huv,hs,hp⟩ := Finset.mem_filter.mp hw
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hX
    obtain ⟨hm,hb⟩ := Prod.mk.inj he
    change (x:ℝ)+y=m at hm
    change -((x:ℝ)*y)=b at hb
    have hs' : (u:ℝ)+v=x+y := by exact_mod_cast hs
    have hp' : (u:ℝ)*v=x*y+H := by exact_mod_cast hp
    have hlx : x ∈ roots X 0 m b := roots_mem.mpr ⟨hx,by rw [←hm,←hb]; ring⟩
    have hly : y ∈ roots X 0 m b := roots_mem.mpr ⟨hy,by rw [←hm,←hb]; ring⟩
    have hlu : u ∈ roots Y H m b := roots_mem.mpr ⟨hu,by rw [←hm,←hs',←hb]; nlinarith⟩
    have hlv : v ∈ roots Y H m b := roots_mem.mpr ⟨hv,by rw [←hm,←hs',←hb]; nlinarith⟩
    rw [roots_of_pair hxy hlx hly,roots_of_pair huv hlu hlv,
      Finset.card_pair hxy.ne,Finset.card_pair huv.ne]

/-- The number of four-point lines is at most the number of lower-curve abscissas
times the number of proper unordered factor pairs of H. -/
theorem four_line_count_le (X Y : Finset ℕ) (H : ℕ) :
    (((parameters X Y H).image (outer H)).image coefficient).card ≤
    X.card*(H.divisors.filter fun k => k<H/k).card := by
  classical
  have sub : parameters X Y H ⊆ X ×ˢ (H.divisors.filter fun k => k<H/k) := by
    intro w hw
    obtain ⟨h,hk,_⟩ := Finset.mem_filter.mp hw
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    exact Finset.mem_product.mpr ⟨ha,Finset.mem_filter.mpr ⟨hb,hk⟩⟩
  exact Finset.card_image_le.trans (Finset.card_image_le.trans
    ((Finset.card_le_card sub).trans_eq (Finset.card_product _ _)))

end ParallelParabolas
#print axioms ParallelParabolas.four_line_iff
#print axioms ParallelParabolas.four_line_count_le

namespace ParallelParabolas

theorem ordered_pair_unique {x y u v : ℕ} (xy : x < y) (uv : u < v)
    (hs : x+y=u+v) (hp : x*y=u*v) : x=u ∧ y=v := by
  have hs' : (x:ℤ)+y=u+v := by exact_mod_cast hs
  have hp' : (x:ℤ)*y=u*v := by exact_mod_cast hp
  have hzero : ((x:ℤ)-u)*(x-v)=0 := by nlinarith [congrArg (fun w : ℤ => w*x) hs']
  rcases mul_eq_zero.mp hzero with h|h
  · have hxu : x=u := by exact_mod_cast sub_eq_zero.mp h
    exact ⟨hxu,by omega⟩
  · have hxv : x=v := by exact_mod_cast sub_eq_zero.mp h
    omega

theorem number_eq_parameters (X Y : Finset ℕ) (H : ℕ) :
    (((parameters X Y H).image (outer H)).image coefficient).card = (parameters X Y H).card := by
  classical
  have ic : Set.InjOn coefficient ((parameters X Y H).image (outer H)) := by
    rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
    have ordered {x y : ℕ} (h : (x,y)∈(parameters X Y H).image (outer H)) : x<y := by
      obtain ⟨⟨a,k⟩,hpar,ho⟩ := Finset.mem_image.mp h
      have hk := (Finset.mem_filter.mp hpar).2.1
      change (a,a+k+H/k)=(x,y) at ho
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ho
      dsimp at hk; omega
    obtain ⟨hs,hp⟩ := Prod.mk.inj he
    change (x:ℝ)+y=u+v at hs
    change -((x:ℝ)*y) = -((u:ℝ)*v) at hp
    have hp' : x*y=u*v := by exact_mod_cast neg_inj.mp hp
    exact Prod.ext (ordered_pair_unique (ordered hx) (ordered hu) (by exact_mod_cast hs) hp').1
      (ordered_pair_unique (ordered hx) (ordered hu) (by exact_mod_cast hs) hp').2
  rw [Finset.card_image_of_injOn ic]
  apply Finset.card_image_of_injOn
  rintro ⟨x,k⟩ hk ⟨y,l⟩ hl he
  change (x,x+k+H/k)=(y,y+l+H/l) at he
  obtain ⟨rfl,hs⟩ := Prod.mk.inj he
  obtain ⟨hm,hk',_⟩ := Finset.mem_filter.mp hk
  obtain ⟨hn,hl',_⟩ := Finset.mem_filter.mp hl
  have kdvd := (Nat.mem_divisors.mp (Finset.mem_product.mp hm).2).1
  have ldvd := (Nat.mem_divisors.mp (Finset.mem_product.mp hn).2).1
  have hmul : k*(H/k)=l*(H/l) := (Nat.mul_div_cancel' kdvd).trans (Nat.mul_div_cancel' ldvd).symm
  change k < H/k at hk'
  change l < H/l at hl'
  have kl := (ordered_pair_unique hk' hl' (by omega) hmul).1
  exact Prod.ext rfl kl

theorem exact_grid_count (N H : ℕ) :
    ((((parameters (Finset.range N) (Finset.range N) H).image (outer H)).image coefficient).card) =
      ∑ k ∈ H.divisors.filter (fun k => k<H/k), (N-(k+H/k)) := by
  classical
  rw [number_eq_parameters]
  let D := H.divisors.filter (fun k => k<H/k)
  let row := fun k : ℕ => (Finset.range (N-(k+H/k))).image (fun x => (x,k))
  have decomp : parameters (Finset.range N) (Finset.range N) H = D.biUnion row := by
    ext ⟨x,k⟩
    simp only [parameters, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_biUnion, Finset.mem_image, D, row, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hk⟩,hlt,hu,hv,hy⟩
      exact ⟨k,⟨hk,hlt⟩,x,by omega,rfl,rfl⟩
    · rintro ⟨_,⟨hk,hlt⟩,_,hx,rfl,rfl⟩
      exact ⟨⟨by omega,hk⟩,hlt,by omega,by omega,by omega⟩
  have disj : (D : Set ℕ).PairwiseDisjoint row := by
    intro k hk l hl hne
    apply Finset.disjoint_left.mpr
    rintro z hz hz'
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hz'
    exact hne (congrArg Prod.snd hy).symm
  rw [decomp,Finset.card_biUnion disj]
  apply Finset.sum_congr rfl
  intro k hk
  simp [row,Finset.card_image_of_injective _ (show Function.Injective (fun x : ℕ => (x,k)) from
    fun _ _ h => congrArg Prod.fst h)]

end ParallelParabolas
#print axioms ParallelParabolas.exact_grid_count
