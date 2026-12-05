import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1
import Mathlib

/-! Normalizing a coordinate triangle and its three pencils on the real projective torus. -/
namespace TwoChart
open Matrix
open scoped Classical
abbrev Vec := Fin 3 → ℝ

theorem frame (u v z : Vec)
    (h : (u 1*v 2-u 2*v 1)*z 0 + (u 2*v 0-u 0*v 2)*z 1 +
      (u 0*v 1-u 1*v 0)*z 2 ≠ 0) :
    ∃ e : Vec ≃ₗ[ℝ] Vec, e u = Pi.single 0 1 ∧ e v = Pi.single 1 1 ∧
      e z = Pi.single 2 1 := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.transpose (![u,v,z] : Matrix (Fin 3) (Fin 3) ℝ)
  have hdet : P.det ≠ 0 := by
    rw [Matrix.det_fin_three P]
    intro he
    apply h
    change u 0*v 1*z 2 - u 0*z 1*v 2 - v 0*u 1*z 2 + v 0*z 1*u 2 +
      z 0*u 1*v 2 - z 0*v 1*u 2 = 0 at he
    linear_combination he
  let e := P.toLinearEquiv' (P.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet))
  have base (i : Fin 3) : e (Pi.single i 1) = P.col i := by
    change P *ᵥ Pi.single i 1 = _
    exact Matrix.mulVec_single_one P i
  refine ⟨e.symm, e.symm_apply_eq.mpr ?_,e.symm_apply_eq.mpr ?_,e.symm_apply_eq.mpr ?_⟩
  · exact (base 0).symm
  · exact (base 1).symm
  · exact (base 2).symm

noncomputable def ratios (p : Vec) : ℝ × ℝ := (p 0/p 2,p 1/p 2)

theorem grid_injective (V : Finset Vec) (e : Vec ≃ₗ[ℝ] Vec)
    (hind : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → ∀ t : ℝ, p ≠ t • q)
    (hz : ∀ p ∈ V, e p 2 ≠ 0) :
    Set.InjOn (fun p => ratios (e p)) ↑V := by
  intro p hp q hq he
  by_contra hne
  apply hind p hp q hq hne (e p 2 / e q 2)
  apply e.injective
  rw [map_smul]
  have hx := (div_eq_div_iff (hz p hp) (hz q hq)).mp (congrArg Prod.fst he)
  have hy := (div_eq_div_iff (hz p hp) (hz q hq)).mp (congrArg Prod.snd he)
  funext i
  change e p i = (e p 2/e q 2)*e q i
  field_simp [hz q hq]
  fin_cases i
  · exact hx.trans (mul_comm _ _)
  · exact hy.trans (mul_comm _ _)
  · rfl


/- Exact two-center chart for @bennybuoy's #67278. Frame/injectivity from
our TriangleGrid; two-point plane uniqueness from @mattdorman's R9.H2.R2. -/
lemma r3_ext {x y : Fin 3 → ℝ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> [exact h0; exact h1; exact h2]

lemma sq_norm_r3_pos {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  by_contra! hle
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  exact hv (r3_ext h0 h1 h2)

/-- Cross product of two linearly independent vectors in `ℝ³` has strictly positive squared norm. -/
lemma cross_sq_norm_pos {u v : Fin 3 → ℝ}
    (hv : v ≠ 0) (hind : ∀ t : ℝ, u ≠ t • v) :
    0 < (u 1 * v 2 - u 2 * v 1) ^ 2 +
        (u 2 * v 0 - u 0 * v 2) ^ 2 +
        (u 0 * v 1 - u 1 * v 0) ^ 2 := by
  by_contra! hle
  have hc0 : u 1 * v 2 - u 2 * v 1 = 0 := by
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1),
      sq_nonneg (u 2 * v 0 - u 0 * v 2), sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  have hc1 : u 2 * v 0 - u 0 * v 2 = 0 := by
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1),
      sq_nonneg (u 2 * v 0 - u 0 * v 2), sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  have hc2 : u 0 * v 1 - u 1 * v 0 = 0 := by
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1),
      sq_nonneg (u 2 * v 0 - u 0 * v 2), sq_nonneg (u 0 * v 1 - u 1 * v 0)]
  let nv := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  have hnv_nz : nv ≠ 0 := (sq_norm_r3_pos hv).ne'
  let t : ℝ := (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) / nv
  apply hind t
  apply r3_ext
  · simp only [Pi.smul_apply, smul_eq_mul, t]
    field_simp [hnv_nz]
    dsimp only [nv]
    linear_combination -v 2 * hc1 + v 1 * hc2
  · simp only [Pi.smul_apply, smul_eq_mul, t]
    field_simp [hnv_nz]
    dsimp only [nv]
    linear_combination v 2 * hc0 - v 0 * hc2
  · simp only [Pi.smul_apply, smul_eq_mul, t]
    field_simp [hnv_nz]
    dsimp only [nv]
    linear_combination -v 1 * hc0 + v 0 * hc1

/-- Any two linearly independent vectors in `ℝ³` determine at most one normal up to scaling. -/
lemma central_plane_unique_of_pair {u v w1 w2 : Fin 3 → ℝ}
    (hv : v ≠ 0) (hind : ∀ t : ℝ, u ≠ t • v)
    (hw2 : w2 ≠ 0) (hwind : w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2)
    (h1u : w1 0 * u 0 + w1 1 * u 1 + w1 2 * u 2 = 0)
    (h1v : w1 0 * v 0 + w1 1 * v 1 + w1 2 * v 2 = 0)
    (h2u : w2 0 * u 0 + w2 1 * u 1 + w2 2 * u 2 = 0)
    (h2v : w2 0 * v 0 + w2 1 * v 1 + w2 2 * v 2 = 0) :
    w1 = w2 := by
  by_contra hne
  let c : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  have hc_pos : 0 < c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by
    simpa [c] using cross_sq_norm_pos hv hind
  have hc_nz : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 ≠ 0 := hc_pos.ne'
  have hprop : ∀ w : Fin 3 → ℝ,
      w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0 →
      w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 →
      w = ((w 0 * c 0 + w 1 * c 1 + w 2 * c 2) / (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)) • c := by
    intro w hwu hwv
    have hx0 : w 1 * c 2 - w 2 * c 1 = 0 := by
      dsimp [c]; linear_combination u 0 * hwv - v 0 * hwu
    have hx1 : w 2 * c 0 - w 0 * c 2 = 0 := by
      dsimp [c]; linear_combination u 1 * hwv - v 1 * hwu
    have hx2 : w 0 * c 1 - w 1 * c 0 = 0 := by
      dsimp [c]; linear_combination u 2 * hwv - v 2 * hwu
    apply r3_ext
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hc_nz]
      linear_combination -c 2 * hx1 + c 1 * hx2
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hc_nz]
      linear_combination c 2 * hx0 - c 0 * hx2
    · simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hc_nz]
      linear_combination -c 1 * hx0 + c 0 * hx1
  let t1 : ℝ := (w1 0 * c 0 + w1 1 * c 1 + w1 2 * c 2) / (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
  let t2 : ℝ := (w2 0 * c 0 + w2 1 * c 1 + w2 2 * c 2) / (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
  have hw1_eq : w1 = t1 • c := hprop w1 h1u h1v
  have hw2_eq : w2 = t2 • c := hprop w2 h2u h2v
  have ht2_nz : t2 ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hw2_eq; exact hw2 hw2_eq
  apply hwind hne (t1 / t2)
  rw [hw1_eq, hw2_eq, smul_smul, div_mul_cancel₀ _ ht2_nz]

abbrev E (i : Fin 3) : Vec := Pi.single i 1
abbrev dot (w x : Vec) := w 0*x 0+w 1*x 1+w 2*x 2
noncomputable def lin (w : Vec) : Vec →ₗ[ℝ] ℝ where
  toFun := dot w
  map_add' x y := by dsimp [dot]; ring
  map_smul' t x := by dsimp [dot]; ring

noncomputable def cf (f : Vec →ₗ[ℝ] ℝ) : Vec := fun i => f (E i)
private theorem represent (f : Vec →ₗ[ℝ] ℝ) (x : Vec) : dot (cf f) x = f x := by
  have hx : x = x 0 • E 0 + x 1 • E 1 + x 2 • E 2 := by
    funext i; fin_cases i <;> simp [E]
  conv_rhs => rw [hx]
  simp [cf,dot,mul_comm]

private theorem selectFrame (u v : Vec) (hv : v ≠ 0) (hi : ∀ t : ℝ, u ≠ t • v) :
    ∃ e : Vec ≃ₗ[ℝ] Vec, e u = E 0 ∧ e v = E 1 := by
  have hc := cross_sq_norm_pos hv hi
  have dis : u 1*v 2-u 2*v 1 ≠ 0 ∨ u 2*v 0-u 0*v 2 ≠ 0 ∨ u 0*v 1-u 1*v 0 ≠ 0 := by
    by_contra! h
    simp [h.1,h.2.1,h.2.2] at hc
  rcases dis with h|h|h
  · obtain ⟨e,hu,hv',_⟩ := frame u v (E 0) (by simpa [E] using h)
    exact ⟨e,hu,hv'⟩
  · obtain ⟨e,hu,hv',_⟩ := frame u v (E 1) (by simpa [E] using h)
    exact ⟨e,hu,hv'⟩
  · obtain ⟨e,hu,hv',_⟩ := frame u v (E 2) (by simpa [E] using h)
    exact ⟨e,hu,hv'⟩

private theorem transfer {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β)
    (inj : Set.InjOn f A) (r : α → Prop) (s : β → Prop) [DecidablePred r] [DecidablePred s]
    (eqn : ∀ x ∈ A, r x ↔ s (f x)) :
    (A.filter r).card = ((A.image f).filter s).card := by
  rw [Finset.filter_image,Finset.card_image_of_injOn (inj.mono (Finset.filter_subset ..))]
  congr 1
  exact Finset.filter_congr eqn

private theorem splitCount {α : Type*} (V : Finset α) (pred : α → Prop)
    [DecidablePred pred] (r : α → Prop) [DecidablePred r] :
    ((V.filter pred).filter r).card + ((V.filter fun x => ¬pred x).filter r).card =
    (V.filter r).card := by
  simpa [Finset.filter_filter,and_comm] using
    (Finset.card_filter_add_card_filter_not (s := V.filter r) pred)

private theorem pull (e : Vec ≃ₗ[ℝ] Vec) (w : Vec) :
    ∃ v : Vec, (∀ x, dot v x = dot w (e x)) ∧ (w ≠ 0 → v ≠ 0) := by
  let f := (lin w).comp e.toLinearMap
  refine ⟨cf f,fun x => represent f x,?_⟩
  intro hw he
  apply hw
  funext i
  have h := represent f (e.symm (E i))
  simp only [he,dot,Pi.zero_apply,zero_mul,add_zero] at h
  change 0 = dot w (e (e.symm (E i))) at h
  rw [e.apply_symm_apply] at h
  fin_cases i <;> simpa [dot,E] using h.symm

private theorem dotBasis (w : Vec) (i : Fin 3) : dot w (E i) = w i := by
  fin_cases i <;> simp [dot,E]

private theorem uniq (V : Finset Vec) (hn : ∀ x ∈ V,x ≠ 0)
    (sep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ t : ℝ, x ≠ t • y)
    {x y w z : Vec} (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y) (hz : z ≠ 0)
    (hxw : dot w x=0) (hyw : dot w y=0) (hxz : dot z x=0) (hyz : dot z y=0) :
    ∃ t : ℝ, w=t • z :=
  by
    by_contra! nh
    have he := central_plane_unique_of_pair (hn _ hy) (sep _ hx _ hy ne) hz (fun _ => nh) hxw hyw hxz hyz
    exact nh 1 (by simp [he])

private theorem axisCount (e : Vec ≃ₗ[ℝ] Vec) (V : Finset Vec)
    (sep : ∀ x ∈ V, ∀ y ∈ V,x ≠ y → ∀ t : ℝ,x ≠ t • y)
    (i j : Fin 3) (ij : i ≠ j) (i2 : i ≠ 2) (j2 : j ≠ 2)
    (v : Vec) (hv : v ∈ V) (ev : e v = E j) (a : ℝ) :
    ((V.filter fun x => e x 2 = 0).filter fun x => e x i = a*e x 2).card = 1 := by
  classical
  apply Finset.card_eq_one.mpr
  refine ⟨v,?_⟩
  ext x
  simp only [Finset.mem_filter,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hx,hz⟩,hi⟩
    by_contra ne
    apply sep x hx v hv ne (e x j)
    apply e.injective
    rw [map_smul,ev]
    funext k
    have cases : k=i ∨ k=j ∨ k=2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp_all [E]
  · rintro rfl
    simp [hv,ev,E,Ne.symm ij,j2]

private theorem axisNormal (e : Vec ≃ₗ[ℝ] Vec) (i : Fin 3) (i2 : i ≠ 2) (a : ℝ) :
    ∃ w : Vec,w ≠ 0 ∧ ∀ x, dot w x=0 ↔ e x i=a*e x 2 := by
  let f := (LinearMap.proj i : Vec →ₗ[ℝ] ℝ) - a • LinearMap.proj (R := ℝ) 2
  obtain ⟨w,rep,ne⟩ := pull e (cf f)
  have h : cf f ≠ 0 := by
    intro eqn
    have h := congrFun eqn i
    simp [cf,f,E,Pi.single_apply,i2,Ne.symm i2] at h
  refine ⟨w,ne h,fun x => ?_⟩
  rw [rep,represent]
  change e x i - a*e x 2 = 0 ↔ _
  exact sub_eq_zero

end TwoChart

namespace TwoChart
open scoped Classical
noncomputable def co (e : Vec ≃ₗ[ℝ] Vec) (w : Vec) := cf ((lin w).comp e.symm.toLinearMap)
private theorem co_dot (e : Vec ≃ₗ[ℝ] Vec) (w x : Vec) : dot (co e w) (e x) = dot w x := by
  rw [co,represent]
  simp [lin]
noncomputable def code (e : Vec ≃ₗ[ℝ] Vec) (w : Vec) : ℝ × ℝ :=
  (-co e w 0 / co e w 1,-co e w 2 / co e w 1)
abbrev onG (l p : ℝ × ℝ) := p.2 = l.1*p.1+l.2
private theorem graph_iff (e : Vec ≃ₗ[ℝ] Vec) (w x : Vec)
    (hB : co e w 1 ≠ 0) (hx : e x 2 ≠ 0) :
    dot w x = 0 ↔ onG (code e w) (ratios (e x)) := by
  rw [← co_dot e w x]
  dsimp [dot,onG,code,ratios]
  field_simp [hx,hB]
  constructor <;> intro h <;> linarith only [h]

private theorem graphNormal (e : Vec ≃ₗ[ℝ] Vec) (l : ℝ × ℝ) :
    ∃ w : Vec, w ≠ 0 ∧ ∀ x, e x 2 ≠ 0 → (dot w x = 0 ↔ onG l (ratios (e x))) := by
  obtain ⟨w,h,ne⟩ := pull e (![-l.1,1,-l.2])
  refine ⟨w,ne (fun eqn => one_ne_zero (congrFun eqn 1)),?_⟩
  intro x hx
  rw [h]
  change -l.1*e x 0+1*e x 1+-l.2*e x 2 = 0 ↔ e x 1/e x 2=l.1*(e x 0/e x 2)+l.2
  field_simp [hx]
  constructor <;> intro h <;> linarith only [h]

private theorem paired (V W : Finset Vec) (u v : Vec)
    (hn : ∀ x ∈ V, x ≠ 0) (sep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ t : ℝ, x ≠ t • y)
    (cap : ∀ w : Vec, w ≠ 0 → (V.filter (fun x => dot w x=0)).card ≤ 4)
    (four : ∀ w ∈ W, w ≠ 0 ∧ (V.filter (fun x => dot w x=0)).card = 4)
    (sepW : ∀ w ∈ W, ∀ z ∈ W, w ≠ z → ∀ t : ℝ, w ≠ t • z)
    (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) :
    let star := fun c x => ∃ w ∈ W, dot w c=0 ∧ dot w x=0
    ∃ (H : Finset Vec) (P L : Finset (ℝ × ℝ)), H ⊆ V ∧ H.card ≤ 4 ∧ P.card ≤ V.card ∧
      V.card ≤ P.card+4 ∧
      (W.filter (fun w => (∀ y ∈ H, dot w y ≠ 0) ∧
        2 ≤ (V.filter (fun x => dot w x=0 ∧ star u x ∧ star v x)).card)).card ≤ L.card ∧
      (∀ a : ℝ, (P.filter (fun z => z.1=a)).card ≤ 3 ∧ (P.filter (fun z => z.2=a)).card ≤ 3) ∧
      (∀ a b : ℝ, (P.filter (onG (a,b))).card ≤ 4) ∧
      ∀ l ∈ L, (P.filter (onG l)).card = 4 ∧
        2 ≤ ((P.filter (onG l)).filter (fun z => (P.filter (fun t => t.1=z.1)).card=3 ∧
          (P.filter (fun t => t.2=z.2)).card=3)).card := by
  classical
  dsimp only
  obtain ⟨e,eu,ev⟩ := selectFrame u v (hn v hv) (sep u hu v hv huv)
  let H := V.filter fun x => e x 2 = 0
  let A := V.filter fun x => e x 2 ≠ 0
  let f := fun x => ratios (e x)
  let P := A.image f
  have subA : A ⊆ V := Finset.filter_subset ..
  have inj : Set.InjOn f A := grid_injective A e
    (fun p hp q hq => sep p (subA hp) q (subA hq)) (fun p hp => (Finset.mem_filter.mp hp).2)
  obtain ⟨wH,repH,hH⟩ := pull e (E 2)
  have hcap : H.card ≤ 4 := by
    have eqn : H = V.filter (fun x => dot wH x = 0) := by
      apply Finset.filter_congr
      intro x _
      rw [repH]; simp [dot,E]
    rw [eqn]; exact cap wH (hH (fun he => one_ne_zero (by simpa [E] using congrFun he 2 : (1:ℝ)=0)))
  have partition (w : Vec) :
      (H.filter (fun x => dot w x=0)).card+(A.filter (fun x => dot w x=0)).card =
      (V.filter (fun x => dot w x=0)).card := splitCount V _ _
  let G := W.filter fun w => ∀ y ∈ H, dot w y ≠ 0
  have vH : v ∈ H := Finset.mem_filter.mpr ⟨hv,by simp [ev,E]⟩
  have goodB (w) (hw : w ∈ G) : co e w 1 ≠ 0 := by
    have h := (Finset.mem_filter.mp hw).2 v vH
    rwa [← co_dot e w v,ev,dotBasis] at h
  have full (w) (hw : w ∈ G) : (A.filter (fun x => dot w x=0)).card=4 := by
    have empty : H.filter (fun x => dot w x=0) = ∅ := Finset.filter_eq_empty_iff.mpr
      (fun y hy => (Finset.mem_filter.mp hw).2 y hy)
    have h := partition w
    rw [empty,Finset.card_empty,zero_add] at h
    exact h.trans (four w (Finset.mem_filter.mp hw).1).2
  have lineEq (w) (hw : w ∈ G) (x) (hx : x ∈ A) :
      dot w x=0 ↔ onG (code e w) (f x) := graph_iff e w x (goodB w hw) (Finset.mem_filter.mp hx).2
  have sepG : Set.InjOn (code e) G := by
    intro w hw z hz eqn
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < (A.filter (fun t => dot w t=0)).card by rw [full w hw]; decide)
    obtain ⟨xA,xw⟩ := Finset.mem_filter.mp hx
    obtain ⟨yA,yw⟩ := Finset.mem_filter.mp hy
    have transI (p) (hp : p ∈ A) (hh : dot w p=0) : dot z p=0 :=
      (lineEq z hz p hp).mpr (eqn ▸ (lineEq w hw p hp).mp hh)
    have wW := (Finset.mem_filter.mp hw).1
    have zW := (Finset.mem_filter.mp hz).1
    obtain ⟨t,et⟩ := uniq V hn sep (subA xA) (subA yA) ne (four z zW).1 xw yw
      (transI x xA xw) (transI y yA yw)
    by_contra neq
    exact sepW w wW z zW neq t et
  let axis := fun (i : Fin 3) (a : ℝ) (x : Vec) => e x i=a*e x 2
  have axisFacts (i j : Fin 3) (ij : i ≠ j) (i2 : i ≠ 2) (j2 : j ≠ 2)
      (c : Vec) (hc : c ∈ V) (ec : e c = E j) (a : ℝ) :
      (A.filter (axis i a)).card ≤ 3 ∧
      (∀ x ∈ A, axis i a x → (∃ w ∈ W, dot w c=0 ∧ dot w x=0) →
        (A.filter (axis i a)).card = 3) := by
    obtain ⟨z,hz,eqz⟩ := axisNormal e i i2 a
    have cv (B : Finset Vec) :
        (B.filter (axis i a)).card = (B.filter fun y => dot z y=0).card :=
      congrArg Finset.card (Finset.filter_congr (fun y _ => (eqz y).symm))
    have one := axisCount e V sep i j ij i2 j2 c hc ec a
    change (H.filter (axis i a)).card=1 at one
    have tot := partition z
    rw [← cv H,← cv A,one] at tot
    constructor
    · have bound : (V.filter fun p => dot z p=0).card ≤ 4 := cap z hz
      omega
    · intro x hx hit ⟨w,hw,wc,wx⟩
      have zc : dot z c=0 := (eqz c).mpr (by simp [ec,E,Ne.symm ij,j2])
      have xc : x ≠ c := by
        intro he; have h := (Finset.mem_filter.mp hx).2
        apply h; rw [he,ec]; simp [E,j2]
      obtain ⟨t,et⟩ := uniq V hn sep (subA hx) hc xc hz wx wc ((eqz x).mpr hit) zc
      have ht : t ≠ 0 := by intro et0; exact (four w hw).1 (by simpa [et0] using et)
      have filt : V.filter (fun p => dot w p=0) = V.filter (fun p => dot z p=0) := by
        apply Finset.filter_congr
        intro p _
        have fac : dot w p = t*dot z p := by rw [et]; simp [dot,mul_add,mul_assoc]
        rw [fac,mul_eq_zero,or_iff_right ht]
      have cfour := (four w hw).2
      change (V.filter (fun p => dot w p=0)).card=4 at cfour
      rw [filt] at cfour
      omega
  have col (a : ℝ) : (A.filter (axis 0 a)).card = (P.filter fun p => p.1=a).card :=
    transfer A f inj _ _ (fun x hx => ((div_eq_iff (Finset.mem_filter.mp hx).2)).symm)
  have row (a : ℝ) : (A.filter (axis 1 a)).card = (P.filter fun p => p.2=a).card :=
    transfer A f inj _ _ (fun x hx => ((div_eq_iff (Finset.mem_filter.mp hx).2)).symm)
  have X := axisFacts 0 1 (by decide) (by decide) (by decide) v hv ev
  have Y := axisFacts 1 0 (by decide) (by decide) (by decide) u hu eu
  let J := W.filter fun w => (∀ y ∈ H, dot w y ≠ 0) ∧
    2 ≤ (V.filter (fun x => dot w x=0 ∧ (∃ z ∈ W, dot z u=0 ∧ dot z x=0) ∧
      ∃ z ∈ W, dot z v=0 ∧ dot z x=0)).card
  have jg : J ⊆ G := fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2.1⟩
  refine ⟨H,P,J.image (code e),Finset.filter_subset ..,hcap,Finset.card_image_le.trans (Finset.card_le_card subA),?_,?_,?_,?_,?_⟩
  · have part := Finset.card_filter_add_card_filter_not (s := V) (fun x => e x 2=0)
    change H.card+A.card=V.card at part
    change V.card ≤ (A.image f).card+4
    rw [Finset.card_image_of_injOn inj]; omega
  · exact (Finset.card_image_of_injOn (sepG.mono jg)).ge
  · intro a
    exact ⟨(col a).symm.trans_le (X a).1,(row a).symm.trans_le (Y a).1⟩
  · intro a b
    obtain ⟨w,hw,he⟩ := graphNormal e (a,b)
    have h := transfer A f inj (fun x => dot w x=0) (onG (a,b))
      (fun x hx => he x (Finset.mem_filter.mp hx).2)
    rw [← h]
    exact (Finset.card_le_card (Finset.filter_subset_filter _ subA)).trans (cap w hw)
  · intro l hl
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hl
    refine ⟨(transfer A f inj _ _ (lineEq w (jg hw))).symm.trans (full w (jg hw)),?_⟩
    apply le_trans (Finset.mem_filter.mp hw).2.2
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hV,hzero,su,sv⟩ := Finset.mem_filter.mp hx
      have nz : e x 2 ≠ 0 := fun h => (Finset.mem_filter.mp hw).2.1 x (Finset.mem_filter.mpr ⟨hV,h⟩) hzero
      have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hV,nz⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hxA,(lineEq w (jg hw) x hxA).mp hzero⟩,
        (col _).symm.trans ((X _).2 x hxA (div_mul_cancel₀ _ nz).symm sv),
        (row _).symm.trans ((Y _).2 x hxA (div_mul_cancel₀ _ nz).symm su)⟩
    · apply inj.mono
      intro x hx
      obtain ⟨hV,hzero,_⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hV, fun h => (Finset.mem_filter.mp hw).2.1 x (Finset.mem_filter.mpr ⟨hV,h⟩) hzero⟩
lemma normalize2 (c0 c1 : ℝ) (h : c0 ≠ 0 ∨ c1 ≠ 0) : ∃ l : ℝ, l ≠ 0 ∧
    (l * c0) ^ 2 + (l * c1) ^ 2 = 1 ∧ (0 < l * c0 ∨ (l * c0 = 0 ∧ 0 < l * c1)) := by
  have hpos : 0 < c0 ^ 2 + c1 ^ 2 := by
    rcases h with h | h
    · have := lt_of_le_of_ne (sq_nonneg c0) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg c1]
    · have := lt_of_le_of_ne (sq_nonneg c1) (Ne.symm (pow_ne_zero 2 h))
      nlinarith [sq_nonneg c0]
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = Real.sqrt (c0 ^ 2 + c1 ^ 2) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; exact Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = c0 ^ 2 + c1 ^ 2 := by rw [hrdef]; exact Real.sq_sqrt hpos.le
  have hunit : ∀ l : ℝ, l ^ 2 = 1 / r ^ 2 → (l * c0) ^ 2 + (l * c1) ^ 2 = 1 := by
    intro l hl
    have e : (l * c0) ^ 2 + (l * c1) ^ 2 = l ^ 2 * (c0 ^ 2 + c1 ^ 2) := by ring
    rw [e, hl, ← hr2]
    field_simp
  have hp : (1 / r) ^ 2 = 1 / r ^ 2 := by ring
  have hm : (-1 / r) ^ 2 = 1 / r ^ 2 := by ring
  have hrinv : 0 < 1 / r := one_div_pos.mpr hr
  have hne1 : 1 / r ≠ 0 := hrinv.ne'
  have hne2 : -1 / r ≠ 0 := by
    have : -1 / r = -(1 / r) := by ring
    rw [this]; exact neg_ne_zero.mpr hne1
  by_cases h0 : 0 < c0
  · exact ⟨1 / r, hne1, hunit _ hp, Or.inl (mul_pos hrinv h0)⟩
  · by_cases h0' : c0 < 0
    · refine ⟨-1 / r, hne2, hunit _ hm, Or.inl ?_⟩
      have : -1 / r * c0 = (1 / r) * (-c0) := by ring
      rw [this]; exact mul_pos hrinv (by linarith)
    · have hc0 : c0 = 0 := le_antisymm (not_lt.mp h0) (not_lt.mp h0')
      have hc1 : c1 ≠ 0 := by
        rcases h with h | h
        · exact absurd hc0 h
        · exact h
      by_cases h1 : 0 < c1
      · exact ⟨1 / r, hne1, hunit _ hp, Or.inr ⟨by rw [hc0]; ring, mul_pos hrinv h1⟩⟩
      · have h1' : c1 < 0 := lt_of_le_of_ne (not_lt.mp h1) hc1
        refine ⟨-1 / r, hne2, hunit _ hm, Or.inr ⟨by rw [hc0]; ring, ?_⟩⟩
        have : -1 / r * c1 = (1 / r) * (-c1) := by ring
        rw [this]; exact mul_pos hrinv (by linarith)

theorem result75910 : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1.H2 := by
  classical
  intro U C canon B adj hU hcap hC p hp q hq hpq
  obtain ⟨X, hX⟩ : ∃ X : (Fin 3 → ℝ) → ℝ, ∀ u, X u = u 0 / (1 - u 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin 3 → ℝ) → ℝ, ∀ u, Y u = u 1 / (1 - u 2) := ⟨_, fun _ => rfl⟩
  have ha : ∀ u ∈ U, 0 < 1 - u 2 := fun u hu => by linarith [(hU u hu).2]
  have hu0 : ∀ u ∈ U, u 0 = X u * (1 - u 2) := by
    intro u hu; rw [hX]; field_simp [(ha u hu).ne']
  have hu1 : ∀ u ∈ U, u 1 = Y u * (1 - u 2) := by
    intro u hu; rw [hY]; field_simp [(ha u hu).ne']
  have hrad : ∀ u ∈ U, (1 - u 2) * (X u ^ 2 + Y u ^ 2 + 1) = 2 := by
    intro u hu
    have hs := (hU u hu).1
    rw [hu0 u hu, hu1 u hu] at hs
    have e : (1 - u 2) * ((1 - u 2) * (X u ^ 2 + Y u ^ 2 + 1) - 2) = 0 := by linear_combination hs
    have := (mul_eq_zero.mp e).resolve_left (ha u hu).ne'
    linarith
  have hpi : ∀ u ∈ U, ∀ v ∈ U, X u = X v → Y u = Y v → u = v := by
    intro u hu v hv hx hy
    have h1 := hrad u hu
    have h2 := hrad v hv
    rw [hx, hy] at h1
    have hq : 0 < X v ^ 2 + Y v ^ 2 + 1 := by positivity
    have h3 : (1 - u 2) = (1 - v 2) := by
      have : ((1 - u 2) - (1 - v 2)) * (X v ^ 2 + Y v ^ 2 + 1) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right hq.ne'
      linarith
    have h22 : u 2 = v 2 := by linarith
    funext i
    fin_cases i
    · show u 0 = v 0
      rw [hu0 u hu, hu0 v hv, hx, h3]
    · show u 1 = v 1
      rw [hu1 u hu, hu1 v hv, hy, h3]
    · exact h22
  let j (u : Vec) : Vec := ![X u,Y u,1]
  let V := U.image j
  have inj : Set.InjOn j U := fun u hu v hv h => hpi u hu v hv (congrFun h 0) (congrFun h 1)
  have sz : V.card = U.card := Finset.card_image_of_injOn inj
  have ji (x) (hx : x ∈ U) (w : Vec) : dot w (j x)=0 ↔
      w 0*x 0+w 1*x 1+w 2*(1-x 2)=0 := by
    change w 0*X x+w 1*Y x+w 2*1=0 ↔ _
    rw [hu0 x hx,hu1 x hx]
    constructor
    · intro hh; linear_combination (1-x 2)*hh
    · intro hh
      have hh' : (w 0*X x+w 1*Y x+w 2*1)*(1-x 2)=0 := by linear_combination hh
      exact (mul_eq_zero.mp hh').resolve_right (ha x hx).ne'
  have cnt (w : Vec) : (V.filter (fun x => dot w x=0)).card = (B w).card :=
    (transfer U j inj _ _ (fun x hx => (ji x hx w).symm)).symm
  have nz (v) (hv : v ∈ V) : v ≠ 0 := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    intro h; exact one_ne_zero (congrFun h 2)
  have sep (v) (hv : v ∈ V) (w) (hw : w ∈ V) (ne : v ≠ w) (t : ℝ) (h : v=t • w) : False := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hw
    have h1 : 1=t*1 := congrFun h 2
    exact ne (by simpa [show t=1 by linarith] using h)
  have wcap (w : Vec) (hw : w ≠ 0) : (V.filter (fun x => dot w x=0)).card ≤ 4 := by
    by_cases h : w 0 ≠ 0 ∨ w 1 ≠ 0
    · obtain ⟨t,ht,hunit,hsg⟩ := normalize2 _ _ h
      have hh := hcap (t • w) ⟨hunit,hsg⟩
      rw [← cnt] at hh
      simpa [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_add,ht] using hh
    · push Not at h
      have h2 : w 2 ≠ 0 := by intro he; apply hw; funext i; fin_cases i <;> simp [h.1,h.2,he]
      have emp : V.filter (fun x => dot w x=0) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro x hx
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
        simpa [dot,j,h.1,h.2] using h2
      simp [emp]
  have four (w) (hw : w ∈ C) : w ≠ 0 ∧ (V.filter (fun x => dot w x=0)).card=4 := by
    obtain ⟨⟨hn,_⟩,hc⟩ := hC w hw
    exact ⟨by rintro rfl; norm_num at hn, (cnt w).trans hc⟩
  have normalSep (w) (hw : w ∈ C) (z) (hz : z ∈ C) (hne : w ≠ z) (t : ℝ) (h : w=t • z) : False := by
    obtain ⟨⟨hw1,hws⟩,_⟩ := hC w hw
    obtain ⟨⟨hz1,hzs⟩,_⟩ := hC z hz
    rw [h] at hw1 hws
    change (t*z 0)^2+(t*z 1)^2=1 at hw1
    have hsq : t^2=1 := by linear_combination hw1 - t^2*hz1
    have hs : t=1 ∨ t= -1 := by rcases sq_eq_one_iff.mp hsq with h|h <;> tauto
    rcases hs with rfl|rfl
    · exact hne (by simpa using h)
    · simp only [Pi.smul_apply, smul_eq_mul,neg_one_mul] at hws
      rcases hws with s|⟨s,u⟩ <;> rcases hzs with k|⟨k,r⟩ <;> linarith
  obtain ⟨H,P,L,hHsub,hh,hp1,hp2,hl,haxes,hgraphs,hfull⟩ :=
    paired V C (j p) (j q) nz sep wcap four normalSep (Finset.mem_image_of_mem _ hp)
      (Finset.mem_image_of_mem _ hq) (fun h => hpq (inj hp hq h))
  let T := U.filter (fun x => j x ∈ H)
  have hT : T.card ≤ H.card := Finset.card_le_card_of_injOn j
    (fun _ hx => (Finset.mem_filter.mp hx).2) (inj.mono (Finset.filter_subset ..))
  refine ⟨T,P,L,hT.trans hh,sz ▸ hp1,sz ▸ hp2,?_,haxes,hgraphs,hfull⟩
  apply le_trans (Finset.card_le_card ?_) hl
  intro w hw
  obtain ⟨hwC,hd,hmarks⟩ := Finset.mem_filter.mp hw
  refine Finset.mem_filter.mpr ⟨hwC,?_,?_⟩
  · intro y hy hz
    by_cases hv : y ∈ V
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.disjoint_left.mp hd (Finset.mem_filter.mpr ⟨hx,(ji x hx w).mp hz⟩)
        (Finset.mem_filter.mpr ⟨hx,hy⟩)
    · -- The construction chooses the exception set inside V.
      exact False.elim (hv (hHsub hy))
  · apply le_trans hmarks
    apply Finset.card_le_card_of_injOn j
    · intro x hx
      obtain ⟨hxB,hpx,hqx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxU,hxw⟩ := Finset.mem_filter.mp hxB
      have star (c) (hc : c ∈ U) (hcx : adj c x) : ∃ z ∈ C, dot z (j c)=0 ∧ dot z (j x)=0 := by
        obtain ⟨_,z,hz,h1,h2⟩ := hcx
        exact ⟨z,hz,(ji c hc z).mpr (Finset.mem_filter.mp h1).2,(ji x hxU z).mpr (Finset.mem_filter.mp h2).2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxU,(ji x hxU w).mpr hxw,star p hp hpx,star q hq hqx⟩
    · exact inj.mono ((Finset.filter_subset ..).trans (Finset.filter_subset ..))

end TwoChart

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1.H2 := TwoChart.result75910
