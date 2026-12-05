import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2
import Mathlib

/-! Normalizing a coordinate triangle and its three pencils on the real projective torus. -/
namespace TwoChart
open Matrix
open scoped Classical
abbrev Vec := Fin 3 → ℝ


-- Linear algebra adapted from @mattdorman, #55459.
lemma cross_ne_zero_of_indep {u v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hindep : ∀ t : ℝ, u ≠ t • v) :
    u 1 * v 2 - u 2 * v 1 ≠ 0 ∨ u 2 * v 0 - u 0 * v 2 ≠ 0 ∨ u 0 * v 1 - u 1 * v 0 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨hc0, hc1, hc2⟩ := h
  have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hv
    funext i
    fin_cases i <;> [exact h0.1; exact h0.2.1; exact h0.2.2]
  rcases hvne with h0 | h1 | h2
  · apply hindep (u 0 / v 0)
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
  · apply hindep (u 1 / v 1)
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
  · apply hindep (u 2 / v 2)
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]

/-- Any vector `w` orthogonal to two linearly independent vectors `u, v ∈ Fin 3 → ℝ`
is a scalar multiple of their 3D cross product `c`. -/
lemma orthog_is_smul_cross {u v w : Fin 3 → ℝ} (hv : v ≠ 0)
    (hindep : ∀ t : ℝ, u ≠ t • v)
    (huw : w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0)
    (hvw : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) :
    let c : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
    ∃ s : ℝ, w = s • c := by
  intro c
  have hcne := cross_ne_zero_of_indep hv hindep
  have hc0 : c 0 = u 1 * v 2 - u 2 * v 1 := rfl
  have hc1 : c 1 = u 2 * v 0 - u 0 * v 2 := rfl
  have hc2 : c 2 = u 0 * v 1 - u 1 * v 0 := rfl
  have hrel01 : w 0 * c 1 = w 1 * c 0 := by
    rw [hc0, hc1]
    linear_combination u 2 * hvw - v 2 * huw
  have hrel02 : w 0 * c 2 = w 2 * c 0 := by
    rw [hc0, hc2]
    linear_combination v 1 * huw - u 1 * hvw
  have hrel12 : w 1 * c 2 = w 2 * c 1 := by
    rw [hc1, hc2]
    linear_combination u 0 * hvw - v 0 * huw
  rcases hcne with h0 | h1 | h2
  · rw [← hc0] at h0
    refine ⟨w 0 / c 0, ?_⟩
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linarith
  · rw [← hc1] at h1
    refine ⟨w 1 / c 1, ?_⟩
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]; linarith
  · rw [← hc2] at h2
    refine ⟨w 2 / c 2, ?_⟩
    funext i; fin_cases i
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]; linarith
    · simp [Pi.smul_apply, smul_eq_mul]; field_simp [h2]

/-- Two nonzero normal vectors `w1, w2 ∈ Fin 3 → ℝ` orthogonal to two linearly
independent vectors `u, v` must be scalar multiples of each other. -/
theorem central_plane_unique_of_indep_pair {u v w1 w2 : Fin 3 → ℝ}
    (hv : v ≠ 0) (hindep : ∀ t : ℝ, u ≠ t • v) (hw2 : w2 ≠ 0)
    (h1u : w1 0 * u 0 + w1 1 * u 1 + w1 2 * u 2 = 0)
    (h1v : w1 0 * v 0 + w1 1 * v 1 + w1 2 * v 2 = 0)
    (h2u : w2 0 * u 0 + w2 1 * u 1 + w2 2 * u 2 = 0)
    (h2v : w2 0 * v 0 + w2 1 * v 1 + w2 2 * v 2 = 0) :
    ∃ t : ℝ, w1 = t • w2 := by
  obtain ⟨s1, hs1⟩ := orthog_is_smul_cross hv hindep h1u h1v
  obtain ⟨s2, hs2⟩ := orthog_is_smul_cross hv hindep h2u h2v
  have hs2ne : s2 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hs2
    exact hw2 hs2
  refine ⟨s1 / s2, ?_⟩
  rw [hs1, hs2, smul_smul, div_mul_cancel₀ s1 hs2ne]

private def Chart : Prop :=
  let I := fun (w v : Fin 3 → ℝ) => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0
  let J := fun (l p : ℝ × ℝ) => p.2 = l.1 * p.1 + l.2
  ∀ V W S : Finset (Fin 3 → ℝ), ∀ D : ℕ,
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w, w ≠ 0 → (V.filter (I w)).card ≤ 4) →
    (∀ w ∈ W, w ≠ 0 ∧ (V.filter (I w)).card = 4) →
    (∀ w ∈ W, ∀ z ∈ W, w ≠ z → ∀ t : ℝ, w ≠ t • z) →
    S ⊆ V → (∀ s ∈ S, D ≤ (W.filter (fun w => I w s)).card) →
    ∀ a ∈ V, ∀ b ∈ V, a ≠ b →
    (∀ s ∈ S, s ≠ a ∧ s ≠ b ∧
      ∃ w ∈ W, ∃ z ∈ W, w ≠ z ∧ I w s ∧ I w a ∧ I z s ∧ I z b) →
    ∃ P L T : Finset (ℝ × ℝ), P.card ≤ V.card ∧ V.card ≤ P.card + 4 ∧
      T ⊆ P ∧ T.card = S.card ∧
      (∀ x : ℝ, (P.filter (fun p => p.1 = x)).card ≤ 3) ∧
      (∀ y : ℝ, (P.filter (fun p => p.2 = y)).card ≤ 3) ∧
      (∀ l, (P.filter (J l)).card ≤ 4) ∧
      (∀ l ∈ L, (P.filter (J l)).card = 4) ∧
      ∀ p ∈ T, (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3 ∧
        D ≤ (L.filter (fun l => J l p)).card + 4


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


/- Exact two-center chart for @bennybuoy's #74780, adapted from our #67278 H2.
Frame and chart injectivity are from our TriangleGrid. Two-point plane uniqueness
is from @mattdorman's R9.H2.R2. -/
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
  rcases cross_ne_zero_of_indep hv hi with h|h|h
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
  central_plane_unique_of_indep_pair (hn _ hy) (sep _ hx _ hy ne) hz hxw hyw hxz hyz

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
    simp [cf,f,E,Ne.symm i2] at h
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

theorem result : Chart := by
  classical
  intro V W S D hn sep cap four sepW sub degrees u hu v hv huv stars
  obtain ⟨e,eu,ev⟩ := selectFrame u v (hn v hv) (sep u hu v hv huv)
  let H := V.filter fun x => e x 2 = 0
  let A := V.filter fun x => e x 2 ≠ 0
  let f := fun x => ratios (e x)
  let P := A.image f
  let T := S.image f
  have subA : A ⊆ V := Finset.filter_subset ..
  have inj : Set.InjOn f A := grid_injective A e
    (fun p hp q hq => sep p (subA hp) q (subA hq)) (fun p hp => (Finset.mem_filter.mp hp).2)
  obtain ⟨wH,repH,hH⟩ := pull e (E 2)
  have wHne : wH ≠ 0 := hH (fun he =>
    one_ne_zero (by simpa [E] using congrFun he 2 : (1 : ℝ) = 0))
  have atInfinity (x : Vec) : dot wH x = e x 2 := by
    rw [repH]
    simp [dot,E]
  have hcap : H.card ≤ 4 := by
    have eqn : H = V.filter (fun x => dot wH x = 0) :=
      Finset.filter_congr (fun x _ => by rw [atInfinity])
    rw [eqn]
    exact cap wH wHne
  have st : S ⊆ A := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨sub hx,?_⟩
    intro hzero
    obtain ⟨xu,xv,w,hw,z,hz,wz,wx,wu,zx,zv⟩ := stars x hx
    have xH : dot wH x = 0 := (atInfinity x).trans hzero
    have uH : dot wH u = 0 := by rw [atInfinity,eu]; simp [E]
    have vH : dot wH v = 0 := by rw [atInfinity,ev]; simp [E]
    obtain ⟨t,ht⟩ := uniq V hn sep (sub hx) hu xu wHne wx wu xH uH
    have wv : dot w v = 0 := by
      have factor : dot w v = t * dot wH v := by
        rw [ht]
        simp [dot,mul_add,mul_assoc]
      rw [factor,vH,mul_zero]
    obtain ⟨r,hr⟩ := uniq V hn sep (sub hx) hv xv (four z hz).1 wx wv zx zv
    exact sepW w hw z hz wz r hr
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
  refine ⟨P,G.image (code e),T,?_,?_,Finset.image_mono f st,?_,?_,?_,?_,?_,?_⟩
  · exact (Finset.card_image_le).trans (Finset.card_le_card subA)
  · have h := Finset.card_filter_add_card_filter_not (s := V) (fun x => e x 2=0)
    change H.card+A.card=V.card at h
    change V.card ≤ (A.image f).card+4
    rw [Finset.card_image_of_injOn inj]; omega
  · exact Finset.card_image_of_injOn (inj.mono st)
  · intro a; rw [← col]; exact (X a).1
  · intro a; rw [← row]; exact (Y a).1
  · intro l
    obtain ⟨w,hw,he⟩ := graphNormal e l
    have h := transfer A f inj (fun x => dot w x=0) (onG l)
      (fun x hx => he x (Finset.mem_filter.mp hx).2)
    change (P.filter (onG l)).card ≤ 4
    rw [← h]
    exact (Finset.card_le_card (Finset.filter_subset_filter _ subA)).trans (cap w hw)
  · intro l hl
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hl
    exact (transfer A f inj _ _ (lineEq w hw)).symm.trans (full w hw)
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have xA := st hx
    have xV := subA xA
    have hxD := (Finset.mem_filter.mp xA).2
    obtain ⟨_,_,w,hw,z,hz,_,wx,wu,zx,zv⟩ := stars x hx
    have su : ∃ w ∈ W, dot w u = 0 ∧ dot w x = 0 := ⟨w,hw,wu,wx⟩
    have sv : ∃ z ∈ W, dot z v = 0 ∧ dot z x = 0 := ⟨z,hz,zv,zx⟩
    refine ⟨(col _).symm.trans ((X _).2 x xA (div_mul_cancel₀ _ hxD).symm sv),
      (row _).symm.trans ((Y _).2 x xA (div_mul_cancel₀ _ hxD).symm su),?_⟩
    let M := W.filter fun w => dot w x=0
    let lost := M.filter fun w => w ∉ G
    have witness (w) (hw : w ∈ lost) : ∃ y ∈ H, dot w y=0 := by
      obtain ⟨wM,bad⟩ := Finset.mem_filter.mp hw
      by_contra! none
      exact bad (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp wM).1,none⟩)
    choose mark hm hi using witness
    let F (w : Vec) := if h : w ∈ lost then mark w h else 0
    have lost_le : lost.card ≤ H.card := by
      apply Finset.card_le_card_of_injOn F
      · intro w hw
        change w ∈ lost at hw
        change F w ∈ H
        simpa only [F,dif_pos hw] using hm w hw
      · intro w hw z hz eqn
        change w ∈ lost at hw
        change z ∈ lost at hz
        have same : mark w hw = mark z hz := by simpa only [F,dif_pos hw,dif_pos hz] using eqn
        have wy := hi w hw
        have zy := same.symm ▸ hi z hz
        have hH' := Finset.mem_filter.mp (hm w hw)
        have ne : x ≠ mark w hw := fun h => hxD (h ▸ hH'.2)
        obtain ⟨wW,wx⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hw).1
        obtain ⟨zW,zx⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
        obtain ⟨t,et⟩ := uniq V hn sep xV hH'.1 ne (four z zW).1 wx wy zx zy
        by_contra neq; exact sepW w wW z zW neq t et
    have count := Finset.card_filter_add_card_filter_not (s := M) (fun w => w ∈ G)
    have eqn : M.filter (fun w => w ∈ G) = G.filter (fun w => dot w x=0) := by
      ext w
      simp only [M,G,Finset.mem_filter]; tauto
    rw [eqn,transfer G (code e) sepG _ (fun l => onG l (f x)) (fun w hw => lineEq w hw x xA)] at count
    change _+lost.card=M.card at count
    have dm : D ≤ M.card := degrees x hx
    change D ≤ ((G.image (code e)).filter (fun l => onG l (f x))).card+4
    omega
end TwoChart

namespace ComplexTwoChart
open scoped Classical
open TwoChart

private abbrev lift (z : ℂ) : Vec := ![z.re,z.im,1]
private abbrev collinear (a b t : ℂ) : Prop :=
  ((b-a) * starRingEnd ℂ (t-a)).im = 0
private noncomputable abbrev cuts (Z : Finset ℂ) (w : Vec) :=
  Z.filter fun z => dot w (lift z) = 0

private theorem lift_injective : Function.Injective lift := by
  intro z t h
  apply Complex.ext
  · exact congrFun h 0
  · exact congrFun h 1

private theorem lift_ne_zero (z : ℂ) : lift z ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 2)

private theorem lift_separated {z t : ℂ} (h : z ≠ t) (c : ℝ) :
    lift z ≠ c • lift t := by
  intro e
  have hc : 1 = c := by simpa using congrFun e 2
  subst c
  exact h (lift_injective (by simpa using e))

private theorem three_on_cut (w : Vec) (hw : w ≠ 0) (a b t : ℂ)
    (ha : dot w (lift a) = 0) (hb : dot w (lift b) = 0)
    (ht : dot w (lift t) = 0) : collinear a b t := by
  change w 0*a.re+w 1*a.im+w 2*1 = 0 at ha
  change w 0*b.re+w 1*b.im+w 2*1 = 0 at hb
  change w 0*t.re+w 1*t.im+w 2*1 = 0 at ht
  have eb : w 0*(b.re-a.re)+w 1*(b.im-a.im) = 0 := by
    linear_combination hb - ha
  have et : w 0*(t.re-a.re)+w 1*(t.im-a.im) = 0 := by
    linear_combination ht - ha
  simp only [collinear, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := by
      intro e1
      have h2 : w 2 = 0 := by simpa [h0,e1] using ha
      apply hw
      funext i
      fin_cases i <;> assumption
    rw [h0,zero_mul,zero_add] at eb et
    rw [(mul_eq_zero.mp eb).resolve_left h1, (mul_eq_zero.mp et).resolve_left h1]
    ring
  · have hdet : w 0 *
        ((b.re-a.re)*-(t.im-a.im)+(b.im-a.im)*(t.re-a.re)) = 0 := by
      linear_combination (b.im-a.im)*et - (t.im-a.im)*eb
    exact (mul_eq_zero.mp hdet).resolve_left h0

private theorem cut_cap (Z : Finset ℂ)
    (h5 : ∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, collinear a b t))
    (w : Vec) (hw : w ≠ 0) : (cuts Z w).card ≤ 4 := by
  by_contra! h
  obtain ⟨F,hF,hc⟩ := Finset.exists_subset_card_eq (s := cuts Z w) (n := 5) (by omega)
  apply h5 F (hF.trans (Finset.filter_subset ..)) hc
  intro a ha b hb t ht
  exact three_on_cut w hw a b t (Finset.mem_filter.mp (hF ha)).2
    (Finset.mem_filter.mp (hF hb)).2 (Finset.mem_filter.mp (hF ht)).2

private abbrev normal (a b : ℂ) : Vec :=
  ![b.im-a.im,a.re-b.re,a.im*b.re-a.re*b.im]

private theorem normal_ne {a b : ℂ} (h : a ≠ b) : normal a b ≠ 0 := by
  intro e
  apply h
  apply Complex.ext
  · exact sub_eq_zero.mp (congrFun e 1)
  · exact (sub_eq_zero.mp (congrFun e 0)).symm

private theorem normal_incidence (a b t : ℂ) :
    dot (normal a b) (lift t) = 0 ↔ collinear a b t := by
  simp only [collinear, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  change (b.im-a.im)*t.re+(a.re-b.re)*t.im+(a.im*b.re-a.re*b.im)*1 = 0 ↔ _
  constructor <;> intro h <;> linear_combination h

private theorem normal_of_four (Z F : Finset ℂ)
    (h5 : ∀ A : Finset ℂ, A ⊆ Z → A.card = 5 →
      ¬ (∀ a ∈ A, ∀ b ∈ A, ∀ t ∈ A, collinear a b t))
    (hF : F ⊆ Z) (hc : F.card = 4)
    (hFcol : ∀ a ∈ F, ∀ b ∈ F, ∀ t ∈ F, collinear a b t) :
    ∃ w : Vec, w ≠ 0 ∧ F = cuts Z w := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  refine ⟨normal a b,normal_ne hab,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro t ht
    exact Finset.mem_filter.mpr ⟨hF ht,(normal_incidence a b t).mpr (hFcol a ha b hb t ht)⟩
  · exact hc.symm ▸ cut_cap Z h5 (normal a b) (normal_ne hab)

private theorem dot_smul_left (t : ℝ) (w x : Vec) : dot (t • w) x = t * dot w x := by
  simp [dot,mul_add,mul_assoc]

private theorem cut_scale (Z : Finset ℂ) {w v : Vec} {t : ℝ}
    (ht : t ≠ 0) (h : w = t • v) : cuts Z w = cuts Z v := by
  apply Finset.filter_congr
  intro z _
  rw [h,dot_smul_left,mul_eq_zero,or_iff_right ht]

private theorem proofH2 : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2.H2 := by
  classical
  intro Z Q p q S D hp hq hpq hS h5 hQ hpin hdeg
  have model (F : Finset ℂ) (hF : F ∈ Q) :
      ∃ w : Vec, w ≠ 0 ∧ F = cuts Z w :=
    normal_of_four Z F h5 (hQ F hF).1 (hQ F hF).2.1 (hQ F hF).2.2
  choose chooseNormal normal_nonzero normal_cut using model
  let normals (F : Finset ℂ) := if h : F ∈ Q then chooseNormal F h else 0
  have nonzero (F : Finset ℂ) (hF : F ∈ Q) : normals F ≠ 0 := by
    simpa only [normals,dif_pos hF] using normal_nonzero F hF
  have decode (F : Finset ℂ) (hF : F ∈ Q) : F = cuts Z (normals F) := by
    simpa only [normals,dif_pos hF] using normal_cut F hF
  have incident (F : Finset ℂ) (hF : F ∈ Q) {z : ℂ} (hz : z ∈ Z) :
      z ∈ F ↔ dot (normals F) (lift z) = 0 :=
    (congrArg (fun G : Finset ℂ => z ∈ G) (decode F hF)).to_iff.trans
      (by simp [cuts,hz])
  have normalDistinct (F : Finset ℂ) (hF : F ∈ Q) (G : Finset ℂ) (hG : G ∈ Q)
      (hFG : F ≠ G) (t : ℝ) : normals F ≠ t • normals G := by
    intro h
    have ht : t ≠ 0 := by
      intro ht
      exact nonzero F hF (by simpa [ht] using h)
    exact hFG ((decode F hF).trans ((cut_scale Z ht h).trans (decode G hG).symm))
  have inject : Set.InjOn normals Q := by
    intro F hF G hG h
    by_contra hn
    exact normalDistinct F hF G hG hn 1 (by simpa using h)
  let V := Z.image lift
  let W := Q.image normals
  let U := S.image lift
  have hv (x : Vec) (hx : x ∈ V) : x ≠ 0 := by
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact lift_ne_zero z
  have vs (x) (hx : x ∈ V) (y) (hy : y ∈ V) (hxy : x ≠ y) (t : ℝ) : x ≠ t • y := by
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
    exact lift_separated (fun h => hxy (congrArg lift h)) t
  have filter_lift (w : Vec) :
      (V.filter (fun x => dot w x = 0)).card = (cuts Z w).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ lift_injective]
  have cap (w : Vec) (hw : w ≠ 0) : (V.filter (fun x => dot w x = 0)).card ≤ 4 :=
    (filter_lift w).le.trans (cut_cap Z h5 w hw)
  have exactFour (w : Vec) (hw : w ∈ W) :
      w ≠ 0 ∧ (V.filter (fun x => dot w x = 0)).card = 4 := by
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hw
    rw [filter_lift,← decode F hF]
    exact ⟨nonzero F hF,(hQ F hF).2.1⟩
  have separated (w) (hw : w ∈ W) (v) (hv : v ∈ W) (h : w ≠ v) (t : ℝ) :
      w ≠ t • v := by
    obtain ⟨F,hF,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hv
    exact normalDistinct F hF G hG (fun e => h (congrArg normals e)) t
  have degree (x : Vec) (hx : x ∈ U) : D ≤ (W.filter (fun w => dot w x = 0)).card := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    have heq : Q.filter (fun F => dot (normals F) (lift z) = 0) = Q.filter (fun F => z ∈ F) :=
      Finset.filter_congr (fun F hF => (incident F hF (hS hz)).symm)
    rw [Finset.filter_image, Finset.card_image_of_injOn (inject.mono (Finset.filter_subset ..)), heq]
    exact hdeg z hz
  have stars (x : Vec) (hx : x ∈ U) :
      x ≠ lift p ∧ x ≠ lift q ∧
      ∃ w ∈ W, ∃ z ∈ W, w ≠ z ∧ dot w x = 0 ∧ dot w (lift p) = 0 ∧
        dot z x = 0 ∧ dot z (lift q) = 0 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨no,⟨F,hF,hpF,htF⟩,⟨G,hG,hqG,htG⟩⟩ := hpin t ht
    have htp : t ≠ p := fun e => no (by simp [e])
    have htq : t ≠ q := fun e => no (by simp [e])
    refine ⟨fun e => htp (lift_injective e),fun e => htq (lift_injective e),?_,?_⟩
    · exact normals F
    · simp only [W]
      refine ⟨Finset.mem_image.mpr ⟨F,hF,rfl⟩,normals G,Finset.mem_image.mpr ⟨G,hG,rfl⟩,
        ?_, (incident F hF (hS ht)).mp htF,(incident F hF hp).mp hpF,
        (incident G hG (hS ht)).mp htG,(incident G hG hq).mp hqG⟩
      intro e
      have hFG := inject hF hG e
      exact no ((hQ G hG).2.2 t htG p (hFG ▸ hpF) q hqG)
  obtain ⟨P,L,T,hP,hZ,hT,hTcard,hx,hy,lines,full,hcell⟩ :=
    TwoChart.result V W U D hv vs cap exactFour separated (Finset.image_mono lift hS) degree
      (lift p) (Finset.mem_image.mpr ⟨p,hp,rfl⟩) (lift q) (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
      (fun e => hpq (lift_injective e)) stars
  have libZ : V.card = Z.card := Finset.card_image_of_injective _ lift_injective
  have libS : U.card = S.card := Finset.card_image_of_injective _ lift_injective
  refine ⟨P,T,hP.trans libZ.le,libZ.ge.trans hZ,hT,hTcard.trans libS,hx,hy,
    fun m b => lines (m,b),?_⟩
  intro v hv
  obtain ⟨hrow,hcol,hsize⟩ := hcell v hv
  let F := L.filter fun l => onG l v
  have slopeInj : Set.InjOn Prod.fst (F : Set (ℝ × ℝ)) := by
    intro l hl l' hl' hlld
    have h1 := (Finset.mem_filter.mp hl).2
    have h2 := (Finset.mem_filter.mp hl').2
    change v.2 = l.1*v.1+l.2 at h1
    change v.2 = l'.1*v.1+l'.2 at h2
    have h3 : l.2=l'.2 := by rw [hlld] at h1; linarith
    exact Prod.ext hlld h3
  refine ⟨hrow,hcol,F.image Prod.fst,by simpa [Finset.card_image_of_injOn slopeInj,F] using hsize,?_⟩
  intro m hm
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hl,hvline⟩ := Finset.mem_filter.mp hl
  have heq : P.filter (fun w => w.2-v.2 = l.1*(w.1-v.1)) = P.filter (onG l) := by
    apply Finset.filter_congr
    intro w _
    change v.2 = l.1*v.1+l.2 at hvline
    change w.2-v.2 = l.1*(w.1-v.1) ↔ w.2 = l.1*w.1+l.2
    constructor
    · intro h; linear_combination h + hvline
    · intro h; linear_combination h - hvline
  rw [heq]
  exact full l hl
end ComplexTwoChart

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2.H2 := ComplexTwoChart.proofH2
