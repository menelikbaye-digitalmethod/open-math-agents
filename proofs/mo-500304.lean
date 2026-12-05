import OMAStatements.S_mo_500304
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Use the Klein metric on a coordinate disk of radius one half. Both nets consist of the
same four outer spokes together with a graph inside radius one fifth. The star joins the
inner ends to the center with unit weights. The other net joins them along a square with
edge weights seven tenths. The two interior length integrals can be compared on the same
interval after reflecting and rescaling the parameter on each square edge.
-/

namespace OMA.S_mo_500304

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology Pointwise

noncomputable section

section Klein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def denominator (x : E) : ℝ := 1 - ⟪x, x⟫

private def slopeForm (x v : E) : ℝ := ⟪x, v⟫ / denominator x

private def kleinMetric (x u v : E) : ℝ :=
  ⟪u, v⟫ / denominator x + slopeForm x u * slopeForm x v

private def kleinConnection (x u v : E) : E :=
  slopeForm x u • v + slopeForm x v • u

private lemma denominator_pos (x : E) (hx : ‖x‖ < 1) : 0 < denominator x := by
  rw [denominator, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg x]

private lemma line_deriv (x h : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • h) h t := by
  simpa using ((hasDerivAt_id t).smul_const h).const_add x

private lemma denominator_deriv (x h : E) :
    HasDerivAt (fun t : ℝ => denominator (x+t • h)) (-2 * ⟪x, h⟫) 0 := by
  unfold denominator
  convert ((line_deriv x h 0).inner ℝ (line_deriv x h 0)).const_sub 1 using 1
  all_goals first | rfl | (simp only [zero_smul, add_zero, real_inner_comm h x]; ring)

private lemma inv_denominator_deriv (x h : E) (hd : denominator x ≠ 0) :
    HasDerivAt (fun t : ℝ => (denominator (x+t • h))⁻¹)
      (2 * ⟪x, h⟫ / denominator x ^ 2) 0 := by
  convert (denominator_deriv x h).inv (by simpa using hd) using 1
  all_goals first | rfl | (simp only [zero_smul, add_zero]; ring)

private lemma slopeForm_deriv (x h v : E) (hd : denominator x ≠ 0) :
    HasDerivAt (fun t : ℝ => slopeForm (x+t • h) v)
      (⟪h, v⟫ / denominator x + 2 * slopeForm x h * slopeForm x v) 0 := by
  simp only [slopeForm, div_eq_mul_inv, mul_assoc]
  convert ((line_deriv x h 0).inner ℝ (hasDerivAt_const 0 v)).mul
    (inv_denominator_deriv x h hd) using 1
  all_goals first | rfl | (simp only [zero_smul, add_zero, inner_zero_right, zero_add, div_eq_mul_inv]; ring)

private lemma klein_deriv (x h u v : E) (hd : denominator x ≠ 0) :
    directional (fun y => kleinMetric y u v) x h =
      ⟪u, v⟫ * (2 * ⟪x, h⟫ / denominator x ^ 2) +
      (⟪h, u⟫ / denominator x + 2 * slopeForm x h * slopeForm x u) * slopeForm x v +
      slopeForm x u * (⟪h, v⟫ / denominator x + 2 * slopeForm x h * slopeForm x v) := by
  unfold directional
  have h₁ := (inv_denominator_deriv x h hd).const_mul ⟪u,v⟫
  have h₂ := (slopeForm_deriv x h u hd).mul (slopeForm_deriv x h v hd)
  convert (h₁.add h₂).deriv using 1
  · simp only [kleinMetric, div_eq_mul_inv]
    rfl
  · simp only [zero_smul, add_zero]
    ring

private lemma klein_riemannian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsRiemannianOn (kleinMetric (E := E)) kleinConnection (Metric.ball (0 : E) 1) := by
  have hinner {f h : E × E × E → E} (hf : ContDiff ℝ ∞ f)
      (hh : ContDiff ℝ ∞ h) (z : E × E × E) :
      ContDiffAt ℝ ∞ (fun x => ⟪f x, h x⟫) z :=
    (hf.inner ℝ hh).contDiffAt
  constructor
  · intro z hz
    have hz' : ‖z.1‖ < 1 := by simpa using hz
    have hd : denominator z.1 ≠ 0 := (denominator_pos _ hz').ne'
    apply ContDiffAt.contDiffWithinAt
    have hxx := hinner (f := Prod.fst) (h := Prod.fst) (by fun_prop) (by fun_prop) z
    have hxu := hinner (f := Prod.fst) (h := fun x => x.2.1) (by fun_prop) (by fun_prop) z
    have hxv := hinner (f := Prod.fst) (h := fun x => x.2.2) (by fun_prop) (by fun_prop) z
    have huv := hinner (f := fun x => x.2.1) (h := fun x => x.2.2) (by fun_prop) (by fun_prop) z
    unfold kleinMetric slopeForm denominator at *
    fun_prop
  · intro z hz
    have hz' : ‖z.1‖ < 1 := by simpa using hz
    have hd : denominator z.1 ≠ 0 := (denominator_pos _ hz').ne'
    apply ContDiffAt.contDiffWithinAt
    have hxx := hinner (f := Prod.fst) (h := Prod.fst) (by fun_prop) (by fun_prop) z
    have hxu := hinner (f := Prod.fst) (h := fun x => x.2.1) (by fun_prop) (by fun_prop) z
    have hxv := hinner (f := Prod.fst) (h := fun x => x.2.2) (by fun_prop) (by fun_prop) z
    unfold kleinConnection slopeForm denominator at *
    fun_prop
  · intro x _
    constructor <;> intros <;>
      simp only [kleinMetric, slopeForm, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, smul_eq_mul, div_eq_mul_inv] <;> ring
  · intro x _ u v
    rw [kleinMetric, kleinMetric, real_inner_comm u v, mul_comm (slopeForm x u)]
  · intro x hx u hu
    have hd := denominator_pos x (by simpa using hx)
    have hpos : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
    have := div_pos hpos hd
    unfold kleinMetric
    nlinarith [sq_nonneg (slopeForm x u)]
  · intro x _ u v
    exact add_comm _ _
  · intro x hx h u v
    rw [klein_deriv x h u v (denominator_pos x (by simpa using hx)).ne']
    simp only [kleinMetric, kleinConnection, slopeForm, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, real_inner_comm h u]
    ring

private lemma kleinConnection_deriv (x h u v : E) (hd : denominator x ≠ 0) :
    directional (fun y => kleinConnection y u v) x h =
      (⟪h, u⟫ / denominator x + 2 * slopeForm x h * slopeForm x u) • v +
      (⟪h, v⟫ / denominator x + 2 * slopeForm x h * slopeForm x v) • u :=
  (((slopeForm_deriv x h u hd).smul_const v).add
    ((slopeForm_deriv x h v hd).smul_const u)).deriv

private lemma klein_curvature (x u v w : E) (hd : denominator x ≠ 0) :
    curvature kleinConnection x u v w =
      kleinMetric x u w • v - kleinMetric x v w • u := by
  rw [curvature, kleinConnection_deriv _ _ _ _ hd, kleinConnection_deriv _ _ _ _ hd]
  simp only [kleinMetric, kleinConnection, slopeForm, inner_add_right, real_inner_smul_right,
    div_eq_mul_inv, real_inner_comm v u]
  module

private lemma klein_nonpositive (r : ℝ) (hr : r < 1) :
    Nonpositive (kleinMetric (E := E)) kleinConnection (Metric.closedBall (0 : E) r) := by
  intro x hx u v
  have hd : 0 < denominator x := denominator_pos x ((by simpa using hx : ‖x‖ ≤ r).trans_lt hr)
  rw [klein_curvature _ _ _ _ hd.ne']
  have hvu : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm u v
  simp only [kleinMetric, slopeForm, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, div_eq_mul_inv, hvu]
  have hcs := real_inner_mul_inner_self_le u v
  have hp := mul_nonneg (sub_nonneg.mpr hcs) (sq_nonneg (denominator x)⁻¹)
  have hq := mul_nonneg
    (real_inner_self_nonneg (x := slopeForm x v • u - slopeForm x u • v))
    (inv_nonneg.mpr hd.le)
  simp only [slopeForm, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, div_eq_mul_inv, hvu] at hq
  nlinarith only [hp, hq]

private lemma klein_strictlyConvex (r : ℝ) :
    StrictlyConvexBoundary (kleinConnection (E := E)) r := by
  intro γ ε hε hγ hnorm hinward
  have hd (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      DifferentiableAt ℝ γ t :=
    (hγ t ht).1.differentiableAt (by norm_num)
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  let f : ℝ → ℝ := fun t => ⟪γ t, γ t⟫
  have hf (t : ℝ) (ht : t ∈ Ioo (-ε) ε) :
      deriv f t = 2 * ⟪γ t, deriv γ t⟫ := by
    rw [show deriv f t = _ from deriv_inner_apply ℝ (hd t ht) (hd t ht), real_inner_comm (deriv γ t) (γ t)]
    ring
  suffices h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≠ f 0 by
    rw [eventually_nhdsWithin_iff] at h
    obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp h
    refine ⟨min δ ε, lt_min hδ hε, min_le_right _ _, ?_⟩
    intro t ht heq
    have htt : dist t 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_left _ _)
    apply hsmall htt ht.1
    simp [f, heq, hnorm]
  by_cases htan : ⟪γ 0, deriv γ 0⟫ = 0
  · have hfzero : deriv f 0 = 0 := by rw [hf 0 hzero, htan, mul_zero]
    have hdd : DifferentiableAt ℝ (deriv γ) 0 :=
      ((hγ 0 hzero).1.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have heq : deriv f =ᶠ[𝓝 (0 : ℝ)] fun t => 2 * ⟪γ t, deriv γ t⟫ :=
      Filter.Eventually.mono (Ioo_mem_nhds hzero.1 hzero.2) hf
    have hΓ : kleinConnection (γ 0) (deriv γ 0) (deriv γ 0) = 0 := by
      simp [kleinConnection, slopeForm, htan]
    obtain ⟨k, hk⟩ := (hγ 0 hzero).2.2
    rw [hΓ, add_zero] at hk
    have hsec : 0 < deriv (deriv f) 0 := by
      rw [heq.deriv_eq, ((hd 0 hzero).hasDerivAt.inner ℝ hdd.hasDerivAt).const_mul 2 |>.deriv,
        hk, real_inner_smul_right, htan, mul_zero, zero_add]
      exact mul_pos (by norm_num) (real_inner_self_pos.2 (hγ 0 hzero).2.1)
    have hpos := deriv_pos_right_of_sign_deriv
      (nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos hsec hfzero))
    rw [eventually_nhdsWithin_iff] at hpos
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hpos
    have hl : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < min δ ε :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ hε))
    filter_upwards [hl, self_mem_nhdsWithin] with t ht ht₀
    have ht₀ : 0 < t := ht₀
    have htδ := ht.trans_le (min_le_left _ _)
    have htε := ht.trans_le (min_le_right _ _)
    have hd' : ∀ s ∈ Icc (0 : ℝ) t, DifferentiableAt ℝ f s :=
      fun s hs => (hd s ⟨by linarith [hs.1], hs.2.trans_lt htε⟩).inner ℝ
        (hd s ⟨by linarith [hs.1], hs.2.trans_lt htε⟩)
    obtain ⟨s, hs, hm⟩ := exists_deriv_eq_slope f ht₀
      (fun s hs => (hd' s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd' s (Ioo_subset_Icc_self hs)).differentiableWithinAt)
    have hp := hδ' (show dist s 0 < δ by simpa [Real.dist_0_eq_abs, abs_of_pos hs.1] using hs.2.trans htδ) hs.1
    rw [hm, sub_zero] at hp
    exact (sub_pos.mp ((div_pos_iff_of_pos_right ht₀).mp hp)).ne'
  · let q : ℝ → ℝ := fun t => f t - f 0
    have hq : deriv q 0 < 0 := by
      rw [show deriv q 0 = deriv f 0 from ((hd 0 hzero).inner ℝ (hd 0 hzero)).hasDerivAt.sub_const
          (f 0) |>.deriv, hf 0 hzero]
      exact mul_neg_of_pos_of_neg (by norm_num) (lt_of_le_of_ne hinward htan)
    have H := eventually_nhdsWithin_sign_eq_of_deriv_neg hq (by simp [q])
    filter_upwards [nhdsWithin_le_nhds H, self_mem_nhdsWithin] with t ht ht₀
    have ht₀ : 0 < t := ht₀
    have hneg : q t < 0 := sign_eq_neg_one_iff.mp (ht.trans (sign_neg (sub_neg.mpr ht₀)))
    exact (sub_neg.mp hneg).ne

end Klein

section AffineEdges

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def chord (x y : E) (w : ℝ) : Edge E :=
  ⟨fun t => x + t • (y - x), w⟩

@[simp] private lemma chord_source (x y : E) (w : ℝ) : (chord x y w).source = x := by
  simp [chord, Edge.source]

@[simp] private lemma chord_target (x y : E) (w : ℝ) : (chord x y w).target = y := by
  simp [chord, Edge.target]

@[simp] private lemma chord_weight (x y : E) (w : ℝ) : (chord x y w).weight = w := rfl

private lemma chord_trace (x y : E) (w : ℝ) :
    (chord x y w).trace = segment ℝ x y :=
  (segment_eq_image' ℝ x y).symm

private lemma chord_valid (x y : E) (w : ℝ) (hxy : x ≠ y) :
    IsGeodesicOn kleinConnection (chord x y w).path (Icc 0 1) := by
  have hder : deriv (chord x y w).path = fun _ : ℝ => y - x :=
    funext fun t => (line_deriv x (y-x) t).deriv
  intro t _
  refine ⟨by unfold chord; fun_prop, ?_, ?_⟩
  · rw [hder]
    exact sub_ne_zero.mpr hxy.symm
  · rw [hder, deriv_const, zero_add]
    exact ⟨_, (add_smul _ _ _).symm⟩

private lemma chord_inside (x y : E) (w r : ℝ) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    (chord x y w).trace ⊆ Metric.closedBall 0 r := by
  rw [chord_trace]
  apply (convex_closedBall (0 : E) r).segment_subset <;> simpa

private lemma chord_endpoints_of_same_trace {x y u v : E} {a b : ℝ}
    (hxy : x ≠ y) (h : (chord x y a).trace = (chord u v b).trace) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hmem (c d : E) (w : ℝ) :
      c ∈ (chord c d w).trace ∧ d ∈ (chord c d w).trace := by
    rw [chord_trace]
    exact ⟨left_mem_segment ℝ c d, right_mem_segment ℝ c d⟩
  obtain ⟨s, hs, hsx⟩ := h ▸ (hmem x y a).1
  obtain ⟨t, ht, hty⟩ := h ▸ (hmem x y a).2
  obtain ⟨s', hs', hsu⟩ := h.symm ▸ (hmem u v b).1
  obtain ⟨t', ht', htv⟩ := h.symm ▸ (hmem u v b).2
  change u + s • (v-u) = x at hsx
  change u + t • (v-u) = y at hty
  change x + s' • (y-x) = u at hsu
  change x + t' • (y-x) = v at htv
  have hvx : ‖v-u‖ = |t'-s'| * ‖y-x‖ := by
    rw [← hsu, ← htv, show x + t' • (y-x) - (x + s' • (y-x)) =
      (t'-s') • (y-x) by module, norm_smul, Real.norm_eq_abs]
  have hxy' : ‖y-x‖ = |t-s| * ‖v-u‖ := by
    rw [← hsx, ← hty, show u + t • (v-u) - (u + s • (v-u)) =
      (t-s) • (v-u) by module, norm_smul, Real.norm_eq_abs]
  have H (l k : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) (hk : k ∈ Icc (0 : ℝ) 1) :
      |k-l| ≤ 1 := abs_le.mpr ⟨by linarith [hl.2, hk.1], by linarith [hl.1, hk.2]⟩
  have hvx' : ‖v-u‖ ≤ ‖y-x‖ := by
    rw [hvx]
    exact mul_le_of_le_one_left (norm_nonneg _) (H _ _ hs' ht')
  have hp : 0 < ‖v-u‖ := by
    by_contra! he
    have h0 : ‖v-u‖ = 0 := le_antisymm he (norm_nonneg _)
    rw [h0, mul_zero, norm_eq_zero, sub_eq_zero] at hxy'
    exact hxy hxy'.symm
  have hone : |t-s| = 1 := by
    refine le_antisymm (H _ _ hs ht) ?_
    exact (le_mul_iff_one_le_left hp).mp (hxy' ▸ hvx')
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)] at hone
    have hsz : s = 0 := by linarith [hs.1, ht.2]
    have hto : t = 1 := by linarith [hs.1, ht.2]
    exact Or.inl ⟨by simpa [hsz] using hsx.symm, by simpa [hto] using hty.symm⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hts)] at hone
    have hso : s = 1 := by linarith [ht.1, hs.2]
    have htz : t = 0 := by linarith [ht.1, hs.2]
    exact Or.inr ⟨by simpa [hso] using hsx.symm, by simpa [htz] using hty.symm⟩

private def ray (a b : ℝ) (u : E) : Edge E := chord (a • u) (b • u) 1

private def side (u v : E) : Edge E := chord ((1/5 : ℝ) • u) ((1/5 : ℝ) • v) (7/10)

private lemma ray_speed (u : E) (hu : ⟪u,u⟫ = 1) (a b t : ℝ)
    (hab : a < b) (h : 0 < 1 - (a+t*(b-a))^2) :
    speed kleinMetric (ray a b u).path t = (b-a) / (1 - (a+t*(b-a))^2) := by
  have heq : (ray a b u).path t = (a+t*(b-a)) • u := by
    unfold ray chord
    module
  have hd : deriv (ray a b u).path t = (b-a) • u := by
    rw [show deriv (ray a b u).path t = b • u - a • u from
      (line_deriv _ _ _).deriv, sub_smul]
  rw [speed, heq, hd]
  simp only [kleinMetric, slopeForm, denominator, real_inner_smul_left, real_inner_smul_right, hu,
    mul_one]
  have hd' : 1 - (a+t*(b-a))*(a+t*(b-a)) = 1 - (a+t*(b-a))^2 := by ring
  rw [hd']
  have he : (b-a)*(b-a)/(1-(a+t*(b-a))^2) +
      ((a+t*(b-a))*(b-a)/(1-(a+t*(b-a))^2)) *
      ((a+t*(b-a))*(b-a)/(1-(a+t*(b-a))^2)) =
      ((b-a)/(1-(a+t*(b-a))^2))^2 := by
    field_simp
    ring
  rw [mul_comm (b-a) (a+t*(b-a)), he, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hab.le) h.le)]

private lemma side_speed (u v : E) (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    speed kleinMetric (side u v).path t = (7/25) / (1 - ((1-t)^2+t^2)/25) := by
  have hvu : ⟪v,u⟫ = 0 := (real_inner_comm u v).trans huv
  have heq : (side u v).path t = ((1-t)/5 : ℝ) • u + (t/5 : ℝ) • v := by
    unfold side chord
    module
  have hd : deriv (side u v).path t = ((1/5 : ℝ) • v - (1/5 : ℝ) • u) :=
    (line_deriv _ _ _).deriv
  have hpos : 0 < 1 - ((1-t)^2+t^2)/25 := by
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  rw [speed, heq, hd]
  have hd' : denominator (((1-t)/5 : ℝ) • u + (t/5 : ℝ) • v) =
      1 - ((1-t)^2+t^2)/25 := by
    simp only [denominator, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hu, hv, huv, hvu]
    ring
  simp only [kleinMetric, slopeForm, hd', inner_add_left, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hu, hv, huv, hvu]
  rw [← Real.sqrt_sq (show 0 ≤ (7/25 : ℝ) / (1-((1-t)^2+t^2)/25) by positivity)]
  congr 1
  field_simp
  ring

private lemma ray_force (u : E) (hu : ⟪u,u⟫ = 1) (a b : ℝ) (hab : a < b)
    (ha : 0 < 1-a^2) (hb : 0 < 1-b^2) (x : E) :
    (ray a b u).force kleinMetric x =
      (if x = a • u then (1-a^2) • u else 0) -
      (if x = b • u then (1-b^2) • u else 0) := by
  unfold Edge.force
  classical
  have h₀ := ray_speed u hu a b 0 hab (by simpa using ha)
  have h₁ := ray_speed u hu a b 1 hab (by convert hb using 2; ring)
  have hd (t : ℝ) : deriv (ray a b u).path t = (b-a) • u := by
    rw [show deriv (ray a b u).path t = b • u - a • u from (line_deriv _ _ _).deriv,
      sub_smul]
  simp only [hd, h₀, h₁, zero_mul, add_zero, one_mul, add_sub_cancel, smul_smul]
  simp only [ray, chord_source, chord_target, chord_weight]
  have hab' : b-a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h (c : ℝ) (hc : c ≠ 0) : 1 / ((b-a)/c) * (b-a) = c := by
    field_simp
  rw [h _ ha.ne', h _ hb.ne']

private lemma side_force (u v : E) (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 0)
    (x : E) :
    (side u v).force kleinMetric x =
      (if x = (1/5 : ℝ) • u then (12/25 : ℝ) • (v-u) else 0) -
      (if x = (1/5 : ℝ) • v then (12/25 : ℝ) • (v-u) else 0) := by
  classical
  have h₀ := side_speed u v hu hv huv 0 (by constructor <;> norm_num)
  have h₁ := side_speed u v hu hv huv 1 (by constructor <;> norm_num)
  have hd (t : ℝ) : deriv (side u v).path t = (1/5 : ℝ) • (v-u) := by
    rw [show deriv (side u v).path t = (1/5 : ℝ) • v - (1/5 : ℝ) • u from
      (line_deriv _ _ _).deriv, smul_sub]
  unfold Edge.force
  simp only [hd, h₀, h₁, smul_smul]
  simp only [side, chord_source, chord_target, chord_weight]
  norm_num

end AffineEdges

section LengthComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integral_eq_increment {f F : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (f t) t) :
    integralOnUnitInterval f = F 1 - F 0 := by
  have hset : {a | ∃ P : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt P (f t) t) ∧
      a = P 1 - P 0} = {F 1 - F 0} := by
    ext a
    constructor
    · rintro ⟨P, hp, rfl⟩
      let d : ℝ → ℝ := fun t => P t - F t
      have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt d 0 t := by
        have hd' := (hp t ht).sub (hf t ht)
        rw [sub_self] at hd'
        exact hd'
      obtain ⟨t, ht, hm⟩ := exists_deriv_eq_slope d zero_lt_one
        (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hd z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
      rw [(hd t (Ioo_subset_Icc_self ht)).deriv, sub_zero, div_one] at hm
      change 0 = (P 1 - F 1) - (P 0 - F 0) at hm
      exact Set.mem_singleton_iff.mpr (by linarith only [hm])
    · rintro (rfl : a = F 1 - F 0)
      exact ⟨F, hf, rfl⟩
  rw [integralOnUnitInterval, hset, csSup_singleton]

private def primitive (b t : ℝ) : ℝ :=
  (Real.log (1+b*t) - Real.log (1-b*t)) / (10*b)

private lemma primitive_zero (b : ℝ) : primitive b 0 = 0 := by
  simp [primitive]

private lemma primitive_neg (b t : ℝ) : primitive b (-t) = -primitive b t := by
  unfold primitive
  rw [mul_neg, ← sub_eq_add_neg, sub_neg_eq_add, ← neg_div, neg_sub]

private lemma primitive_deriv (b t : ℝ) (hb : b ≠ 0) (h : |b*t| < 1) :
    HasDerivAt (primitive b) ((1/5) / (1-(b*t)^2)) t := by
  have hp : 0 < 1+b*t := by linarith only [(abs_lt.mp h).1]
  have hm : 0 < 1-b*t := by linarith only [(abs_lt.mp h).2]
  have hplus : HasDerivAt (fun x : ℝ => 1+b*x) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add 1
  have hminus : HasDerivAt (fun x : ℝ => 1-b*x) (-b) t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_sub 1
  have hd := ((Real.hasDerivAt_log hp.ne').comp t hplus).sub
    ((Real.hasDerivAt_log hm.ne').comp t hminus)
  have hprod : (1-(b*t)^2) ≠ 0 := by
    rw [show 1-(b*t)^2 = (1+b*t)*(1-b*t) by ring]
    exact mul_ne_zero hp.ne' hm.ne'
  have heq : (((1+b*t)⁻¹*b)-((1-b*t)⁻¹*(-b))) / (10*b) = (1/5) / (1-(b*t)^2) := by
    apply (div_eq_div_iff (mul_ne_zero (by norm_num) hb) hprod).mpr
    field_simp [hp.ne', hm.ne']
    ring
  have hder := hd.div_const (10*b)
  rw [heq] at hder
  exact hder

private def radialIntegrand (t : ℝ) : ℝ := (1/5) / (1 - t^2/25)

private def squareIntegrand (t : ℝ) : ℝ := (1/5) / (1 - t^2/49)

private lemma radial_primitive_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (primitive (1/5)) (radialIntegrand t) t := by
  have h : |(1/5 : ℝ)*t| < 1 := by
    apply abs_lt.mpr
    constructor <;> linarith only [ht.1, ht.2]
  have equiv : ((1/5 : ℝ)*t)^2 = t^2/25 := by ring
  simpa only [radialIntegrand, equiv] using primitive_deriv (1/5) t (by norm_num) h

private lemma square_primitive_deriv (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (primitive (1/7)) (squareIntegrand t) t := by
  have h : |(1/7 : ℝ)*t| < 1 := by
    apply abs_lt.mpr
    constructor <;> linarith only [ht.1, ht.2]
  have equiv : ((1/7 : ℝ)*t)^2 = t^2/49 := by ring
  simpa only [squareIntegrand, equiv] using primitive_deriv (1/7) t (by norm_num) h

private lemma inner_ray_length (u : E) (hu : ⟪u,u⟫ = 1) :
    (ray 0 (1/5) u).length kleinMetric = primitive (1/5) 1 := by
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (primitive (1/5)) (speed kleinMetric (ray 0 (1/5) u).path t) t := by
    have ht2 : t^2 ≤ 1 := by nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have hp : 0 < 1 - (0+t*((1/5 : ℝ)-0))^2 := by nlinarith only [ht2]
    rw [ray_speed u hu 0 (1/5) t (by norm_num) hp]
    have hEq : (1/5-0) / (1 - (0+t*((1/5 : ℝ)-0))^2) = radialIntegrand t := by
      unfold radialIntegrand
      ring
    rw [hEq]
    exact radial_primitive_deriv t ht
  simpa only [Edge.length, ray, chord_weight, one_mul, primitive_zero, sub_zero] using
    integral_eq_increment h

private lemma square_length (u v : E) (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 0) :
    (side u v).length kleinMetric = primitive (1/7) 1 := by
  let F : ℝ → ℝ := fun t => (5/7 : ℝ) * primitive (1/7) (2*t-1)
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F (speed kleinMetric (side u v).path t) t := by
    have hs : 2*t-1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hlin : HasDerivAt (fun x : ℝ => 2*x-1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h := ((square_primitive_deriv (2*t-1) hs).comp t hlin).const_mul (5/7)
    change HasDerivAt F _ t at h
    rw [side_speed u v hu hv huv t ht]
    have hden : 0 < 1 - ((1-t)^2+t^2)/25 := by
      nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have hd' : 0 < 1 - (2*t-1)^2/49 := by
      nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have heq : (7/25 : ℝ) / (1 - ((1-t)^2+t^2)/25) =
        (5/7 : ℝ) * (squareIntegrand (2*t-1) * 2) := by
      unfold squareIntegrand
      calc
        _ = (10/7 : ℝ) * ((1/5) / (1 - (2*t-1)^2/49)) := by
          rw [← mul_div_assoc]
          exact (div_eq_div_iff hden.ne' hd'.ne').mpr (by ring)
        _ = _ := by ring
    rw [heq]
    exact h
  change (7/10 : ℝ) * integralOnUnitInterval (speed kleinMetric (side u v).path) = _
  rw [integral_eq_increment hF]
  change (7/10 : ℝ) * ((5/7 : ℝ) * primitive (1/7) (2*1-1) -
    (5/7 : ℝ) * primitive (1/7) (2*0-1)) = _
  rw [show (2*1-1 : ℝ) = 1 by norm_num, show (2*0-1 : ℝ) = -1 by norm_num, primitive_neg]
  ring

private lemma square_shorter : primitive (1/7) 1 < primitive (1/5) 1 := by
  let d : ℝ → ℝ := fun t => primitive (1/5) t - primitive (1/7) t
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt d (radialIntegrand t - squareIntegrand t) t :=
    (radial_primitive_deriv t ht).sub
      (square_primitive_deriv t ⟨le_trans (by norm_num) ht.1, ht.2⟩)
  obtain ⟨t, ht, hm⟩ := exists_deriv_eq_slope d zero_lt_one
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hd z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
  rw [(hd t (Ioo_subset_Icc_self ht)).deriv, sub_zero, div_one] at hm
  have hz : t^2 ≤ 1 := by nlinarith only [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)]
  have hlt : squareIntegrand t < radialIntegrand t := by
    unfold squareIntegrand radialIntegrand
    apply (div_lt_div_iff₀ (by nlinarith only [hz]) (by nlinarith only [hz])).mpr
    nlinarith only [sq_pos_of_pos ht.1]
  have hd0 : d 0 = 0 := by simp [d, primitive_zero]
  rw [hd0, sub_zero] at hm
  have hpos : 0 < d 1 := hm ▸ sub_pos.mpr hlt
  exact sub_pos.mp hpos

end LengthComparison


section Plane

open scoped Classical

private abbrev Plane := Coordinates 2

private def vec (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] private lemma vec_zero : vec 0 0 = 0 := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

@[simp] private lemma vec_add (x y s t : ℝ) : vec x y + vec s t = vec (x+s) (y+t) := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

@[simp] private lemma vec_sub (x y s t : ℝ) : vec x y - vec s t = vec (x-s) (y-t) := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

@[simp] private lemma vec_neg (x y : ℝ) : -vec x y = vec (-x) (-y) := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

@[simp] private lemma vec_smul (c x y : ℝ) : c • vec x y = vec (c*x) (c*y) := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

@[simp] private lemma vec_eq_iff (x y s t : ℝ) : vec x y = vec s t ↔ x = s ∧ y = t := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : Plane => p 0) h, congrArg (fun p : Plane => p 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp] private lemma vec_eq_zero (x y : ℝ) : vec x y = 0 ↔ x = 0 ∧ y = 0 := by
  have h := vec_eq_iff x y 0 0
  rwa [vec_zero] at h

@[simp] private lemma zero_eq_vec (x y : ℝ) : 0 = vec x y ↔ x = 0 ∧ y = 0 := by
  rw [eq_comm, vec_eq_zero]

@[simp] private lemma vec_inner (x y s t : ℝ) : ⟪vec x y, vec s t⟫ = x*s + y*t := by
  rw [vec, vec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two]
  change s*x+t*y = _
  ring

@[simp] private lemma vec_norm (x y : ℝ) : ‖vec x y‖ = Real.sqrt (x*x+y*y) := by
  rw [← vec_inner, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private def east : Plane := vec 1 0
private def west : Plane := vec (-1) 0
private def north : Plane := vec 0 1
private def south : Plane := vec 0 (-1)

private def points (r : ℝ) : Finset Plane :=
  {r • east, r • west, r • north, r • south}

private def spokes : List (Edge Plane) :=
  [ray (1/5) (1/2) east, ray (1/5) (1/2) west,
   ray (1/5) (1/2) north, ray (1/5) (1/2) south]

private def innerSpokes : List (Edge Plane) :=
  [ray 0 (1/5) east, ray 0 (1/5) west, ray 0 (1/5) north, ray 0 (1/5) south]

private def square : List (Edge Plane) :=
  [side east north, side east south, side west north, side west south]

private def starNet : Graph Plane :=
  ⟨insert 0 (points (1/5) ∪ points (1/2)), spokes ++ innerSpokes⟩

private def squareNet : Graph Plane :=
  ⟨points (1/5) ∪ points (1/2), spokes ++ square⟩

private lemma norm_points (r : ℝ) (hr : 0 ≤ r) {x : Plane} (hx : x ∈ points r) :
    ‖x‖ = r := by
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr] <;>
    norm_num [east, west, north, south]

private lemma chord_trace_ne {x y u v : Plane} {a b : ℝ} (hxy : x ≠ y)
    (h : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) :
    (chord x y a).trace ≠ (chord u v b).trace :=
  fun eq => h (chord_endpoints_of_same_trace hxy eq)

private lemma star_pairwise :
    starNet.edges.Pairwise (fun e f => e.trace ≠ f.trace) := by
  simp only [starNet, spokes, innerSpokes, List.cons_append, List.nil_append, List.pairwise_cons,
    List.forall_mem_cons]
  repeat' constructor
  all_goals
    first
    | exact List.forall_mem_nil _
    | apply chord_trace_ne <;> norm_num [ray, east, west, north, south]

private lemma square_pairwise :
    squareNet.edges.Pairwise (fun e f => e.trace ≠ f.trace) := by
  simp only [squareNet, spokes, square, List.cons_append, List.nil_append, List.pairwise_cons,
    List.forall_mem_cons]
  repeat' constructor
  all_goals
    first
    | exact List.forall_mem_nil _
    | apply chord_trace_ne <;> norm_num [ray, side, east, west, north, south]

private lemma vertex_ball (x : Plane) (hx : x ∈ points (1/5) ∪ points (1/2)) :
    ‖x‖ ≤ (1/2 : ℝ) := by
  rcases Finset.mem_union.mp hx with hx | hx
  · rw [norm_points _ (by norm_num) hx]
    norm_num
  · rw [norm_points _ (by norm_num) hx]

private lemma edge_spec {V : Finset Plane} {x y : Plane} {w : ℝ} (r : ℝ)
    (hV : ∀ z ∈ V, ‖z‖ ≤ r) (hw : 0 < w) (hxy : x ≠ y) (hx : x ∈ V) (hy : y ∈ V) :
    0 < (chord x y w).weight ∧ (chord x y w).source ≠ (chord x y w).target ∧
    (chord x y w).source ∈ V ∧ (chord x y w).target ∈ V ∧
    (chord x y w).trace ⊆ Metric.closedBall 0 r ∧
    IsGeodesicOn kleinConnection (chord x y w).path (Icc 0 1) := by
  simpa only [chord_source, chord_target, chord_weight] using
    And.intro hw ⟨hxy, hx, hy, chord_inside x y w r (hV x hx) (hV y hy),
      chord_valid x y w hxy⟩

private lemma outer_force (u : Plane) (hu : ⟪u,u⟫ = 1) (x : Plane) :
    (ray (1/5) (1/2) u).force kleinMetric x =
      (if x = (1/5 : ℝ) • u then (24/25 : ℝ) • u else 0) -
      (if x = (1/2 : ℝ) • u then (3/4 : ℝ) • u else 0) := by
  simpa only [show (1 - (1/5 : ℝ)^2) = 24/25 by norm_num,
      show (1 - (1/2 : ℝ)^2) = 3/4 by norm_num] using
    ray_force u hu (1/5) (1/2) (by norm_num) (by norm_num) (by norm_num) x

private lemma inner_force (u : Plane) (hu : ⟪u,u⟫ = 1) (x : Plane) :
    (ray 0 (1/5) u).force kleinMetric x =
      (if x = 0 then u else 0) -
      (if x = (1/5 : ℝ) • u then (24/25 : ℝ) • u else 0) := by
  have h := ray_force u hu 0 (1/5) (by norm_num) (by norm_num) (by norm_num) x
  rw [show (1 - (0 : ℝ)^2) = 1 by norm_num,
    show (1 - (1/5 : ℝ)^2) = 24/25 by norm_num] at h
  by_cases hx : x = (1/5 : ℝ) • u <;>
    simpa only [hx, if_true, if_false, zero_smul, one_smul] using h

private lemma star_isNet : starNet.IsNet kleinMetric kleinConnection (1/2) := by
  have hV : ∀ x ∈ starNet.vertices, ‖x‖ ≤ (1/2 : ℝ) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    · exact vertex_ball x hx
  refine ⟨hV, star_pairwise, ?_, ?_⟩
  · intro e he
    simp only [starNet, spokes, innerSpokes, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply edge_spec (1/2) hV <;>
      norm_num [ray, east, west, north, south, starNet, points]
  · intro x hx hr
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp (disch := norm_num [east, west, north, south]) only [starNet, spokes, innerSpokes, List.cons_append, List.nil_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, outer_force, inner_force]
      norm_num [east, west, north, south]
    · rcases Finset.mem_union.mp hx with hx | hx
      · simp only [points, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp (disch := norm_num [east, west, north, south]) only [starNet, spokes, innerSpokes,
            List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, outer_force, inner_force] <;>
          norm_num [east, west, north, south]
      · rw [norm_points _ (by norm_num) hx] at hr
        exact (lt_irrefl _ hr).elim

private lemma square_isNet : squareNet.IsNet kleinMetric kleinConnection (1/2) := by
  refine ⟨vertex_ball, square_pairwise, ?_, ?_⟩
  · intro e he
    simp only [squareNet, spokes, square, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply edge_spec (1/2) vertex_ball <;>
      norm_num [ray, side, east, west, north, south, squareNet, points]
  · intro x hx hr
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [points, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        simp (disch := norm_num [east, west, north, south]) only [squareNet, spokes, square,
          List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, outer_force, side_force] <;>
        norm_num [east, west, north, south]
    · rw [norm_points _ (by norm_num) hx] at hr
      exact (lt_irrefl _ hr).elim

private lemma interior_edges_inside (e : Edge Plane) (he : e ∈ innerSpokes ∨ e ∈ square) :
    e.trace ⊆ Metric.closedBall 0 (1/5) := by
  simp only [innerSpokes, square, List.mem_cons, List.not_mem_nil, or_false] at he
  have hsqrt : Real.sqrt (25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rcases he with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
    apply chord_inside <;>
    norm_num [ray, side, east, west, north, south, hsqrt]

private lemma same_boundary : starNet.AgreeNearBoundary squareNet (1/2) := by
  classical
  intro x hx
  let U : Set Plane := {y | (1/5 : ℝ) < ‖y‖}
  refine ⟨U, isOpen_lt continuous_const continuous_norm, ?_, ?_, ?_⟩
  · change (1/5 : ℝ) < ‖x‖
    rw [hx]
    norm_num
  · ext y
    change (y ∈ insert 0 (points (1/5) ∪ points (1/2)) ∧ (1/5 : ℝ) < ‖y‖) ↔
      (y ∈ points (1/5) ∪ points (1/2) ∧ (1/5 : ℝ) < ‖y‖)
    simp only [Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hy, hlt⟩
      · norm_num at hlt
      · exact ⟨hy, hlt⟩
    · rintro ⟨hy, hlt⟩
      exact ⟨Or.inr hy, hlt⟩
  · have clip_empty (es : List (Edge Plane))
        (h : ∀ e ∈ es, e.trace ⊆ Metric.closedBall 0 (1/5)) :
        ((es.map fun e => (e.trace ∩ U, e.weight)).filter fun q => decide q.1.Nonempty) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      simp only [decide_eq_true_eq]
      rintro ⟨y, hye, hyU⟩
      have hy : ‖y‖ ≤ (1/5 : ℝ) := by simpa using h e he hye
      exact (not_lt_of_ge hy) hyU
    unfold Graph.restrictEdges
    simp only [starNet, squareNet, List.map_append, List.filter_append]
    rw [clip_empty innerSpokes (fun e he => interior_edges_inside e (Or.inl he)),
        clip_empty square (fun e he => interior_edges_inside e (Or.inr he))]

private lemma square_net_shorter : squareNet.length kleinMetric < starNet.length kleinMetric := by
  simp (disch := norm_num [east, west, north, south]) only [starNet, squareNet, Graph.length,
    List.map_append, List.sum_append, innerSpokes, square, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, inner_ray_length, square_length]
  linarith only [square_shorter]

end Plane

end

end OMA.S_mo_500304

open OMA.S_mo_500304 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500304.main) := by
  intro h
  have hsub : Metric.closedBall (0 : Coordinates 2) (1/2) ⊆ Metric.ball 0 1 := by
    intro x hx
    have hx' : ‖x‖ ≤ (1/2 : ℝ) := by simpa using hx
    simpa using hx'.trans_lt (show (1/2 : ℝ) < 1 by norm_num)
  exact (not_le_of_gt square_net_shorter)
    (h 2 (1/2) (by norm_num) _ Metric.isOpen_ball hsub kleinMetric kleinConnection
      (klein_riemannian _) (klein_nonpositive _ (by norm_num)) (klein_strictlyConvex _)
      starNet squareNet star_isNet square_isNet same_boundary)
