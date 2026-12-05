import OMAStatements.S_mo_168557
import Mathlib
open MeasureTheory OMA.S_mo_168557
noncomputable section
private def M (a : Circle → Circle) (ha : Continuous a) (f : K) : K :=
  MemLp.toLp (fun z => (a z : ℂ) * f z) ((Lp.memLp f).congr_norm ((by fun_prop : Continuous (fun z => (a z : ℂ))).aestronglyMeasurable.mul (Lp.memLp f).1) (by filter_upwards with z; rw [norm_mul, Circle.norm_coe, one_mul]))
private theorem Mspec (a : Circle → Circle) (ha : Continuous a) (f : K) : ∀ᵐ z ∂μ, M a ha f z = (a z : ℂ) * f z := MemLp.coeFn_toLp _
private def I : K →ₗᵢ[ℂ] K where
  toFun := M id continuous_id
  map_add' f g := by
    apply Lp.ext
    filter_upwards [Mspec id continuous_id (f+g), Lp.coeFn_add f g, Lp.coeFn_add (M id continuous_id f) (M id continuous_id g), Mspec id continuous_id f, Mspec id continuous_id g] with z h i j k l
    simp only [Pi.add_apply] at *; rw [h,i,j,k,l,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [Mspec id continuous_id (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul c (M id continuous_id f), Mspec id continuous_id f] with z h i j k
    simp_all [mul_left_comm]
  norm_map' f := by
    change ‖M id continuous_id f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [Mspec id continuous_id f] with z h
    rw [h, norm_mul, Circle.norm_coe, one_mul]
private def R (a : Circle) : K →ₗᵢ[ℂ] K := Lp.compMeasurePreservingₗᵢ ℂ (a * ·) (measurePreserving_mul_left μ a)
private theorem Rspec (a : Circle) (f : K) : ∀ᵐ z ∂μ, R a f z = f (a*z) := Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left μ a)
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_168557.main := by
  intro θ _
  let U := LinearIsometryEquiv.ofSurjective I (by
    intro f
    refine ⟨M (fun z => z⁻¹) continuous_inv f, Lp.ext ?_⟩
    filter_upwards [Mspec id continuous_id (M (fun z => z⁻¹) continuous_inv f), Mspec (fun z => z⁻¹) continuous_inv f] with z h k
    change M id continuous_id _ z = _
    rw [h,k]; simp)
  let r := Circle.exp (-2 * Real.pi * θ)
  let V := LinearIsometryEquiv.ofSurjective (R r) (by
    intro f
    refine ⟨R r⁻¹ f, Lp.ext ?_⟩
    filter_upwards [Rspec r (R r⁻¹ f), (measurePreserving_mul_left μ r).quasiMeasurePreserving.ae (Rspec r⁻¹ f)] with z h1 h2
    exact h1.trans (by simpa using h2))
  refine ⟨U,V,Mspec id continuous_id,Rspec r,_,rfl,?_⟩
  simp only [map_add, ContinuousLinearMap.adjoint_adjoint]; abel
