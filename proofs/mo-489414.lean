import OMAStatements.S_mo_489414
section
open Metric Set Filter MeasureTheory Module
open scoped Topology
namespace CutDimension
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev K (g : E →L[ℝ] ℝ) := ↥(LinearMap.ker g.toLinearMap)

def proj (g : E →L[ℝ] ℝ) (a : E) (ha : g a = 1) : E →L[ℝ] K g :=
  (ContinuousLinearMap.id ℝ E - g.smulRight a).codRestrict _ (by
    intro x; change g (x-g x • a) = 0; simp [ha])

def front (g : E →L[ℝ] ℝ) (a : E) (r : ℝ) (u : K g) : E :=
  (r / ‖a+(u:E)‖) • (a+(u:E))
def back (g : E →L[ℝ] ℝ) (a : E) (ha : g a = 1) (x : E) : K g :=
  (g x)⁻¹ • proj g a ha x

lemma ga_add (g : E →L[ℝ] ℝ) {a : E} (ha : g a = 1) (u : K g) : g (a+(u:E)) = 1 := by
  rw [map_add,ha,show g u = 0 from u.property,add_zero]

lemma add_nonzero (g : E →L[ℝ] ℝ) {a : E} (ha : g a = 1) (u : K g) : a+(u:E) ≠ 0 := by
  intro h; simpa [h] using ga_add g ha u

lemma front_norm (g : E →L[ℝ] ℝ) {a : E} (ha : g a = 1) {r : ℝ} (hr : 0 < r) (u : K g) :
    ‖front g a r u‖ = r := by
  rw [front,norm_smul, Real.norm_of_nonneg (div_nonneg hr.le (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (add_nonzero g ha u))]

lemma back_front (g : E →L[ℝ] ℝ) {a : E} (ha : g a = 1) {r : ℝ} (hr : 0 < r) (u : K g) :
    back g a ha (front g a r u) = u := by
  have h := div_ne_zero hr.ne' (norm_ne_zero_iff.mpr (add_nonzero g ha u))
  apply Subtype.ext
  change (g ((r/_) • (a+(u:E))))⁻¹ • ((r/_) • (a+(u:E)) - g ((r/_) • (a+(u:E))) • a) = (u:E)
  let c := r / ‖a+(u:E)‖
  change (g (c • (a+(u:E))))⁻¹ • (c • (a+(u:E))-g (c • (a+(u:E))) • a) = _
  rw [g.map_smul,ga_add g ha, smul_eq_mul,mul_one,smul_add,add_sub_cancel_left,smul_smul,
    inv_mul_cancel₀ h,one_smul]

lemma front_back (g : E →L[ℝ] ℝ) {a : E} (ha : g a = 1) {r : ℝ} {x : E}
    (hx : ‖x‖ = r) (hg : 0 < g x) (hr : 0 < r) : front g a r (back g a ha x) = x := by
  have h : a + (back g a ha x : E) = (g x)⁻¹ • x := by
    change a + (g x)⁻¹ • (x-g x • a) = _
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hg.ne',one_smul]; abel
  rw [front,h,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hg.le),hx,smul_smul]
  convert one_smul ℝ x using 2; field_simp

lemma local_front (g : E →L[ℝ] ℝ) {a : E} (ha : g a = 1) (r : ℝ) :
    LocallyLipschitz (front g a r) := by
  let f (u : K g) := a + (u:E)
  have hf := (LipschitzWith.const a).add (LinearMap.ker g.toLinearMap).subtypeL.lipschitz
  have hF := (lipschitzWith_one_norm.comp hf).prodMk hf
  intro u
  have hv : ‖f u‖ ≠ 0 := norm_ne_zero_iff.mpr (add_nonzero g ha u)
  have hc : ContDiffAt ℝ 1 (fun z : ℝ × E => (r/z.1) • z.2) (‖f u‖,f u) :=
    (contDiffAt_const.div contDiffAt_fst hv).smul contDiffAt_snd
  obtain ⟨C,t,ht,hc⟩ := hc.exists_lipschitzOnWith
  exact ⟨_,_, hF.continuous.continuousAt.preimage_mem_nhds ht,
    hc.comp hF.lipschitzOnWith (mapsTo_preimage _ _)⟩

lemma local_back (g : E →L[ℝ] ℝ) {a : E} (ha : g a = 1) {x : E} (hx : g x ≠ 0) :
    ∃ C, ∃ t ∈ 𝓝 x, LipschitzOnWith C (back g a ha) t :=
  ((g.contDiff.contDiffAt.inv hx).smul (proj g a ha).contDiff.contDiffAt :
    ContDiffAt ℝ 1 (back g a ha) x).exists_lipschitzOnWith
end
end CutDimension
end

section
open Metric Set Filter MeasureTheory Module
open scoped Topology ENNReal
namespace CutDimension
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma support {a : E} (h : ‖a‖ ≠ 0) : ∃ g : E →L[ℝ] ℝ, g a = 1 := by
  obtain ⟨f,-,hf⟩ := exists_dual_vector ℝ a h
  exact ⟨‖a‖⁻¹ • f, by simp [hf,h]⟩

lemma rankK {a : E} (g : E →L[ℝ] ℝ) (ha : g a = 1) :
    finrank ℝ (K g) = finrank ℝ E - 1 := by
  have hn : g.toLinearMap ≠ 0 := by
    intro h; have := LinearMap.congr_fun h a; change g a = 0 at this; simp [ha] at this
  have := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  change finrank ℝ (LinearMap.ker g.toLinearMap) = _; omega

lemma sphere_upper {r : ℝ} (hr : 0 < r) :
    dimH (sphere (0:E) r) ≤ (finrank ℝ E - 1 : ℕ) := by
  by_contra! h
  obtain ⟨a,ha,hd⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH h
  rw [mem_sphere_zero_iff_norm] at ha
  obtain ⟨g,hg⟩ := support (ha.trans_ne hr.ne')
  have hopen : IsOpen {x | 0 < g x} := isOpen_lt continuous_const g.continuous
  have ht : sphere (0:E) r ∩ {x | 0 < g x} ∈ 𝓝[sphere (0:E) r] a :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (by simpa [hg])))
  have hsub : sphere (0:E) r ∩ {x | 0 < g x} ⊆ range (front g a r) := by
    intro x hx; exact ⟨_,front_back g hg (mem_sphere_zero_iff_norm.mp hx.1) hx.2 hr⟩
  have hu := (dimH_mono hsub).trans (dimH_range_le_of_locally_lipschitzOn (local_front g hg r))
  rw [Real.dimH_univ_eq_finrank,rankK g hg] at hu
  exact (hd _ ht).not_ge hu

lemma sphere_cap_lower {r : ℝ} (hr : 0 < r) {a : E} (ha : ‖a‖ = r)
    {s : Set E} (hs : s ∈ 𝓝 a) :
    ((finrank ℝ E - 1 : ℕ):ℝ≥0∞) ≤ dimH (sphere (0:E) r ∩ s) := by
  obtain ⟨g,hg⟩ := support (ha.trans_ne hr.ne')
  obtain ⟨C,t,ht,hL⟩ := local_back g hg (hg.trans_ne one_ne_zero)
  have hz : front g a r 0 = a := by simp [front,ha,hr.ne']
  have hcts : ContinuousAt (front g a r) 0 := (local_front g hg r).continuous.continuousAt
  have hc : front g a r ⁻¹' (s ∩ t) ∈ 𝓝 0 := hcts.preimage_mem_nhds (by simpa [hz] using inter_mem hs ht)
  let T := sphere (0:E) r ∩ s ∩ t
  have inc : front g a r ⁻¹' (s ∩ t) ⊆ back g a hg '' T := by
    intro u hu; exact ⟨_,⟨⟨mem_sphere_zero_iff_norm.mpr (front_norm g hg hr u),hu.1⟩,hu.2⟩,
      back_front g hg hr u⟩
  have hle := ((dimH_mono inc).trans ((hL.mono (show T ⊆ t from inter_subset_right)).dimH_image_le)).trans
    (dimH_mono (show T ⊆ sphere (0:E) r ∩ s from inter_subset_left))
  rwa [Real.dimH_of_mem_nhds hc,rankK g hg] at hle
end
end CutDimension
end

section
open OMA.S_mo_489414 Module Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace CutDimension
noncomputable section

def rot (n : ℕ) : selfAdjoint (Mat n) ≃ₗ[ℝ] skewAdjoint (Mat n) where
  toFun x := ⟨I • (x:Mat n),by change star (I • (x:Mat n)) = _; rw [star_smul,Complex.star_def,conj_I,x.property,neg_smul]⟩
  invFun y := ⟨(-I) • (y:Mat n),by change star ((-I) • (y:Mat n)) = _; rw [star_smul,star_neg,Complex.star_def,conj_I,neg_neg,y.property,smul_neg,neg_smul]⟩
  left_inv x := by apply Subtype.ext; change (-I) • I • (x:Mat n) = _; rw [smul_smul,neg_mul,I_mul_I,neg_neg,one_smul]
  right_inv y := by apply Subtype.ext; change I • (-I) • (y:Mat n) = _; rw [smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]
  map_add' x y := by apply Subtype.ext; exact smul_add _ _ _
  map_smul' r x := by apply Subtype.ext; exact smul_comm _ _ _
lemma rank (n : ℕ) : finrank ℝ (Tangent n) = (n+1)^2 := by
  letI : FiniteDimensional ℝ (selfAdjoint (Mat n)) := inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Mat n)))
  letI : FiniteDimensional ℝ (skewAdjoint (Mat n)) := inferInstanceAs (FiniteDimensional ℝ (skewAdjoint.submodule ℝ (Mat n)))
  have h := (StarModule.decomposeProdAdjoint ℝ (Mat n)).finrank_eq
  rw [Module.finrank_prod, (rot n).finrank_eq] at h
  have hm : finrank ℝ (Mat n) = 2 * (n+1)^2 := by
    simp [Mat, Module.finrank_matrix, Complex.finrank_real_complex, pow_two]; ring
  change finrank ℝ (skewAdjoint (Mat n)) = _; omega
end
end CutDimension
end

section
open Metric Set Filter MeasureTheory Module NormedSpace
open scoped Topology ENNReal
namespace CutDimension
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [Nontrivial A] [FiniteDimensional ℝ A]
lemma local_exp : ∃ t ∈ 𝓝 (0:A), ∀ s ⊆ t, dimH s ≤ dimH (exp '' s) := by
  have hd : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ A : A →L[ℝ] A) 0 := hasStrictFDerivAt_exp_zero
  obtain ⟨t,ht,hf⟩ := hd.approximates_deriv_on_nhds (c:=1/2) (Or.inr (by norm_num))
  have hanti := hf.antilipschitz (Or.inr (by simp; norm_num))
  refine ⟨t,ht,fun s hs => ?_⟩
  let S := (Subtype.val : t → A) ⁻¹' s
  have him : (Subtype.val : t → A) '' S = s := Set.image_preimage_eq_of_subset (by simpa using hs)
  rw [← him, isometry_subtype_coe.dimH_image,image_image]
  exact hanti.le_dimH_image S

lemma exp_sphere {V : Submodule ℝ A} {a : V} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ = r)
    (hc : ∀ x : A, Commute (a:A) x) :
    dimH ((fun x : V => exp (x:A)) '' sphere 0 r) = ((finrank ℝ V - 1 : ℕ):ℝ≥0∞) := by
  have hu : dimH ((fun x : V => exp (x:A)) '' sphere 0 r) ≤ dimH (sphere (0:V) r) := by
    have hf : ContDiff ℝ 1 (fun x : V => exp (x:A)) :=
      (show ContDiff ℝ 1 (exp : A → A) from contDiff_iff_contDiffAt.mpr (fun x => (exp_analytic (𝕂:=ℝ) x).contDiffAt)).comp V.subtypeL.contDiff
    exact hf.contDiffOn.dimH_image_le convex_univ (subset_univ _)
  refine le_antisymm (hu.trans (sphere_upper hr)) ?_
  obtain ⟨t,ht,hL⟩ := local_exp (A:=A)
  let f (x : V) : A := (x:A)-(a:A)
  have hI : Isometry f := by intro x y; simp only [f, edist_sub_right]; rfl
  have hn : f ⁻¹' t ∈ 𝓝 a := hI.continuous.continuousAt.preimage_mem_nhds (by simpa [f] using ht)
  let S := sphere (0:V) r ∩ f ⁻¹' t
  have low := sphere_cap_lower hr ha hn
  have sub : f '' S ⊆ t := by rintro _ ⟨x,hx,rfl⟩; exact hx.2
  have hdim := hL _ sub
  rw [hI.dimH_image] at hdim
  have hsub : exp '' (f '' S) ⊆ (fun x : A => exp (-(a:A)) * x) '' ((fun x : V => exp (x:A)) '' sphere 0 r) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨_,⟨x,hx.1,rfl⟩,?_⟩
    change _ = exp ((x:A)-(a:A))
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
    rw [sub_eq_neg_add,exp_add_of_commute (hc (x:A)).neg_left]
  have hlip : LipschitzWith _ (fun x : A => exp (-(a:A)) * x) := (ContinuousLinearMap.mul ℝ A (exp (-(a:A)))).lipschitz
  exact low.trans (hdim.trans ((dimH_mono hsub).trans (hlip.dimH_image_le _)))
end
end CutDimension
end

section
open OMA.S_mo_489414 Module NormedSpace Complex
open scoped Matrix.Norms.L2Operator ENNReal ComplexConjugate
namespace CutDimension
noncomputable section
theorem dimension (n : ℕ) : dimH (cut n) = (((n+1)^2 - 1 : ℕ) : ℝ≥0∞) := by
  let z : ℂ := Real.pi * I
  let a : Tangent n := ⟨z • (1:Mat n),by
    change star (z • (1:Mat n)) = _
    simp [z, star_smul,Complex.star_def, mul_neg,neg_smul]⟩
  have ha : ‖a‖ = Real.pi := by
    change ‖z • (1:Mat n)‖ = _
    simp [z,norm_smul, Real.pi_pos.le]
  have hc (x : Mat n) : Commute (a:Mat n) x := by exact (Commute.one_left x).smul_left z
  simpa [cut,rank n] using exp_sphere (V:=skewAdjoint.submodule ℝ (Mat n)) Real.pi_pos ha hc
end
end CutDimension
end

theorem OMA.solution : type_of% @OMA.S_mo_489414.main := CutDimension.dimension
