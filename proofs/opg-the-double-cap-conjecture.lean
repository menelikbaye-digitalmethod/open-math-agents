import OMAStatements.S_opg_the_double_cap_conjecture
import Mathlib

-- The double-cap conjecture (Witsenhausen, Kalai).
--
-- The ported part of this file is NOT the work of the submitter. Source:
--   https://github.com/allenibiapina/LeanShadow , commit 19deb3ed555cc8404958c1804f9b29898a918d10
--   Authors: Allen Ibiapina, Carlos Gomes, Alan Pio, Samuel Belo, Ernandes Ferreira
--   Paper: LeanShadow: Lean 4 formalization of sharp orthogonality-shadow inequalities and the
--   double-cap theorem, https://github.com/allenibiapina/LeanShadow
--   Copyright (c) 2026 Allen Ibiapina, Carlos Gomes, Alan Pio, Samuel Belo, Ernandes Ferreira.
--   Used under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
--
-- Changes made for this site (one file of at most 512 KiB, Lean 4.33.1 with its Mathlib,
-- restricted syntax): the modules reachable from the root were concatenated in import order,
-- each in its own section; comments and declarations the final theorem does not use were
-- removed; file-level options were attached to the declarations they covered; attributes the
-- site does not allow were removed and their call sites adjusted; names that differ in the
-- pinned Mathlib were adapted; about a dozen proofs that relied on the source option
-- backward.isDefEq.respectTransparency false (not allowed here) were repaired (erw, explicit
-- arguments, an inferInstanceAs matrix norm instance); long internal names were shortened.
-- Our own: the bridge OMA.DCapBridge (normalised area to toSphere, the cap {|x_0| > 1/sqrt 2},
-- the ambient dimensions 1 and 2, the latter by a right-angle rotation) and the final theorem.

-- The source elaborated matrix-valued integrals through the Pi-type norm of `Matrix`;
-- this instance makes that norm visible to instance search in the pinned Mathlib.
noncomputable instance ltsMatrixContinuousENorm {m n : Type*} [Fintype m] [Fintype n] :
    ContinuousENorm (Matrix m n ℝ) := inferInstanceAs (ContinuousENorm (m → n → ℝ))

section

noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal
namespace LeanShadow.Comparator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1





def antipode (x : Sphere E) : Sphere E :=
  ⟨-x, by simpa only [mem_sphere_zero_iff_norm, norm_neg] using x.property⟩

def Ζli (E : Type*) [NormedAddCommGroup E] : Setoid (Sphere E) where
  r x y := x = y ∨ x = antipode y
  iseqv := by
    have twice (x : Sphere E) : antipode (antipode x) = x := by
      apply Subtype.ext
      exact neg_neg (x : E)
    constructor
    · intro x; exact Or.inl rfl
    · intro x y h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by rw [h, twice])
    · intro x y z hxy hyz
      rcases hxy with rfl | hxy
      · exact hyz
      rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inl (by rw [hxy, hyz, twice])

abbrev ProjectiveSpace (E : Type*) [NormedAddCommGroup E] := Quotient (Ζli E)

def project (x : Sphere E) : ProjectiveSpace E := Quotient.mk _ x

instance projectiveMeasurable : MeasurableSpace (ProjectiveSpace E) := borel (ProjectiveSpace E)




variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]




variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]






end LeanShadow.Comparator

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.CompactInner

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

def Ζeo (ν : Measure X) (A : Set X) : ℝ≥0∞ :=
  ⨆ (K : Set X) (_ : K ⊆ A) (_ : IsCompact K), ν K

theorem innerMeasure_mono (ν : Measure X) {A B : Set X} (h : A ⊆ B) :
    Ζeo ν A ≤ Ζeo ν B := by
  apply iSup_le
  intro K
  apply iSup_le
  intro hK
  apply iSup_le
  intro hc
  exact le_iSup_of_le K (le_iSup_of_le (hK.trans h) (le_iSup_of_le hc le_rfl))

theorem Ζlj (ν : Measure X) (A : Set X) : Ζeo ν A ≤ ν A := by
  exact iSup_le fun K => iSup_le fun hK => iSup_le fun _ => measure_mono hK

theorem compact_le_innerMeasure (ν : Measure X) {K A : Set X}
    (hK : IsCompact K) (hKA : K ⊆ A) : ν K ≤ Ζeo ν A :=
  le_iSup_of_le K (le_iSup_of_le hKA (le_iSup_of_le hK le_rfl))

theorem innerMeasure_eq (ν : Measure X) [Measure.InnerRegular ν]
    (A : Set X) (hA : NullMeasurableSet A ν) : Ζeo ν A = ν A := by
  obtain ⟨B,hBA,hB,hBAe⟩ := hA.exists_measurable_subset_ae_eq
  apply le_antisymm (Ζlj ν A)
  rw [← measure_congr hBAe,hB.measure_eq_iSup_isCompact]
  exact iSup_le fun K => iSup_le fun hK => iSup_le fun hc =>
    compact_le_innerMeasure ν hc (hK.trans hBA)


variable [T2Space X] [OpensMeasurableSpace X]

theorem Ζiy {A : Set X} (hA : IsSigmaCompact A) : MeasurableSet A := by
  obtain ⟨K,hK,rfl⟩ := hA
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

theorem Ζkf (ν : Measure X) [IsFiniteMeasure ν]
    [Measure.InnerRegular ν] (A : Set X) (hA : NullMeasurableSet A ν) :
    ∃ B : Set X, B ⊆ A ∧ IsSigmaCompact B ∧ B =ᵐ[ν] A := by
  obtain ⟨C,hCA,hC,hCAe⟩ := hA.exists_measurable_subset_ae_eq
  have hex : ∀ n : ℕ, ∃ K : Set X, K ⊆ C ∧ IsCompact K ∧ ν (C \ K) < (n : ℝ≥0∞)⁻¹ := by
    intro n
    exact hC.exists_isCompact_sdiff_lt (measure_ne_top _ _) (by simp)
  choose K hKC hK hsmall using hex
  let B : Set X := ⋃ n, K n
  have hBC : B ⊆ C := iUnion_subset hKC
  have hB : IsSigmaCompact B := ⟨K,hK,rfl⟩
  have hzero : ν (C \ B) = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero
    apply Eventually.of_forall
    intro n
    have hsub : C \ B ⊆ C \ K n := fun x hx =>
      ⟨hx.1,fun hn => hx.2 (mem_iUnion.mpr ⟨n,hn⟩)⟩
    exact (measure_mono hsub).trans (hsmall n).le
  have hBCae : B =ᵐ[ν] C := by
    rw [ae_eq_set]
    exact ⟨by rw [sdiff_eq_empty.mpr hBC,measure_empty],hzero⟩
  exact ⟨B,hBC.trans hCA,hB,hBCae.trans hCAe⟩

end ShadowVerification.CompactInner

end

end

section

noncomputable section
open Set MeasureTheory Filter Function
open scoped Topology ENNReal
namespace ShadowVerification.MonotoneIntegral




theorem monotone_deriv_integrable (f : ℝ → ℝ) (hf : Monotone f) (a b : ℝ) :
    IntegrableOn (deriv f) (Icc a b) := by
  apply (Measure.integrableOn_toReal_rnDeriv (μ := hf.stieltjesFunction.measure) (ν := volume)
    (isCompact_Icc.measure_lt_top.ne)).congr
  filter_upwards [ae_restrict_of_ae hf.ae_hasDerivAt] with x hx
  exact hx.deriv.symm

theorem Ζpe (f : ℝ → ℝ) (hf : Monotone f) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, deriv f x) ≤ f b - f a := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hfin : hf.stieltjesFunction.measure (Ioo a b) ≠ ∞ :=
    (measure_mono (Ioo_subset_Icc_self) |>.trans_lt isCompact_Icc.measure_lt_top).ne
  have h := Measure.setIntegral_toReal_rnDeriv_le
    (μ := hf.stieltjesFunction.measure) (ν := volume) hfin
  have he : (∫ x in a..b, deriv f x) =
      ∫ x in Ioo a b, (hf.stieltjesFunction.measure.rnDeriv volume x).toReal := by
    rw [intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hf.ae_hasDerivAt] with x hx
    exact hx.deriv
  rw [he]
  apply h.trans
  rw [measureReal_def,StieltjesFunction.measure_Ioo]
  have hleft : leftLim hf.stieltjesFunction b = leftLim f b :=
    leftLim_rightLim (hf.tendsto_leftLim b)
  rw [hleft,Monotone.stieltjesFunction_eq]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hf.rightLim_le_leftLim hab))]
  exact sub_le_sub (hf.leftLim_le le_rfl) (hf.le_rightLim le_rfl)

end ShadowVerification.MonotoneIntegral

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ShadowVerification.BVLogComparison
open MonotoneIntegral

theorem Ζnd (u U u' : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hU : MonotoneOn U (Icc a b))
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x)
    (hu' : ContinuousOn u' (Icc a b))
    (hineq : ∀ᵐ x : ℝ, x ∈ Ioo a b → u' x ≤ deriv U x) :
    u b - u a ≤ U b - U a := by
  obtain ⟨F,hF,hUF⟩ := hU.exists_monotone_extension
    (hU.map_bddBelow (s := Icc a b) subset_rfl ⟨a,fun x hx => hx.1,⟨le_rfl,hab.le⟩⟩)
    (hU.map_bddAbove (s := Icc a b) subset_rfl ⟨b,fun x hx => hx.2,⟨hab.le,le_rfl⟩⟩)
  have hFi : IntegrableOn (deriv F) (Ioo a b) :=
    (monotone_deriv_integrable F hF a b).mono_set Ioo_subset_Icc_self
  have hui : IntervalIntegrable u' volume a b := hu'.intervalIntegrable_of_Icc hab.le
  have hFTC : (∫ x in a..b, u' x) = u b - u a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hu x (by simpa only [uIcc_of_le hab.le] using hx)) hui
  have hcomp : (∫ x in a..b, u' x) ≤ ∫ x in a..b, deriv F x := by
    rw [intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply integral_mono_ae (hu'.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hFi
    filter_upwards [ae_restrict_of_ae hineq,ae_restrict_mem measurableSet_Ioo] with x hx hxin
    have he : U =ᶠ[𝓝 x] F := by
      filter_upwards [isOpen_Ioo.mem_nhds hxin] with y hy
      exact hUF ⟨hy.1.le,hy.2.le⟩
    rw [← he.deriv_eq]
    exact hx hxin
  rw [hFTC] at hcomp
  have hlast := Ζpe F hF a b hab.le
  rw [← hUF ⟨hab.le,le_rfl⟩,← hUF ⟨le_rfl,hab.le⟩] at hlast
  exact hcomp.trans hlast

theorem ratio_antitone (v w w' : ℝ → ℝ) (a b : ℝ)
    (hv : AntitoneOn v (Ioo a b)) (hvp : ∀ x ∈ Ioo a b, 0 < v x)
    (hwp : ∀ x ∈ Ioo a b, 0 < w x)
    (hw : ∀ x ∈ Ioo a b, HasDerivAt w (w' x) x)
    (hw' : ContinuousOn w' (Ioo a b))
    (hineq : ∀ᵐ x : ℝ, x ∈ Ioo a b → deriv v x - (w' x / w x) * v x ≤ 0) :
    AntitoneOn (fun x => v x / w x) (Ioo a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hsub : Icc x y ⊆ Ioo a b := fun t ht => ⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩
  have hvc : MonotoneOn (fun t => -Real.log (v t)) (Icc x y) := by
    intro s hs t ht hst
    exact neg_le_neg (Real.log_le_log (hvp t (hsub ht)) (hv (hsub hs) (hsub ht) hst))
  have hlog : ∀ t ∈ Icc x y, HasDerivAt (fun z => -Real.log (w z)) (-(w' t / w t)) t :=
    fun t ht => ((hw t (hsub ht)).log (hwp t (hsub ht)).ne').neg
  have hcont : ContinuousOn (fun t => -(w' t / w t)) (Icc x y) :=
    ((hw'.mono hsub).div
      (fun t ht => (hw t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hwp t (hsub ht)).ne')).neg
  have hdiff : ∀ᵐ t : ℝ, t ∈ Ioo a b → DifferentiableAt ℝ v t := by
    filter_upwards [hv.neg.ae_differentiableWithinAt_of_mem] with t ht htin
    have hm : DifferentiableAt ℝ (fun z => -v z) t :=
      (ht htin).differentiableAt (isOpen_Ioo.mem_nhds htin)
    have hn : DifferentiableAt ℝ (fun z => -(-v z)) t := hm.neg
    simpa only [neg_neg] using hn
  have hbound : ∀ᵐ t : ℝ, t ∈ Ioo x y →
      -(w' t / w t) ≤ deriv (fun z => -Real.log (v z)) t := by
    filter_upwards [hdiff,hineq] with t ht hi htin
    have hab : t ∈ Ioo a b := hsub ⟨htin.1.le,htin.2.le⟩
    have hd : HasDerivAt (fun z => -Real.log (v z)) (-(deriv v t / v t)) t :=
      ((ht hab).hasDerivAt.log (hvp t hab).ne').neg
    rw [hd.deriv]
    apply neg_le_neg
    apply (div_le_iff₀ (hvp t hab)).mpr
    linarith [hi hab]
  have h := Ζnd (fun t => -Real.log (w t))
    (fun t => -Real.log (v t)) (fun t => -(w' t / w t)) x y hxy hvc hlog hcont hbound
  apply (Real.log_le_log_iff (div_pos (hvp y hy) (hwp y hy))
    (div_pos (hvp x hx) (hwp x hx))).mp
  rw [Real.log_div (hvp y hy).ne' (hwp y hy).ne',Real.log_div (hvp x hx).ne' (hwp x hx).ne']
  linarith

end ShadowVerification.BVLogComparison

end

end

section

noncomputable section
open Set Filter
open scoped Topology
namespace ShadowVerification.RatioSupport

theorem Ζgs (f d : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (d t) (Ioi t) t)
    (hsign : ∀ t ∈ Ico a b, d t ≤ 0) : f b ≤ f a := by
  have h := image_le_of_deriv_right_le_deriv_boundary hf
    (fun t ht => (hd t ht).Ici_of_Ioi) (B := fun _ => f a) (B' := fun _ => 0)
    le_rfl continuousOn_const (fun t _ => (hasDerivAt_const t (f a)).hasDerivWithinAt)
    hsign (right_mem_Icc.mpr hab)
  exact h

theorem support_interior (f g v w : ℝ → ℝ) (a b : ℝ)
    (hf : ContinuousOn f (Ioo a b)) (hg : ContinuousOn g (Ioo a b))
    (hv : ∀ t ∈ Ioo a b, HasDerivWithinAt f (v t) (Ioi t) t)
    (hw : ∀ t ∈ Ioo a b, HasDerivAt g (w t) t)
    (hwp : ∀ t ∈ Ioo a b, 0 < w t)
    (hq : AntitoneOn (fun t => v t / w t) (Ioo a b))
    (p x : ℝ) (hp : p ∈ Ioo a b) (hx : x ∈ Ioo a b) :
    f x - (v p / w p) * g x ≤ f p - (v p / w p) * g p := by
  let q := v p / w p
  rcases le_total x p with hxp | hpx
  · have hsub : Icc x p ⊆ Ioo a b := fun t ht => ⟨hx.1.trans_le ht.1,ht.2.trans_lt hp.2⟩
    have h := Ζgs (fun t => q * g t - f t) (fun t => q * w t - v t)
      x p hxp ((continuousOn_const.mul (hg.mono hsub)).sub (hf.mono hsub))
      (fun t ht => ((hw t (hsub ⟨ht.1,ht.2.le⟩)).const_mul q).hasDerivWithinAt.sub
        (hv t (hsub ⟨ht.1,ht.2.le⟩)))
      (fun t ht => sub_nonpos.mpr ((le_div_iff₀ (hwp t (hsub ⟨ht.1,ht.2.le⟩))).mp
        (hq (hsub ⟨ht.1,ht.2.le⟩) hp ht.2.le)))
    dsimp only [q] at h
    linarith
  · have hsub : Icc p x ⊆ Ioo a b := fun t ht => ⟨hp.1.trans_le ht.1,ht.2.trans_lt hx.2⟩
    exact Ζgs (fun t => f t - q * g t) (fun t => v t - q * w t)
      p x hpx ((hf.mono hsub).sub (continuousOn_const.mul (hg.mono hsub)))
      (fun t ht => (hv t (hsub ⟨ht.1,ht.2.le⟩)).sub
        ((hw t (hsub ⟨ht.1,ht.2.le⟩)).const_mul q).hasDerivWithinAt)
      (fun t ht => sub_nonpos.mpr ((div_le_iff₀ (hwp t (hsub ⟨ht.1,ht.2.le⟩))).mp
        (hq hp (hsub ⟨ht.1,ht.2.le⟩) ht.1)))

theorem support_closed (f g v w : ℝ → ℝ) (a b : ℝ)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hv : ∀ t ∈ Ioo a b, HasDerivWithinAt f (v t) (Ioi t) t)
    (hw : ∀ t ∈ Ioo a b, HasDerivAt g (w t) t)
    (hwp : ∀ t ∈ Ioo a b, 0 < w t)
    (hq : AntitoneOn (fun t => v t / w t) (Ioo a b))
    (p x : ℝ) (hp : p ∈ Ioo a b) (hx : x ∈ Icc a b) :
    f x - (v p / w p) * g x ≤ f p - (v p / w p) * g p := by
  have hc : ContinuousOn (fun t => f t - (v p / w p) * g t) (closure (Ioo a b)) := by
    rw [closure_Ioo (hp.1.trans hp.2).ne]
    exact hf.sub (continuousOn_const.mul hg)
  apply le_on_closure (fun t ht => support_interior f g v w a b
    (hf.mono Ioo_subset_Icc_self) (hg.mono Ioo_subset_Icc_self) hv hw hwp hq p t hp ht)
    hc continuousOn_const
  rwa [closure_Ioo (hp.1.trans hp.2).ne]

theorem endpoint_chord (f g v w : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (v t) (Ioi t) t)
    (hw : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (w t) t)
    (hwp : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < w t)
    (hq : AntitoneOn (fun t => v t / w t) (Ioo (0 : ℝ) 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hg0 : g 0 = 0) (hg1 : g 1 = 1)
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (hgp : g p ∈ Icc (0 : ℝ) 1) : g p ≤ f p := by
  have h0 := support_closed f g v w 0 1 hf hg hv hw hwp hq p 0 hp ⟨le_rfl,zero_le_one⟩
  have h1 := support_closed f g v w 0 1 hf hg hv hw hwp hq p 1 hp ⟨zero_le_one,le_rfl⟩
  rw [hf0,hg0,mul_zero,sub_zero] at h0
  rw [hf1,hg1,mul_one] at h1
  have h0' := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hgp.2)
  have h1' := mul_le_mul_of_nonneg_left h1 hgp.1
  nlinarith

end ShadowVerification.RatioSupport

end

end

section

open Set MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.Spherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

omit [InnerProductSpace ℝ E] in
theorem Ζt (x : Sphere E) : (x : E) ≠ 0 := by
  exact ne_of_mem_sphere x.property one_ne_zero

noncomputable def action (T : E ≃L[ℝ] E) (x : Sphere E) : Sphere E :=
  ⟨NormedSpace.normalize (T x), by
    rw [mem_sphere_zero_iff_norm]
    apply NormedSpace.norm_normalize
    exact (by simpa only [map_zero] using T.injective.ne (Ζt x))⟩

theorem Ζlk (T : E ≃L[ℝ] E) (x : Sphere E) :
    (action T x : E) = ‖T x‖⁻¹ • T x := rfl

theorem Ζoc (T : E ≃L[ℝ] E) (x : Sphere E) :
    action T.symm (action T x) = x := by
  apply Subtype.ext
  change NormedSpace.normalize (T.symm (‖T x‖⁻¹ • T x)) = (x : E)
  rw [map_smul, T.symm_apply_apply,
    NormedSpace.normalize_smul_of_pos (by
      apply inv_pos.mpr
      exact norm_pos_iff.mpr ((by simpa only [map_zero] using T.injective.ne (Ζt x)))),
    NormedSpace.normalize_eq_self_of_norm_eq_one]
  exact mem_sphere_zero_iff_norm.mp x.property

theorem Ζji (T : E ≃L[ℝ] E) : Continuous (action T) := by
  apply Continuous.subtype_mk
  change Continuous (fun x : Sphere E => ‖T x‖⁻¹ • T x)
  apply Continuous.smul
  · apply Continuous.inv₀
    · fun_prop
    · intro x
      exact norm_ne_zero_iff.mpr ((by simpa only [map_zero] using T.injective.ne (Ζt x)))
  · fun_prop

noncomputable def Ζkg (T : E ≃L[ℝ] E) : Sphere E ≃ₜ Sphere E where
  toFun := action T
  invFun := action T.symm
  left_inv := Ζoc T
  right_inv := Ζoc T.symm
  continuous_toFun := Ζji T
  continuous_invFun := Ζji T.symm

def shadow (A : Set (Sphere E)) : Set (Sphere E) :=
  {y | ∃ x ∈ A, inner ℝ (x : E) (y : E) = 0}

def Avoids (A B : Set (Sphere E)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, inner ℝ (x : E) (y : E) ≠ 0

theorem Ζhg (A B : Set (Sphere E)) :
    Avoids A B ↔ Disjoint B (shadow A) := by
  rw [Set.disjoint_left]
  constructor
  · intro h y hy hs
    obtain ⟨x, hx, hxy⟩ := hs
    exact h x hx y hy hxy
  · intro h x hx y hy hxy
    exact h hy ⟨x, hx, hxy⟩

theorem action_orthogonal_iff (T U : E ≃L[ℝ] E)
    (hdual : ∀ x y : E, inner ℝ (T x) (U y) = inner ℝ x y)
    (x y : Sphere E) :
    inner ℝ (action T x : E) (action U y : E) = 0 ↔ inner ℝ (x : E) (y : E) = 0 := by
  rw [Ζlk, Ζlk, real_inner_smul_left, real_inner_smul_right, hdual]
  have hx : ‖T x‖ ≠ 0 := norm_ne_zero_iff.mpr ((by simpa only [map_zero] using T.injective.ne (Ζt x)))
  have hy : ‖U y‖ ≠ 0 := norm_ne_zero_iff.mpr ((by simpa only [map_zero] using U.injective.ne (Ζt y)))
  simp [hx, hy]


section Measure
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

noncomputable def probability (mu : Measure E) : Measure (Sphere E) :=
  (mu.toSphere Set.univ)⁻¹ • mu.toSphere

variable (mu : Measure E) [mu.IsAddHaarMeasure]

theorem probability_univ : probability mu Set.univ = 1 := by
  unfold probability
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by intro h; exact mu.toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)

instance probability_isProbabilityMeasure : IsProbabilityMeasure (probability mu) :=
  ⟨probability_univ mu⟩

noncomputable def area (A : Set (Sphere E)) : ℝ := (probability mu).real A
noncomputable def Ζd (A : Set (Sphere E)) (T : E ≃L[ℝ] E) : ℝ :=
  area mu (action T '' A)

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [mu.IsAddHaarMeasure] in
theorem Ζcq (A : Set (Sphere E)) : 0 ≤ area mu A := ENNReal.toReal_nonneg

theorem Ζcr (A : Set (Sphere E)) : area mu A ≤ 1 := by
  exact (measureReal_mono (subset_univ A)).trans_eq (by simp)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem Ζn (T : E ≃L[ℝ] E) (A : Set (Sphere E))
    (hA : MeasurableSet A) : MeasurableSet (action T '' A) :=
  (Ζkg T).measurableEmbedding.measurableSet_image.mpr hA

end Measure
end ShadowVerification.Spherical

end

section

open Set Function MeasureTheory Metric
open scoped ENNReal Topology
namespace ShadowVerification.Radial
open Spherical

section Graph
variable {X : Type*} [MeasurableSpace X]

def graph (A : Set X) (r : X → Ioi (0 : ℝ)) : Set (X × Ioi (0 : ℝ)) :=
  {p | p.1 ∈ A ∧ p.2 < r p.1}

theorem measurable_graph (A : Set X) (r : X → Ioi (0 : ℝ))
    (hA : MeasurableSet A) (hr : Measurable r) : MeasurableSet (graph A r) :=
  (hA.preimage measurable_fst).inter (measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
    (measurable_subtype_coe.comp (hr.comp measurable_fst)))

theorem graph_measure (nu : Measure X) (d : ℕ) (A : Set X) (r : X → Ioi (0 : ℝ))
    (hA : MeasurableSet A) (hr : Measurable r) :
    (nu.prod (Measure.volumeIoiPow d)) (graph A r) =
      ∫⁻ x in A, ENNReal.ofReal ((r x).1 ^ (d + 1) / (d + 1)) ∂nu := by
  classical
  rw [Measure.prod_apply (measurable_graph A r hA hr), ← lintegral_indicator hA]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A
  · have heq : Prod.mk x ⁻¹' graph A r = Iio (r x) := by ext y; simp [graph, hx]
    simp only [heq, indicator_of_mem hx, Measure.volumeIoiPow_apply_Iio]
  · have heq : Prod.mk x ⁻¹' graph A r = ∅ := by ext y; simp [graph, hx]
    simp only [heq, measure_empty, indicator_of_notMem hx]
end Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

noncomputable def cone (A : Set (Sphere E)) (r : Sphere E → Ioi (0 : ℝ)) : Set E :=
  Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' graph A r)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in

theorem Ζpf (A : Set (Sphere E)) (r : Sphere E → Ioi (0 : ℝ)) :
    cone A r = (fun p : Sphere E × Ioi (0 : ℝ) => p.2.1 • (p.1 : E)) '' graph A r := by
  unfold cone
  rw [← Homeomorph.image_symm, image_image]
  rfl

noncomputable def cutoff (T : E ≃L[ℝ] E) (x : Sphere E) : Ioi (0 : ℝ) :=
  ⟨‖T x‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr
    (by simpa only [map_zero] using T.injective.ne (Ζt x)))⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem cutoff_continuous (T : E ≃L[ℝ] E) : Continuous (cutoff T) := by
  apply Continuous.subtype_mk
  apply Continuous.inv₀
  · fun_prop
  · intro x
    exact norm_ne_zero_iff.mpr (by simpa only [map_zero] using T.injective.ne (Ζt x))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in

theorem action_cone (T : E ≃L[ℝ] E) (A : Set (Sphere E)) :
    cone (action T '' A) (fun _ => ⟨1, by norm_num⟩) = T '' cone A (cutoff T) := by
  rw [Ζpf, Ζpf]
  ext z
  constructor
  · rintro ⟨⟨y, s⟩, ⟨⟨x, hx, rfl⟩, hs⟩, rfl⟩
    have hp : 0 < ‖T x‖ := norm_pos_iff.mpr
      (by simpa only [map_zero] using T.injective.ne (Ζt x))
    let t : Ioi (0 : ℝ) := ⟨s.1 / ‖T x‖, div_pos s.2 hp⟩
    refine ⟨t.1 • (x : E), ⟨(x, t), ⟨hx, ?_⟩, rfl⟩, ?_⟩
    · change s.1 / ‖T x‖ < ‖T x‖⁻¹
      change s.1 < (1 : ℝ) at hs
      simpa only [one_div] using (div_lt_div_of_pos_right hs hp)
    · change T (t.1 • (x : E)) = s.1 • (action T x : E)
      rw [map_smul, Ζlk, smul_smul]
      congr 1
  · rintro ⟨_, ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩, rfl⟩
    have hp : 0 < ‖T x‖ := norm_pos_iff.mpr
      (by simpa only [map_zero] using T.injective.ne (Ζt x))
    let t : Ioi (0 : ℝ) := ⟨s.1 * ‖T x‖, mul_pos s.2 hp⟩
    refine ⟨(action T x, t), ⟨⟨x, hx, rfl⟩, ?_⟩, ?_⟩
    · change s.1 * ‖T x‖ < 1
      change s.1 < ‖T x‖⁻¹ at hs
      simpa only [inv_mul_cancel₀ hp.ne'] using mul_lt_mul_of_pos_right hs hp
    · change t.1 • (action T x : E) = T (s.1 • (x : E))
      rw [Ζlk, smul_smul, map_smul]
      congr 1
      dsimp [t]
      field_simp

theorem cone_measure (mu : Measure E) [mu.IsAddHaarMeasure]
    (A : Set (Sphere E)) (r : Sphere E → Ioi (0 : ℝ))
    (hA : MeasurableSet A) (hr : Measurable r) :
    mu (cone A r) =
      ∫⁻ x in A, ENNReal.ofReal ((r x).1 ^ Module.finrank ℝ E / Module.finrank ℝ E)
        ∂mu.toSphere := by
  have hdim : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hp := (mu.measurePreserving_homeomorphUnitSphereProd).measure_preimage
    (measurable_graph A r hA hr).nullMeasurableSet
  rw [comap_subtype_coe_apply (measurableSet_singleton (0 : E)).compl] at hp
  change mu (cone A r) = _ at hp
  rw [hp, graph_measure mu.toSphere (Module.finrank ℝ E - 1) A r hA hr,
    Nat.sub_add_cancel hdim]
  have hdcast : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hdim
  rw [hdcast]

theorem dimension_cancel (N : ℕ) (hN : 0 < N) (a : ℝ) :
    (N : ℝ≥0∞) * ENNReal.ofReal (a / (N : ℝ)) = ENNReal.ofReal a := by
  rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  congr 1
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp

theorem Ζmt (mu : Measure E) [mu.IsAddHaarMeasure]
    (A : Set (Sphere E)) (r : Sphere E → Ioi (0 : ℝ))
    (hA : MeasurableSet A) (hr : Measurable r) :
    (Module.finrank ℝ E : ℝ≥0∞) * mu (cone A r) =
      ∫⁻ x in A, ENNReal.ofReal ((r x).1 ^ Module.finrank ℝ E) ∂mu.toSphere := by
  rw [cone_measure mu A r hA hr,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  apply lintegral_congr
  intro x
  exact dimension_cancel _ Module.finrank_pos _

theorem cone_one_measure (mu : Measure E) [mu.IsAddHaarMeasure]
    (A : Set (Sphere E)) (hA : MeasurableSet A) :
    (Module.finrank ℝ E : ℝ≥0∞) * mu (cone A (fun _ => ⟨1, by norm_num⟩)) = mu.toSphere A := by
  rw [Ζmt mu A _ hA measurable_const]
  simp

theorem toSphere_image (mu : Measure E) [mu.IsAddHaarMeasure]
    (T : E ≃L[ℝ] E) (A : Set (Sphere E)) (hA : MeasurableSet A) :
    mu.toSphere (action T '' A) =
      ENNReal.ofReal |LinearMap.det (T : E →ₗ[ℝ] E)| *
        ∫⁻ x in A, ENNReal.ofReal (‖T x‖⁻¹ ^ Module.finrank ℝ E) ∂mu.toSphere := by
  rw [← cone_one_measure mu (action T '' A) (Ζn T A hA),
    action_cone, mu.addHaar_image_continuousLinearEquiv]
  rw [mul_left_comm, Ζmt mu A (cutoff T) hA (cutoff_continuous T).measurable]
  rfl

theorem probability_image (mu : Measure E) [mu.IsAddHaarMeasure]
    (T : E ≃L[ℝ] E) (A : Set (Sphere E)) (hA : MeasurableSet A) :
    probability mu (action T '' A) =
      ENNReal.ofReal |LinearMap.det (T : E →ₗ[ℝ] E)| *
        ∫⁻ x in A, ENNReal.ofReal (‖T x‖⁻¹ ^ Module.finrank ℝ E) ∂probability mu := by
  unfold probability
  rw [Measure.smul_apply, smul_eq_mul, toSphere_image mu T A hA,
    Measure.restrict_smul, lintegral_smul_measure]
  exact mul_left_comm _ _ _

theorem Ζct (mu : Measure E) [mu.IsAddHaarMeasure]
    (T : E ≃L[ℝ] E) (A : Set (Sphere E)) (hA : MeasurableSet A) :
    Ζd mu A T = |LinearMap.det (T : E →ₗ[ℝ] E)| *
      ∫ x in A, ‖T x‖⁻¹ ^ Module.finrank ℝ E ∂probability mu := by
  let : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hf : Continuous (fun x : Sphere E => ‖T x‖⁻¹ ^ Module.finrank ℝ E) :=
    (continuous_subtype_val.comp (cutoff_continuous T)).pow _
  have hi : IntegrableOn (fun x : Sphere E => ‖T x‖⁻¹ ^ Module.finrank ℝ E) A
      (probability mu) :=
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hn : ∀ x : Sphere E, 0 ≤ ‖T x‖⁻¹ ^ Module.finrank ℝ E :=
    fun x => pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _
  have heq := ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)
  have hm : probability mu (action T '' A) = ENNReal.ofReal
      (|LinearMap.det (T : E →ₗ[ℝ] E)| *
        ∫ x in A, ‖T x‖⁻¹ ^ Module.finrank ℝ E ∂probability mu) := by
    rw [probability_image mu T A hA, ← heq, ENNReal.ofReal_mul (abs_nonneg _)]
  unfold Ζd area Measure.real
  rw [hm, ENNReal.toReal_ofReal]
  exact mul_nonneg (abs_nonneg _) (integral_nonneg hn)

end ShadowVerification.Radial

end

section

open Set MeasureTheory
open scoped ENNReal
namespace ShadowVerification.SphericalNull
open Spherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem subspace_section_null (V : Submodule ℝ E) (hV : V ≠ ⊤) :
    probability mu {x : Sphere E | (x : E) ∈ V} = 0 := by
  let A : Set (Sphere E) := {x | (x : E) ∈ V}
  have hA : MeasurableSet A :=
    V.closed_of_finiteDimensional.measurableSet.preimage continuous_subtype_val.measurable
  have hc : Radial.cone A (fun _ => ⟨1, by norm_num⟩) ⊆ (V : Set E) := by
    rw [Radial.Ζpf]
    rintro _ ⟨⟨x, r⟩, ⟨hx, _⟩, rfl⟩
    exact V.smul_mem r.val hx
  have hz := measure_mono_null hc (Measure.addHaar_submodule mu V hV)
  have hs := Radial.cone_one_measure mu A hA
  rw [hz, mul_zero] at hs
  change ((mu.toSphere univ)⁻¹ • mu.toSphere) A = 0
  simp only [Measure.smul_apply, smul_eq_mul, ← hs, mul_zero]

theorem singleton_null (hd : 1 < Module.finrank ℝ E) (x : Sphere E) :
    probability mu {x} = 0 := by
  let V : Submodule ℝ E := ℝ ∙ (x : E)
  have hV : V ≠ ⊤ := by
    intro heq
    have hf := finrank_span_singleton (K := ℝ) (Ζt x)
    change Module.finrank ℝ V = 1 at hf
    rw [heq, finrank_top] at hf
    omega
  apply measure_mono_null _ (subspace_section_null mu V hV)
  intro y hy
  have heq := mem_singleton_iff.mp hy
  subst y
  exact Submodule.mem_span_singleton_self (x : E)

theorem nullSingletonClass (hd : 1 < Module.finrank ℝ E) :
    NullSingletonClass (probability mu) :=
  ⟨singleton_null mu hd⟩

end ShadowVerification.SphericalNull

end

section

noncomputable section
open Set MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.LatitudeCoordinate

theorem Ζne (f g : ℝ → ℝ) (S : Set ℝ)
    (hf : Differentiable ℝ f) (hg : DifferentiableOn ℝ g S)
    (hmap : ∀ t, f t ∈ S) (hgf : ∀ t, g (f t) = t)
    (hfg : ∀ t ∈ S, f (g t) = t) (N : Set ℝ) :
    volume (f ⁻¹' N) = 0 ↔ volume (N ∩ S) = 0 := by
  have he : f '' (f ⁻¹' N) = N ∩ S := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hs, hmap s⟩
    · intro ht
      exact ⟨g t, by simpa only [mem_preimage, hfg t ht.2] using ht.1, hfg t ht.2⟩
  have hi : g '' (N ∩ S) = f ⁻¹' N := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      simpa only [mem_preimage, hfg s hs.2] using hs.1
    · intro ht
      exact ⟨f t, ⟨ht, hmap t⟩, hgf t⟩
  constructor
  · intro h
    rw [← he]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf.differentiableOn h
  · intro h
    erw [← hi]
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hg.mono inter_subset_right) h

def squeeze (t : ℝ) : ℝ := OpenPartialHomeomorph.univUnitBall t
def unsqueeze (t : ℝ) : ℝ := OpenPartialHomeomorph.univUnitBall.symm t

theorem squeeze_formula (t : ℝ) : squeeze t = t / Real.sqrt (1 + t ^ 2) := by
  simp only [squeeze, OpenPartialHomeomorph.univUnitBall_apply, Real.norm_eq_abs,
    sq_abs, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem normalized_formula (r t : ℝ) (hr : 0 < r) :
    squeeze (t / r) = t / Real.sqrt (t ^ 2 + r ^ 2) := by
  rw [squeeze_formula]
  have hb : 1 + (t / r) ^ 2 = (t ^ 2 + r ^ 2) / r ^ 2 := by field_simp; ring
  rw [hb, Real.sqrt_div (by positivity), Real.sqrt_sq hr.le]
  field_simp

theorem squeeze_mem (t : ℝ) : squeeze t ∈ ball (0 : ℝ) 1 :=
  OpenPartialHomeomorph.univUnitBall.map_source (mem_univ t)

theorem unsqueeze_squeeze (t : ℝ) : unsqueeze (squeeze t) = t :=
  OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ t)

theorem squeeze_unsqueeze (t : ℝ) (ht : t ∈ ball (0 : ℝ) 1) : squeeze (unsqueeze t) = t :=
  OpenPartialHomeomorph.univUnitBall.right_inv ht

theorem Ζmu (r : ℝ) (hr : 0 < r) (N : Set ℝ) :
    volume ((fun t => t / Real.sqrt (t ^ 2 + r ^ 2)) ⁻¹' N) = 0 ↔
      volume (N ∩ Ioo (-1) 1) = 0 := by
  have hf : Differentiable ℝ (fun t => squeeze (t / r)) :=
    (OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).differentiable (by norm_num) |>.comp
      (differentiable_id.div_const r)
  have hg : DifferentiableOn ℝ (fun t => r * unsqueeze t) (ball (0 : ℝ) 1) :=
    ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).differentiableOn (by norm_num)).const_mul r
  have h := Ζne (fun t => squeeze (t / r)) (fun t => r * unsqueeze t)
    (ball (0 : ℝ) 1) hf hg (fun t => squeeze_mem (t / r))
    (fun t => by rw [unsqueeze_squeeze]; field_simp)
    (fun t ht => by rw [mul_div_cancel_left₀ _ hr.ne', squeeze_unsqueeze t ht]) N
  simpa only [normalized_formula r _ hr, Real.ball_eq_Ioo, zero_sub, zero_add] using h

end ShadowVerification.LatitudeCoordinate

end

end

section

noncomputable section
open Set MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.DirectionNull
open Spherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]

def rays (A : Set (Sphere E)) : Set E :=
  Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' (A ×ˢ (univ : Set (Ioi (0 : ℝ)))))

theorem radial_mass_ne_zero (d : ℕ) : Measure.volumeIoiPow d univ ≠ 0 := by
  have hp : 0 < Measure.volumeIoiPow d (Iio (⟨1, by norm_num⟩ : Ioi (0 : ℝ))) := by
    rw [Measure.volumeIoiPow_apply_Iio]
    positivity
  exact ne_of_gt (hp.trans_le (measure_mono (subset_univ _)))

variable (mu : Measure E) [mu.IsAddHaarMeasure]

omit [Nontrivial E] in

theorem null_iff_rays (A : Set (Sphere E)) (hA : MeasurableSet A) :
    probability mu A = 0 ↔ mu (rays A) = 0 := by
  have hp := mu.measurePreserving_homeomorphUnitSphereProd.measure_preimage
    (hA.prod MeasurableSet.univ).nullMeasurableSet
  rw [comap_subtype_coe_apply (measurableSet_singleton (0 : E)).compl] at hp
  change mu (rays A) = (mu.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)))
    (A ×ˢ univ) at hp
  rw [Measure.prod_prod] at hp
  rw [hp]
  simp only [probability, Measure.smul_apply, smul_eq_mul, mul_eq_zero,
    ENNReal.inv_eq_zero, measure_ne_top, false_or, radial_mass_ne_zero, or_false]

def ratio (a : Sphere E) (z : E) : ℝ := inner ℝ (a : E) z / ‖z‖

omit [Nontrivial E] [FiniteDimensional ℝ E] [mu.IsAddHaarMeasure] in
theorem ratio_measurable (a : Sphere E) : Measurable (ratio a) := by
  exact (continuous_const.inner continuous_id).measurable.div continuous_norm.measurable

omit mu [mu.IsAddHaarMeasure] [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E] in
theorem rays_latitude (a : Sphere E) (N : Set ℝ) :
    rays {x : Sphere E | inner ℝ (a : E) (x : E) ∈ N} = (ratio a ⁻¹' N) \ {0} := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hn : (v : E) ≠ 0 := v.property
    refine ⟨?_, by simpa using hn⟩
    change inner ℝ (a : E) ((homeomorphUnitSphereProd E v).1 : E) ∈ N ∧ True at hv
    have hv' := hv.1
    simpa only [ratio, mem_preimage, homeomorphUnitSphereProd_apply_fst_coe,
      inner_smul_right, smul_eq_mul, div_eq_inv_mul] using hv'
  · intro hz
    let v : ({0}ᶜ : Set E) := ⟨z, hz.2⟩
    refine ⟨v, ?_, rfl⟩
    change inner ℝ (a : E) ((homeomorphUnitSphereProd E v).1 : E) ∈ N ∧ True
    refine ⟨?_, trivial⟩
    simpa only [ratio, mem_preimage, homeomorphUnitSphereProd_apply_fst_coe,
      inner_smul_right, smul_eq_mul, div_eq_inv_mul] using hz.1

theorem latitude_null_iff (a : Sphere E) (N : Set ℝ) (hN : MeasurableSet N) :
    probability mu {x : Sphere E | inner ℝ (a : E) (x : E) ∈ N} = 0 ↔
      mu (ratio a ⁻¹' N) = 0 := by
  have hA : MeasurableSet {x : Sphere E | inner ℝ (a : E) (x : E) ∈ N} :=
    hN.preimage (continuous_const.inner continuous_subtype_val).measurable
  exact (null_iff_rays mu _ hA).trans (by
    rw [rays_latitude, measure_sdiff_null (measure_singleton (0 : E))])

end ShadowVerification.DirectionNull

end

end

section

noncomputable section
open Set MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.AxisCoordinates
open Spherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def perpendicular (a : Sphere E) : Submodule ℝ E := (ℝ ∙ (a : E))ᗮ

def equivalence (a : Sphere E) : (ℝ × perpendicular a) ≃ₗ[ℝ] E :=
  ((LinearEquiv.toSpanNonzeroSingleton ℝ E (a : E) (Ζt a)).prodCongr
    (LinearEquiv.refl ℝ (perpendicular a))).trans
    ((ℝ ∙ (a : E)).prodEquivOfIsCompl (perpendicular a) (ℝ ∙ (a : E)).isCompl_orthogonal)

omit [FiniteDimensional ℝ E] in
theorem equivalence_apply (a : Sphere E) (t : ℝ) (v : perpendicular a) :
    equivalence a (t,v) = t • (a : E) + (v : E) := rfl

omit [FiniteDimensional ℝ E] in
theorem Ζho (a : Sphere E) (v : perpendicular a) :
    inner ℝ (a : E) (v : E) = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property

omit [FiniteDimensional ℝ E] in
theorem inner_equivalence (a : Sphere E) (t : ℝ) (v : perpendicular a) :
    inner ℝ (a : E) (equivalence a (t,v)) = t := by
  rw [equivalence_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp a.property, Ζho]
  simp

omit [FiniteDimensional ℝ E] in
theorem Ζmv (a : Sphere E) (t : ℝ) (v : perpendicular a) :
    ‖equivalence a (t,v)‖ ^ 2 = t ^ 2 + ‖v‖ ^ 2 := by
  rw [equivalence_apply, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
    mem_sphere_zero_iff_norm.mp a.property, inner_smul_left, Ζho]
  simp [sq_abs]

omit [FiniteDimensional ℝ E] in
theorem ratio_equivalence (a : Sphere E) (t : ℝ) (v : perpendicular a) :
    DirectionNull.ratio a (equivalence a (t,v)) = t / Real.sqrt (t ^ 2 + ‖v‖ ^ 2) := by
  unfold DirectionNull.ratio
  rw [inner_equivalence, ← Ζmv, Real.sqrt_sq (norm_nonneg _)]

theorem Ζgf (a : Sphere E) :
    Module.finrank ℝ (perpendicular a) + 1 = Module.finrank ℝ E := by
  have h := (ℝ ∙ (a : E)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (Ζt a)] at h
  change 1 + Module.finrank ℝ (perpendicular a) = Module.finrank ℝ E at h
  omega

theorem Ζbp (a : Sphere E) (hd : 1 < Module.finrank ℝ E) :
    Nontrivial (perpendicular a) := by
  have h : 0 < Module.finrank ℝ (perpendicular a) := by
    have he := Ζgf a
    omega
  exact Module.finrank_pos_iff.mp h

variable [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem ambient_null_iff (a : Sphere E) (S : Set E) (hS : MeasurableSet S) :
    mu S = 0 ↔
      (volume.prod (Measure.addHaar : Measure (perpendicular a))) ((equivalence a) ⁻¹' S) = 0 := by
  have h := ae_comp_linearMap_mem_iff (equivalence a).toLinearMap
    (volume.prod (Measure.addHaar : Measure (perpendicular a))) mu
    (equivalence a).surjective hS.compl
  simpa only [ae_iff, mem_compl_iff, not_not, ofPred_mem_eq, LinearEquiv.coe_coe, preimage] using h.symm

end ShadowVerification.AxisCoordinates

end

end

section

open Set Filter MeasureTheory Metric
open scoped Topology
namespace ShadowVerification.Parametric

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem Ζdn (mu : Measure X) [IsFiniteMeasure mu]
    (F D : ℝ → X → ℝ) (t₀ : ℝ)
    (hF : Continuous (fun p : ℝ × X => F p.1 p.2))
    (hD : Continuous (fun p : ℝ × X => D p.1 p.2))
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (D t x) t) :
    HasDerivAt (fun t => ∫ x, F t x ∂mu) (∫ x, D t₀ x ∂mu) t₀ := by
  have hFt : ∀ t, Continuous (F t) := fun t => hF.comp (continuous_const.prodMk continuous_id)
  have hDt : ∀ t, Continuous (D t) := fun t => hD.comp (continuous_const.prodMk continuous_id)
  have hK : IsCompact ((closedBall t₀ 1) ×ˢ (univ : Set X)) :=
    (isCompact_closedBall t₀ 1).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.bddAbove_image hD.norm.continuousOn
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := ball t₀ 1) (bound := fun _ => C) (ball_mem_nhds t₀ (by norm_num))
    (Filter.Eventually.of_forall (fun t => (hFt t).aestronglyMeasurable))
    ((hFt t₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hDt t₀).aestronglyMeasurable _ (integrable_const C) _).2
  · apply Filter.Eventually.of_forall
    intro x t ht
    exact hC ⟨(t, x), ⟨mem_closedBall.mpr (mem_ball.mp ht).le, mem_univ x⟩, rfl⟩
  · exact Filter.Eventually.of_forall (fun x t _ => hd t x)

theorem Ζmk (mu : Measure X) [IsFiniteMeasure mu]
    (F D DD : ℝ → X → ℝ) (t₀ : ℝ)
    (hF : Continuous (fun p : ℝ × X => F p.1 p.2))
    (hD : Continuous (fun p : ℝ × X => D p.1 p.2))
    (hDD : Continuous (fun p : ℝ × X => DD p.1 p.2))
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (D t x) t)
    (hdd : ∀ t x, HasDerivAt (fun s => D s x) (DD t x) t) :
    deriv (deriv (fun t => ∫ x, F t x ∂mu)) t₀ = ∫ x, DD t₀ x ∂mu := by
  have heq : deriv (fun t => ∫ x, F t x ∂mu) = fun t => ∫ x, D t x ∂mu :=
    funext (fun t => (Ζdn mu F D t hF hD hd).deriv)
  rw [heq]
  exact (Ζdn mu D DD t₀ hD hDD hdd).deriv

end ShadowVerification.Parametric

end

section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace ShadowVerification.Parametric

variable {P X F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ P] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [NormedSpace ℝ F] in

theorem Ζhp (U : Set P) (hU : IsOpen U) (F₀ : P → X → F)
    (hF : ContinuousOn (fun z : P × X => F₀ z.1 z.2) (U ×ˢ univ))
    (p : P) (hp : p ∈ U) :
    ∃ r > 0, ball p r ⊆ U ∧ ∃ C : ℝ,
      ∀ q ∈ ball p r, ∀ x : X, ‖F₀ q x‖ ≤ C := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  have hr : 0 < ε / 2 := half_pos hε
  have hclosed : closedBall p (ε / 2) ⊆ U := by
    intro q hq
    exact hsub (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hq) (by linarith)))
  have hK : IsCompact (closedBall p (ε / 2) ×ˢ (univ : Set X)) :=
    (isCompact_closedBall p (ε / 2)).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.bddAbove_image (hF.norm.mono (by
    intro z hz
    exact ⟨hclosed hz.1, hz.2⟩))
  refine ⟨ε / 2, hr, fun q hq => hclosed (ball_subset_closedBall hq), C, ?_⟩
  intro q hq x
  exact hC ⟨(q, x), ⟨ball_subset_closedBall hq, mem_univ x⟩, rfl⟩

omit [NormedSpace ℝ P] [ProperSpace P] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ F] in

theorem Ζcj (U : Set P) (F₀ : P → X → F)
    (hF : ContinuousOn (fun z : P × X => F₀ z.1 z.2) (U ×ˢ univ))
    (p : P) (hp : p ∈ U) : Continuous (F₀ p) := by
  simpa only [Function.comp_def, id_eq] using! hF.comp_continuous
    (continuous_const.prodMk continuous_id) (fun x => ⟨hp, mem_univ x⟩)

omit [NormedSpace ℝ P] in

theorem Ζkh (mu : Measure X) [IsFiniteMeasure mu]
    (U : Set P) (hU : IsOpen U) (F₀ : P → X → F)
    (hF : ContinuousOn (fun z : P × X => F₀ z.1 z.2) (U ×ˢ univ))
    (p : P) (hp : p ∈ U) : ContinuousAt (fun q => ∫ x, F₀ q x ∂mu) p := by
  obtain ⟨r, hr, hsub, C, hC⟩ := Ζhp U hU F₀ hF p hp
  apply continuousAt_of_dominated (bound := fun _ => C)
  · filter_upwards [hU.mem_nhds hp] with q hq
    exact (Ζcj U F₀ hF q hq).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds p hr] with q hq
    exact Filter.Eventually.of_forall (hC q hq)
  · exact integrable_const C
  · apply Filter.Eventually.of_forall
    intro x
    have hc := hF.continuousAt ((hU.prod (isOpen_univ : IsOpen (univ : Set X))).mem_nhds
      (show (p, x) ∈ U ×ˢ (univ : Set X) from ⟨hp, mem_univ x⟩))
    simpa only [Function.comp_def] using
      hc.comp (f := fun q : P => (q, x)) (continuousAt_id.prodMk continuousAt_const)

theorem Ζfd (mu : Measure X) [IsFiniteMeasure mu]
    (U : Set P) (hU : IsOpen U) (F₀ : P → X → F) (D : P → X → P →L[ℝ] F)
    (hF : ContinuousOn (fun z : P × X => F₀ z.1 z.2) (U ×ˢ univ))
    (hD : ContinuousOn (fun z : P × X => D z.1 z.2) (U ×ˢ univ))
    (hd : ∀ q ∈ U, ∀ x, HasFDerivAt (fun t => F₀ t x) (D q x) q)
    (p : P) (hp : p ∈ U) :
    HasFDerivAt (fun q => ∫ x, F₀ q x ∂mu) (∫ x, D p x ∂mu) p := by
  obtain ⟨r, hr, hsub, C, hC⟩ := Ζhp U hU D hD p hp
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball p r) (bound := fun _ => C) (ball_mem_nhds p hr)
  · filter_upwards [hU.mem_nhds hp] with q hq
    exact (Ζcj U F₀ hF q hq).aestronglyMeasurable
  · exact (Ζcj U F₀ hF p hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (Ζcj U D hD p hp).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x q hq => hC q hq x)
  · exact integrable_const C
  · exact Filter.Eventually.of_forall (fun x q hq => hd q (hsub hq) x)

theorem Ζle (mu : Measure X) [IsFiniteMeasure mu]
    (U : Set P) (hU : IsOpen U) (F₀ : P → X → F)
    (D : P → X → P →L[ℝ] F) (DD : P → X → P →L[ℝ] P →L[ℝ] F)
    (hF : ContinuousOn (fun z : P × X => F₀ z.1 z.2) (U ×ˢ univ))
    (hD : ContinuousOn (fun z : P × X => D z.1 z.2) (U ×ˢ univ))
    (hDD : ContinuousOn (fun z : P × X => DD z.1 z.2) (U ×ˢ univ))
    (hd : ∀ q ∈ U, ∀ x, HasFDerivAt (fun t => F₀ t x) (D q x) q)
    (hdd : ∀ q ∈ U, ∀ x, HasFDerivAt (fun t => D t x) (DD q x) q) :
    ContDiffOn ℝ 2 (fun q => ∫ x, F₀ q x ∂mu) U := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
  refine ⟨fun q => ∫ x, D q x ∂mu, ⟨U, hU.mem_nhds hp, ?_⟩, ?_⟩
  · exact fun q hq => Ζfd mu U hU F₀ D hF hD hd q hq
  · apply (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
    refine ⟨fun q => ∫ x, DD q x ∂mu, ⟨U, hU.mem_nhds hp, ?_⟩, ?_⟩
    · exact fun q hq => Ζfd mu U hU D DD hD hDD hdd q hq
    · have hc : ContinuousOn (fun q => ∫ x, DD q x ∂mu) U :=
        fun q hq => (Ζkh mu U hU DD hDD q hq).continuousWithinAt
      exact (contDiffOn_zero.mpr hc).contDiffAt (hU.mem_nhds hp)

end ShadowVerification.Parametric

end

section

open Set Filter MeasureTheory
open scoped Topology

namespace ShadowVerification.Joint

variable {P Y F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def Ζgc (F₀ : P → Y → F) (p : P) (y : Y) : P →L[ℝ] F :=
  fderiv ℝ (fun q => F₀ q y) p

theorem Ζgg (k : ℕ) (F₀ : P → Y → F) (p : P) (y : Y)
    (hF : ContDiffAt ℝ (k + 1) (Function.uncurry F₀) (p, y)) :
    ContDiffAt ℝ k (Function.uncurry (Ζgc F₀)) (p, y) := by
  have hlift : ContDiffAt ℝ (k + 1)
      (Function.uncurry (fun z : P × Y => fun q : P => F₀ q z.2)) ((p, y), p) := by
    exact hF.comp ((p, y), p) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact hlift.fderiv contDiffAt_fst (by simp)

theorem hasFDerivAt_fibre (F₀ : P → Y → F) (p : P) (y : Y)
    (hF : ContDiffAt ℝ 1 (Function.uncurry F₀) (p, y)) :
    HasFDerivAt (fun q => F₀ q y) (Ζgc F₀ p y) p := by
  have hc : ContDiffAt ℝ 1 (fun q => F₀ q y) p :=
    hF.comp p (contDiffAt_id.prodMk contDiffAt_const)
  exact (hc.differentiableAt (by norm_num)).hasFDerivAt

variable {X : Type*} [TopologicalSpace X]

omit [NormedSpace ℝ P] [NormedSpace ℝ Y] [NormedSpace ℝ F] in

theorem Ζdo (U : Set P) (F₀ : P → Y → F)
    (e : X → Y) (he : Continuous e)
    (hF : ∀ p ∈ U, ∀ x, ContinuousAt (Function.uncurry F₀) (p, e x)) :
    ContinuousOn (fun z : P × X => F₀ z.1 (e z.2)) (U ×ˢ univ) := by
  intro z hz
  exact ((hF z.1 hz.1 z.2).comp
    (f := fun w : P × X => (w.1, e w.2))
    (continuousAt_fst.prodMk (he.continuousAt.comp continuousAt_snd))).continuousWithinAt

variable [ProperSpace P]
  [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem contDiffOn_integral_joint (mu : Measure X) [IsFiniteMeasure mu]
    (U : Set P) (hU : IsOpen U) (F₀ : P → Y → F) (e : X → Y) (he : Continuous e)
    (hF : ∀ p ∈ U, ∀ x, ContDiffAt ℝ 2 (Function.uncurry F₀) (p, e x)) :
    ContDiffOn ℝ 2 (fun p => ∫ x, F₀ p (e x) ∂mu) U := by
  let D := Ζgc F₀
  let DD := Ζgc D
  have hD : ∀ p ∈ U, ∀ x, ContDiffAt ℝ 1 (Function.uncurry D) (p, e x) :=
    fun p hp x => Ζgg 1 F₀ p (e x) (hF p hp x)
  have hDD : ∀ p ∈ U, ∀ x, ContDiffAt ℝ 0 (Function.uncurry DD) (p, e x) :=
    fun p hp x => Ζgg 0 D p (e x) (hD p hp x)
  apply Parametric.Ζle mu U hU
    (fun p x => F₀ p (e x)) (fun p x => D p (e x)) (fun p x => DD p (e x))
  · exact Ζdo U F₀ e he (fun p hp x => (hF p hp x).continuousAt)
  · exact Ζdo U D e he (fun p hp x => (hD p hp x).continuousAt)
  · exact Ζdo U DD e he (fun p hp x => (hDD p hp x).continuousAt)
  · exact fun p hp x => hasFDerivAt_fibre F₀ p (e x) ((hF p hp x).of_le (by norm_num))
  · exact fun p hp x => hasFDerivAt_fibre D p (e x) (hD p hp x)

end ShadowVerification.Joint

end

section

open Filter
open scoped Topology
namespace ShadowVerification.Projective

theorem rpow_second_deriv_at_one (q dq : ℝ → ℝ) (c p : ℝ)
    (hq : ∀ t, HasDerivAt q (dq t) t) (hq0 : q 0 = 1)
    (hdq : HasDerivAt dq c 0) :
    deriv (deriv (fun t => (q t) ^ p)) 0 =
      p * (p - 1) * (dq 0) ^ 2 + p * c := by
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), q t ≠ 0 :=
    (hq 0).continuousAt.eventually_ne (by simpa only [hq0] using one_ne_zero)
  have heq : deriv (fun t => (q t) ^ p) =ᶠ[𝓝 0]
      fun t => dq t * p * (q t) ^ (p - 1) := by
    filter_upwards [hne] with t ht
    exact ((hq t).rpow_const (Or.inl ht)).deriv
  rw [heq.deriv_eq]
  have hd := (hdq.mul_const p).mul
    ((hq 0).rpow_const (p := p - 1) (Or.inl (by simpa only [hq0] using one_ne_zero)))
  have hd' : deriv (fun t => dq t * p * q t ^ (p - 1)) 0 =
      c * p * q 0 ^ (p - 1) + dq 0 * p * (dq 0 * (p - 1) * q 0 ^ (p - 1 - 1)) := hd.deriv
  rw [hd']
  simp only [hq0, Real.one_rpow]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def flow (H : E →L[ℝ] E) (x : E) (t : ℝ) : E :=
  (NormedSpace.exp (t • H)) x

omit [CompleteSpace E] in
theorem Ζdc (H : E →L[ℝ] E) (x : E) : flow H x 0 = x := by
  simp [flow]

theorem Ζcf (H : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (flow H x) (flow H (H x) t) t := by
  unfold flow
  simpa only [mul_apply_eq_comp, map_zero, add_zero] using!
    (hasDerivAt_exp_smul_const H t).clm_apply (hasDerivAt_const t x)

noncomputable def Ζbl (H : E →L[ℝ] E) (x : E) (t : ℝ) : ℝ :=
  inner ℝ (flow H x t) (flow H x t)

noncomputable def Ζcc (H : E →L[ℝ] E) (x : E) (t : ℝ) : ℝ :=
  2 * inner ℝ (flow H x t) (flow H (H x) t)

theorem Ζhq (H : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (Ζbl H x) (Ζcc H x t) t := by
  have h := (Ζcf H x t).inner ℝ (Ζcf H x t)
  unfold Ζbl Ζcc
  simpa only [
    real_inner_comm (flow H (H x) t) (flow H x t), two_mul] using! h

theorem flowNormSqD_hasDeriv_zero (H : E →L[ℝ] E) (x : E)
    (hH : ∀ u v : E, inner ℝ (H u) v = inner ℝ u (H v)) :
    HasDerivAt (Ζcc H x) (4 * inner ℝ x (H (H x))) 0 := by
  have h := ((Ζcf H x 0).inner ℝ (Ζcf H (H x) 0)).const_mul 2
  have heq : 2 * (inner ℝ (flow H x 0) (flow H (H (H x)) 0) +
      inner ℝ (flow H (H x) 0) (flow H (H x) 0)) = 4 * inner ℝ x (H (H x)) := by
    simp only [Ζdc, hH x (H x)]
    ring
  rw [heq] at h
  exact h

noncomputable def Ζcs (N : ℝ) (H : E →L[ℝ] E) (x : E) (t : ℝ) : ℝ :=
  (Ζbl H x t) ^ (-N / 2)



theorem Ζml (N : ℝ) (H : E →L[ℝ] E) (x : E)
    (hx : ‖x‖ = 1)
    (hH : ∀ u v : E, inner ℝ (H u) v = inner ℝ u (H v)) :
    deriv (deriv (Ζcs N H x)) 0 =
      N * (N + 2) * (inner ℝ x (H x)) ^ 2 - 2 * N * inner ℝ x (H (H x)) := by
  unfold Ζcs
  rw [rpow_second_deriv_at_one (Ζbl H x) (Ζcc H x)
    (4 * inner ℝ x (H (H x))) (-N / 2)
    (Ζhq H x)
    (by simp [Ζbl, Ζdc, hx])
    (flowNormSqD_hasDeriv_zero H x hH)]
  simp only [Ζcc, Ζdc]
  ring

omit [CompleteSpace E] in

theorem Ζjs (N : ℕ) (H : E →L[ℝ] E) (x : E) (t : ℝ) :
    Ζcs (N : ℝ) H x t = ‖flow H x t‖⁻¹ ^ N := by
  unfold Ζcs Ζbl
  rw [real_inner_self_eq_norm_sq,
    ← Real.rpow_natCast_mul (norm_nonneg _) 2]
  have heq : (2 : ℝ) * (-(N : ℝ) / 2) = -(N : ℝ) := by ring
  rw [Nat.cast_ofNat, heq, Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]

theorem Ζgw (H : E →L[ℝ] E) (t : ℝ) :
    IsUnit (NormedSpace.exp (t • H)) := by
  apply NormedSpace.isUnit_exp_of_mem_ball (𝕂 := ℝ)
  rw [NormedSpace.expSeries_radius_eq_top]
  exact edist_lt_top _ _

noncomputable def Ζj (H : E →L[ℝ] E) (t : ℝ) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofUnit (Ζgw H t).unit

theorem Ζbx (H : E →L[ℝ] E) (t : ℝ) (x : E) :
    Ζj H t x = flow H x t := by
  change ((Ζgw H t).unit : E →L[ℝ] E) x = _
  rw [(Ζgw H t).unit_spec]
  rfl

end ShadowVerification.Projective

end

section

open Set MeasureTheory
namespace ShadowVerification.Projective
open Spherical Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem Ζco (mu : Measure E) [mu.IsAddHaarMeasure]
    (H : E →L[ℝ] E) (A : Set (Sphere E)) (hA : MeasurableSet A) (t : ℝ) :
    Ζd mu A (Ζj H t) =
      |LinearMap.det (Ζj H t : E →ₗ[ℝ] E)| *
        ∫ x in A, Ζcs (Module.finrank ℝ E : ℝ) H (x : E) t ∂probability mu := by
  rw [Ζct mu (Ζj H t) A hA]
  simp_rw [Ζbx, Ζjs]

end ShadowVerification.Projective

end

section

open Set MeasureTheory
namespace ShadowVerification.Projective
open Spherical Parametric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem Ζgh (H : E →L[ℝ] E) :
    Continuous (fun p : ℝ × E => flow H p.2 p.1) := by
  have hc : Continuous (fun t : ℝ => NormedSpace.exp (t • H)) :=
    continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_exp_smul_const H t).continuousAt)
  exact (hc.comp continuous_fst).clm_apply continuous_snd

theorem Ζii (H : E →L[ℝ] E) (x : E) (hx : x ≠ 0) (t : ℝ) :
    Ζbl H x t ≠ 0 := by
  have hne : flow H x t ≠ 0 := by
    rw [← Ζbx]
    simpa only [map_zero] using (Ζj H t).injective.ne hx
  rw [Ζbl, real_inner_self_eq_norm_sq]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr hne)

noncomputable def flowNormSqDD (H : E →L[ℝ] E) (x : E) (t : ℝ) : ℝ :=
  2 * (inner ℝ (flow H x t) (flow H (H (H x)) t) +
    inner ℝ (flow H (H x) t) (flow H (H x) t))

theorem flowNormSqD_hasDeriv (H : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (Ζcc H x) (flowNormSqDD H x t) t := by
  exact ((Ζcf H x t).inner ℝ (Ζcf H (H x) t)).const_mul 2

noncomputable def Ζki (N : ℝ) (H : E →L[ℝ] E) (x : E) (t : ℝ) : ℝ :=
  Ζcc H x t * (-N / 2) * Ζbl H x t ^ (-N / 2 - 1)

noncomputable def densityDD (N : ℝ) (H : E →L[ℝ] E) (x : E) (t : ℝ) : ℝ :=
  flowNormSqDD H x t * (-N / 2) * Ζbl H x t ^ (-N / 2 - 1) +
    Ζcc H x t * (-N / 2) *
      (Ζcc H x t * (-N / 2 - 1) * Ζbl H x t ^ (-N / 2 - 1 - 1))

theorem Ζkj (N : ℝ) (H : E →L[ℝ] E) (x : E) (hx : x ≠ 0) (t : ℝ) :
    HasDerivAt (Ζcs N H x) (Ζki N H x t) t := by
  exact (Ζhq H x t).rpow_const (Or.inl (Ζii H x hx t))

theorem densityD_hasDeriv (N : ℝ) (H : E →L[ℝ] E) (x : E) (hx : x ≠ 0) (t : ℝ) :
    HasDerivAt (Ζki N H x) (densityDD N H x t) t := by
  exact ((flowNormSqD_hasDeriv H x t).mul_const (-N / 2)).mul
    ((Ζhq H x t).rpow_const (Or.inl (Ζii H x hx t)))

theorem Ζbq (N : ℝ) (H : E →L[ℝ] E) :
    Continuous (fun p : ℝ × Sphere E => Ζcs N H (p.2 : E) p.1) ∧
    Continuous (fun p : ℝ × Sphere E => Ζki N H (p.2 : E) p.1) ∧
    Continuous (fun p : ℝ × Sphere E => densityDD N H (p.2 : E) p.1) := by
  have hX : Continuous (fun p : ℝ × Sphere E => (p.2 : E)) :=
    continuous_subtype_val.comp continuous_snd
  have h0 := (Ζgh H).comp (continuous_fst.prodMk hX)
  have h1 := (Ζgh H).comp (continuous_fst.prodMk (H.continuous.comp hX))
  have h2 := (Ζgh H).comp
    (continuous_fst.prodMk (H.continuous.comp (H.continuous.comp hX)))
  have hq : Continuous (fun p : ℝ × Sphere E => Ζbl H (p.2 : E) p.1) :=
    h0.inner h0
  have hd : Continuous (fun p : ℝ × Sphere E => Ζcc H (p.2 : E) p.1) :=
    (h0.inner h1).const_mul 2
  have hdd : Continuous (fun p : ℝ × Sphere E => flowNormSqDD H (p.2 : E) p.1) :=
    ((h0.inner h2).add (h1.inner h1)).const_mul 2
  have hp (c : ℝ) : Continuous (fun p : ℝ × Sphere E => Ζbl H (p.2 : E) p.1 ^ c) :=
    hq.rpow_const (fun p => Or.inl (Ζii H p.2 (Ζt p.2) p.1))
  exact ⟨hp _, (hd.mul_const _).mul (hp _),
    ((hdd.mul_const _).mul (hp _)).add
      ((hd.mul_const _).mul ((hd.mul_const _).mul (hp _)))⟩

omit [CompleteSpace E] in
theorem densityD_zero (N : ℝ) (H : E →L[ℝ] E) (x : Sphere E) :
    Ζki N H (x : E) 0 = -N * inner ℝ (x : E) (H x) := by
  have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  simp only [Ζki, Ζcc, Ζbl, Ζdc,
    real_inner_self_eq_norm_sq, hx, one_pow, Real.one_rpow]
  ring

theorem densityDD_zero (N : ℝ) (H : E →L[ℝ] E) (x : Sphere E)
    (hH : ∀ u v : E, inner ℝ (H u) v = inner ℝ u (H v)) :
    densityDD N H (x : E) 0 =
      N * (N + 2) * (inner ℝ (x : E) (H x)) ^ 2 -
        2 * N * inner ℝ (x : E) (H (H x)) := by
  have heq : deriv (Ζcs N H (x : E)) = Ζki N H (x : E) :=
    funext (fun t => (Ζkj N H x (Ζt x) t).deriv)
  rw [← (densityD_hasDeriv N H x (Ζt x) 0).deriv, ← heq]
  exact Ζml N H x (mem_sphere_zero_iff_norm.mp x.property) hH

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

noncomputable def Ζah (mu : Measure (Sphere E)) (A : Set (Sphere E))
    (N : ℝ) (H : E →L[ℝ] E) (t : ℝ) : ℝ :=
  ∫ x in A, Ζcs N H (x : E) t ∂mu

theorem densityIntegral_hasDeriv (mu : Measure (Sphere E)) [IsFiniteMeasure mu]
    (A : Set (Sphere E)) (N : ℝ) (H : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (Ζah mu A N H) (∫ x in A, Ζki N H (x : E) t ∂mu) t := by
  let : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact Ζdn (mu.restrict A) _ _ t
    (Ζbq N H).1 (Ζbq N H).2.1
    (fun t x => Ζkj N H x (Ζt x) t)


theorem Ζnf (mu : Measure (Sphere E)) [IsFiniteMeasure mu]
    (A : Set (Sphere E)) (N : ℝ) (H : E →L[ℝ] E) (t : ℝ) :
    deriv (deriv (Ζah mu A N H)) t = ∫ x in A, densityDD N H (x : E) t ∂mu := by
  let : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact Ζmk (mu.restrict A) _ _ _ t
    (Ζbq N H).1 (Ζbq N H).2.1
    (Ζbq N H).2.2
    (fun t x => Ζkj N H x (Ζt x) t)
    (fun t x => densityD_hasDeriv N H x (Ζt x) t)

theorem Ζmm (mu : Measure (Sphere E)) [IsFiniteMeasure mu]
    (A : Set (Sphere E)) (N : ℝ) (H : E →L[ℝ] E) :
    HasDerivAt (Ζah mu A N H)
      (∫ x in A, -N * inner ℝ (x : E) (H x) ∂mu) 0 := by
  simpa only [densityD_zero] using densityIntegral_hasDeriv mu A N H 0

theorem Ζjt (mu : Measure (Sphere E)) [IsFiniteMeasure mu]
    (A : Set (Sphere E)) (N : ℝ) (H : E →L[ℝ] E)
    (hH : ∀ u v : E, inner ℝ (H u) v = inner ℝ u (H v)) :
    deriv (deriv (Ζah mu A N H)) 0 =
      ∫ x in A, N * (N + 2) * (inner ℝ (x : E) (H x)) ^ 2 -
        2 * N * inner ℝ (x : E) (H (H x)) ∂mu := by
  rw [Ζnf]
  simp_rw [densityDD_zero N H _ hH]

end ShadowVerification.Projective

end

section

open Set MeasureTheory
namespace ShadowVerification.Projective
open Spherical


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem Ζcu (mu : Measure E) [mu.IsAddHaarMeasure] (T : E ≃L[ℝ] E) :
    Ζd mu univ T = 1 := by
  have heq : action T '' univ = univ :=
    Set.image_univ_of_surjective (Ζkg T).surjective
  simp [Ζd, heq, area]


theorem Ζmn (mu : Measure E) [mu.IsAddHaarMeasure]
    (H : E →L[ℝ] E) (t : ℝ) :
    Ζah (probability mu) univ (Module.finrank ℝ E : ℝ) H t ≠ 0 := by
  have h := Ζco mu H univ MeasurableSet.univ t
  rw [Ζcu] at h
  intro hz
  change (∫ x in univ, Ζcs (Module.finrank ℝ E : ℝ) H (x : E) t ∂probability mu) = 0 at hz
  rw [hz, mul_zero] at h
  exact one_ne_zero h

theorem exponential_area_ratio (mu : Measure E) [mu.IsAddHaarMeasure]
    (H : E →L[ℝ] E) (A : Set (Sphere E)) (hA : MeasurableSet A) (t : ℝ) :
    Ζd mu A (Ζj H t) =
      Ζah (probability mu) A (Module.finrank ℝ E : ℝ) H t /
        Ζah (probability mu) univ (Module.finrank ℝ E : ℝ) H t := by
  have h := Ζco mu H univ MeasurableSet.univ t
  rw [Ζcu] at h
  rw [Ζco mu H A hA t]
  apply (eq_div_iff (Ζmn mu H t)).mpr
  unfold Ζah
  rw [mul_right_comm, ← h, one_mul]





end ShadowVerification.Projective

end

section

open Set MeasureTheory
open scoped Topology

namespace ShadowVerification.Regularity
open Spherical Projective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Ζep : Set (E →L[ℝ] E) := {L | IsUnit L}

theorem unit_operator_injective (L : E →L[ℝ] E) (hL : IsUnit L) :
    Function.Injective L := by
  rcases hL with ⟨u, rfl⟩
  exact (ContinuousLinearEquiv.ofUnit u).injective

theorem Ζhh (T : E ≃L[ℝ] E) :
    (T : E →L[ℝ] E) ∈ Ζep :=
  ⟨T.toUnit, rfl⟩

noncomputable def Ζfo (N : ℕ) (L : E →L[ℝ] E) (x : E) : ℝ :=
  ‖L x‖⁻¹ ^ N

theorem Ζpg (N k : ℕ) (L : E →L[ℝ] E) (x : E) (hx : L x ≠ 0) :
    ContDiffAt ℝ k (Function.uncurry (Ζfo N)) (L, x) := by
  exact (((contDiffAt_fst.clm_apply contDiffAt_snd).norm ℝ hx).inv
    (norm_ne_zero_iff.mpr hx)).pow N

variable [FiniteDimensional ℝ E]

theorem Ζfh : IsOpen (Ζep (E := E)) := Units.isOpen

variable [MeasurableSpace E] [BorelSpace E]

noncomputable def Ζr (nu : Measure (Sphere E)) (N : ℕ)
    (L : E →L[ℝ] E) : ℝ :=
  ∫ x : Sphere E, Ζfo N L (x : E) ∂nu

theorem Ζjj (nu : Measure (Sphere E)) [IsFiniteMeasure nu]
    (N : ℕ) : ContDiffOn ℝ 2 (Ζr nu N) Ζep := by
  let : CompactSpace (Sphere E) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  apply Joint.contDiffOn_integral_joint nu Ζep Ζfh
    (Ζfo N) (fun x : Sphere E => (x : E)) continuous_subtype_val
  intro L hL x
  apply Ζpg
  simpa only [map_zero] using (unit_operator_injective L hL).ne (Ζt x)

theorem Ζed (nu : Measure (Sphere E)) [IsFiniteMeasure nu]
    (N : ℕ) (T : E ≃L[ℝ] E) :
    ContDiffAt ℝ 2 (Ζr nu N) (T : E →L[ℝ] E) :=
  (Ζjj nu N).contDiffAt
    (Ζfh.mem_nhds (Ζhh T))

variable [Nontrivial E] (mu : Measure E) [mu.IsAddHaarMeasure]

theorem Ζeq (T : E ≃L[ℝ] E) :
    |LinearMap.det (T : E →ₗ[ℝ] E)| *
      Ζr (probability mu) (Module.finrank ℝ E) (T : E →L[ℝ] E) = 1 := by
  have h := Radial.Ζct mu T univ MeasurableSet.univ
  simpa only [Ζcu, setIntegral_univ, Ζr,
    Ζfo] using! h.symm

theorem Ζcp (T : E ≃L[ℝ] E) :
    Ζr (probability mu) (Module.finrank ℝ E) (T : E →L[ℝ] E) ≠ 0 := by
  intro hz
  have h := Ζeq mu T
  rw [hz, mul_zero] at h
  exact zero_ne_one h

noncomputable def Ζcg (A : Set (Sphere E)) (L : E →L[ℝ] E) : ℝ :=
  Ζr ((probability mu).restrict A) (Module.finrank ℝ E) L /
    Ζr (probability mu) (Module.finrank ℝ E) L

theorem Ζbu (A : Set (Sphere E)) (hA : MeasurableSet A)
    (T : E ≃L[ℝ] E) :
    Ζd mu A T = Ζcg mu A (T : E →L[ℝ] E) := by
  unfold Ζcg
  apply (eq_div_iff (Ζcp mu T)).mpr
  rw [Radial.Ζct mu T A hA]
  change (_ * Ζr ((probability mu).restrict A)
    (Module.finrank ℝ E) (T : E →L[ℝ] E)) * _ = _
  rw [mul_right_comm, Ζeq, one_mul]

theorem Ζij (A : Set (Sphere E)) (T : E ≃L[ℝ] E) :
    ContDiffAt ℝ 2 (Ζcg mu A) (T : E →L[ℝ] E) := by
  exact (Ζed ((probability mu).restrict A)
    (Module.finrank ℝ E) T).div
      (Ζed (probability mu) (Module.finrank ℝ E) T)
      (Ζcp mu T)

end ShadowVerification.Regularity

end

section

open Set MeasureTheory
open scoped Topology

namespace ShadowVerification.Dual
open Spherical Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def dualEquiv (T : E ≃L[ℝ] E) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofUnit (star T.symm.toUnit)

noncomputable def dualMap (L : E →L[ℝ] E) : E →L[ℝ] E :=
  star (ContinuousLinearMap.inverse L)

theorem dualEquiv_to_operator (T : E ≃L[ℝ] E) :
    (dualEquiv T : E →L[ℝ] E) = ContinuousLinearMap.adjoint (T.symm : E →L[ℝ] E) := rfl

theorem dualMap_equiv (T : E ≃L[ℝ] E) :
    dualMap (T : E →L[ℝ] E) = (dualEquiv T : E →L[ℝ] E) := by
  unfold dualMap
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

theorem Ζll (T : E ≃L[ℝ] E) (x y : E) :
    inner ℝ (T x) (dualEquiv T y) = inner ℝ x y := by
  change inner ℝ (T x) ((dualEquiv T : E →L[ℝ] E) y) = _
  rw [dualEquiv_to_operator, ContinuousLinearMap.adjoint_inner_right]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

theorem contDiffAt_dualMap (k : ℕ) (T : E ≃L[ℝ] E) :
    ContDiffAt ℝ k (dualMap (E := E)) (T : E →L[ℝ] E) := by
  exact (starL' ℝ : (E →L[ℝ] E) ≃L[ℝ] (E →L[ℝ] E)).contDiff.contDiffAt.comp
    (T : E →L[ℝ] E) (contDiffAt_map_inverse T)

theorem Ζod (T : E ≃L[ℝ] E) (A B : Set (Sphere E)) (hAB : Avoids A B) :
    Avoids (action T '' A) (action (dualEquiv T) '' B) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  intro hzero
  exact hAB x hx y hy ((action_orthogonal_iff T (dualEquiv T) (Ζll T) x y).mp hzero)


variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

noncomputable def Ζee (B : Set (Sphere E)) (L : E →L[ℝ] E) : ℝ :=
  Ζcg mu B (dualMap L)

theorem Ζkk (B : Set (Sphere E)) (hB : MeasurableSet B)
    (T : E ≃L[ℝ] E) :
    Ζd mu B (dualEquiv T) = Ζee mu B (T : E →L[ℝ] E) := by
  rw [Ζbu mu B hB]
  unfold Ζee
  rw [dualMap_equiv]

theorem Ζng (B : Set (Sphere E)) (T : E ≃L[ℝ] E) :
    ContDiffAt ℝ 2 (Ζee mu B) (T : E →L[ℝ] E) := by
  have hu : ContDiffAt ℝ 2 (Ζcg mu B) (dualMap (T : E →L[ℝ] E)) := by
    rw [dualMap_equiv]
    exact Ζij mu B (dualEquiv T)
  exact hu.comp (T : E →L[ℝ] E) (contDiffAt_dualMap 2 T)

end ShadowVerification.Dual

end

section

open scoped BigOperators
namespace ShadowVerification.Projective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem power_apply_eigenvector (H : E →L[ℝ] E) (x : E) (lam : ℝ)
    (hx : H x = lam • x) (k : ℕ) : (H ^ k) x = lam ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul]
    rw [pow_succ]

variable [CompleteSpace E]

theorem Ζmo (H : E →L[ℝ] E) (x : E) (lam : ℝ)
    (hx : H x = lam • x) : (NormedSpace.exp H) x = Real.exp lam • x := by
  have h1 := (ContinuousLinearMap.apply ℝ E x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) H)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) lam).smul_const x
  simp only [ContinuousLinearMap.apply_apply, smul_apply,
    power_apply_eigenvector H x lam hx, smul_smul] at h1
  simp only [smul_eq_mul] at h2
  simpa only [← Real.exp_eq_exp_ℝ] using h1.unique h2

theorem Ζdj (H : E →L[ℝ] E) (x : E) (lam t : ℝ)
    (hx : H x = lam • x) : flow H x t = Real.exp (t * lam) • x := by
  apply Ζmo (t • H) x (t * lam)
  simp only [smul_apply, hx, smul_smul]

variable [FiniteDimensional ℝ E]

theorem flow_matrix_in_eigenbasis (H : E →L[ℝ] E)
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (t : ℝ) :
    let b := (hH.eigenvectorBasis rfl).toBasis
    LinearMap.toMatrix b b (Ζj H t : E →ₗ[ℝ] E) =
      Matrix.diagonal (fun i => Real.exp (t * hH.eigenvalues rfl i)) := by
  classical
  dsimp only
  ext i j
  rw [LinearMap.toMatrix_apply]
  change ((hH.eigenvectorBasis rfl).toBasis.repr (Ζj H t (hH.eigenvectorBasis rfl j))) i = _
  rw [Ζbx,
    Ζdj H _ _ t (hH.apply_eigenvectorBasis rfl j)]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

omit [CompleteSpace E] in
theorem trace_eq_sum_eigenvalues (H : E →L[ℝ] E)
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    LinearMap.trace ℝ E (H : E →ₗ[ℝ] E) = ∑ i, hH.eigenvalues rfl i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (hH.eigenvectorBasis rfl).toBasis,
    hH.toMatrix_eigenvectorBasis rfl]
  simp

theorem flow_determinant (H : E →L[ℝ] E)
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (t : ℝ) :
    LinearMap.det (Ζj H t : E →ₗ[ℝ] E) =
      Real.exp (t * LinearMap.trace ℝ E (H : E →ₗ[ℝ] E)) := by
  rw [← LinearMap.det_toMatrix (hH.eigenvectorBasis rfl).toBasis,
    flow_matrix_in_eigenbasis H hH t, Matrix.det_diagonal,
    ← Real.exp_sum, ← Finset.mul_sum, ← trace_eq_sum_eigenvalues H hH]


end ShadowVerification.Projective

end

section

open Set MeasureTheory
namespace ShadowVerification.Projective
open Spherical



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem whole_densityIntegral (mu : Measure E) [mu.IsAddHaarMeasure]
    (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (t : ℝ) :
    Ζah (probability mu) univ (Module.finrank ℝ E : ℝ) H t =
      Real.exp (t * (-LinearMap.trace ℝ E (H : E →ₗ[ℝ] E))) := by
  have h := Ζco mu H univ MeasurableSet.univ t
  rw [Ζcu, flow_determinant H hH t,
    abs_of_pos (Real.exp_pos _)] at h
  change 1 = Real.exp (t * LinearMap.trace ℝ E (H : E →ₗ[ℝ] E)) *
    Ζah (probability mu) univ (Module.finrank ℝ E : ℝ) H t at h
  have hi : Ζah (probability mu) univ (Module.finrank ℝ E : ℝ) H t =
      1 / Real.exp (t * LinearMap.trace ℝ E (H : E →ₗ[ℝ] E)) := by
    apply (eq_div_iff (Real.exp_ne_zero _)).mpr
    simpa only [mul_comm] using h.symm
  rw [hi, one_div, ← Real.exp_neg]
  congr 1
  ring

theorem Ζkl (mu : Measure E) [mu.IsAddHaarMeasure]
    (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (htr : LinearMap.trace ℝ E (H : E →ₗ[ℝ] E) = 0) (t : ℝ) :
    Ζah (probability mu) univ (Module.finrank ℝ E : ℝ) H t = 1 := by
  rw [whole_densityIntegral mu H hH t, htr, neg_zero, mul_zero, Real.exp_zero]



theorem Ζdp (mu : Measure E) [mu.IsAddHaarMeasure]
    (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (htr : LinearMap.trace ℝ E (H : E →ₗ[ℝ] E) = 0)
    (A : Set (Sphere E)) (hA : MeasurableSet A) (t : ℝ) :
    Ζd mu A (Ζj H t) =
      Ζah (probability mu) A (Module.finrank ℝ E : ℝ) H t := by
  rw [exponential_area_ratio mu H A hA t, Ζkl mu H hH htr t,
    div_one]

theorem area_hasDeriv_trace_free (mu : Measure E) [mu.IsAddHaarMeasure]
    (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (htr : LinearMap.trace ℝ E (H : E →ₗ[ℝ] E) = 0)
    (A : Set (Sphere E)) (hA : MeasurableSet A) :
    HasDerivAt (fun t => Ζd mu A (Ζj H t))
      (∫ x in A, -(Module.finrank ℝ E : ℝ) * inner ℝ (x : E) (H x) ∂probability mu) 0 := by
  simp_rw [Ζdp mu H hH htr A hA]
  exact Ζmm (probability mu) A (Module.finrank ℝ E : ℝ) H

theorem Ζnh (mu : Measure E) [mu.IsAddHaarMeasure]
    (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (htr : LinearMap.trace ℝ E (H : E →ₗ[ℝ] E) = 0)
    (A : Set (Sphere E)) (hA : MeasurableSet A) :
    deriv (deriv (fun t => Ζd mu A (Ζj H t))) 0 =
      ∫ x in A, (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2) *
        (inner ℝ (x : E) (H x)) ^ 2 -
        2 * (Module.finrank ℝ E : ℝ) * inner ℝ (x : E) (H (H x)) ∂probability mu := by
  simp_rw [Ζdp mu H hH htr A hA]
  exact Ζjt (probability mu) A (Module.finrank ℝ E : ℝ) H hH

end ShadowVerification.Projective

end

section

open scoped BigOperators Matrix

namespace ShadowVerification

section Scalar



theorem weighted_coercivity (r c Λ s t : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hc : 2 * r ≤ c) (ht : |Λ * t| ≤ s / 2) :
    r / 2 * s ≤ (c - r) * s + r * Λ * t := by
  have ht' : -(s / 2) ≤ Λ * t := (abs_le.mp ht).1
  have hcs : 0 ≤ (c - 2 * r) * s := mul_nonneg (sub_nonneg.mpr hc) hs
  have hts : 0 ≤ r * (Λ * t + s / 2) :=
    mul_nonneg hr (by linarith)
  nlinarith

theorem negative_eigenvalue_bound (ρ C d : ℝ)
    (hd : 0 < d) (h : 0 ≤ ρ * d ^ 2 - C * d) :
    C / d ≤ ρ := by
  apply (div_le_iff₀ hd).2
  nlinarith

theorem moment_bound_transfer (ρ C d D : ℝ)
    (hC : 0 ≤ C) (hd : 0 < d) (hdD : d ≤ D)
    (hρ : C / d ≤ ρ) :
    C / D ≤ ρ := by
  exact (div_le_div_of_nonneg_left hC hd hdD).trans hρ



end Scalar

section Matrices

variable {ι n : Type*} [Fintype ι] [Fintype n]

noncomputable def Ζia
    (H : ι → Matrix n n ℝ) (Q : Matrix ι ι ℝ) : Matrix n n ℝ :=
  ∑ k : n, (Matrix.of (fun i a => H i k a))ᴴ * Q *
    Matrix.of (fun i a => H i k a)

theorem Ζph
    (H : ι → Matrix n n ℝ) (Q : Matrix ι ι ℝ)
    (hQ : Q.PosSemidef) :
    (Ζia H Q).PosSemidef := by
  classical
  unfold Ζia
  exact Matrix.posSemidef_sum Finset.univ
    (fun k _ => hQ.conjTranspose_mul_mul_same (fun i a => H i k a))

noncomputable def Ζdq
    (H : ι → Matrix n n ℝ) (Q : Matrix ι ι ℝ) : Matrix n n ℝ :=
  ∑ i : ι, ∑ j : ι, Q i j • (H i * H j)

theorem Ζpi
    (H : ι → Matrix n n ℝ) (Q : Matrix ι ι ℝ)
    (hH : ∀ i, (H i).IsSymm) :
    Ζia H Q = Ζdq H Q := by
  classical
  ext a b
  simp only [Ζia, Ζdq, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ k : n, ∑ j : ι, ∑ i : ι, H i k a * Q i j * H j k b) =
        ∑ j : ι, ∑ k : n, ∑ i : ι, H i k a * Q i j * H j k b := by
      exact Finset.sum_comm
    _ = ∑ j : ι, ∑ i : ι, ∑ k : n, H i k a * Q i j * H j k b := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι, ∑ k : n, H i k a * Q i j * H j k b := by
      exact Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι, ∑ k : n, Q i j * (H i a k * H j k b) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [(hH i).apply a k]
      ring

noncomputable def Ζb
    (H : ι → Matrix n n ℝ) (Q : Matrix ι ι ℝ) : Matrix n n ℝ :=
  ∑ i : ι, ∑ j : ι, (Q i j / 2) • (H i * H j + H j * H i)

theorem Ζer
    (H : ι → Matrix n n ℝ) (Q : Matrix ι ι ℝ)
    (hQ : Q.IsSymm) :
    Ζb H Q = Ζdq H Q := by
  classical
  have hswap :
      (∑ i : ι, ∑ j : ι, Q i j • (H j * H i)) =
        ∑ i : ι, ∑ j : ι, Q i j • (H i * H j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hQ.apply i j]
  have hsplit :
      Ζb H Q =
        (1 / 2 : ℝ) •
          ((∑ i : ι, ∑ j : ι, Q i j • (H i * H j)) +
           (∑ i : ι, ∑ j : ι, Q i j • (H j * H i))) := by
    simp only [Ζb, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum, smul_smul]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
      apply Finset.sum_congr rfl <;> intro j _ <;> congr 1 <;> ring
  rw [hsplit, hswap]
  ext a b
  simp only [Ζdq, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem Ζkm
    (H : ι → Matrix n n ℝ) (Q : Matrix ι ι ℝ)
    (hH : ∀ i, (H i).IsSymm) (hQ : Q.PosSemidef) :
    (Ζb H Q).PosSemidef := by
  have hQs : Q.IsSymm := by
    ext i j
    simpa using hQ.isHermitian.apply i j
  rw [Ζer H Q hQs,
    ← Ζpi H Q hH]
  exact Ζph H Q hQ

theorem Ζeg
    (H : ι → Matrix n n ℝ) (Q R : Matrix ι ι ℝ) :
    Ζb H (Q - R) =
      Ζb H Q - Ζb H R := by
  classical
  simp only [Ζb, Matrix.sub_apply, sub_div, sub_smul,
    Finset.sum_sub_distrib]

theorem Ζau
    (H : ι → Matrix n n ℝ) (Q : Matrix ι ι ℝ) (r : ℝ) :
    Ζb H (r • Q) = r • Ζb H Q := by
  classical
  simp only [Ζb, Matrix.smul_apply, smul_eq_mul,
    Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring


def rankOne (v : ι → ℝ) : Matrix ι ι ℝ := fun i j => v i * v j

omit [Fintype ι] in
theorem rankOne_isSymm (v : ι → ℝ) : (rankOne v).IsSymm := by
  ext i j
  exact mul_comm _ _

theorem Ζaz
    (H : ι → Matrix n n ℝ) (v : ι → ℝ) :
    Ζb H (rankOne v) =
      (∑ i : ι, v i • H i) * (∑ i : ι, v i • H i) := by
  classical
  rw [Ζer H (rankOne v) (rankOne_isSymm v)]
  simp only [Ζdq, rankOne, Finset.sum_mul, Finset.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem Ζpj
    (H : ι → Matrix n n ℝ) (Q : Matrix ι ι ℝ)
    (v : ι → ℝ) (G : Matrix n n ℝ) (ρ C : ℝ)
    (hH : ∀ i, (H i).IsSymm)
    (hG : (∑ i : ι, v i • H i) = G)
    (hvariation : (ρ • rankOne v - Q).PosSemidef)
    (hidentity : Ζb H Q = (-C) • G) :
    (ρ • (G * G) + C • G).PosSemidef := by
  have h := Ζkm H (ρ • rankOne v - Q) hH hvariation
  rw [Ζeg, Ζau,
    Ζaz, hG, hidentity] at h
  simpa only [neg_smul, sub_neg_eq_add] using h

theorem Ζkn
    (G : Matrix n n ℝ) (z : n → ℝ) (ρ C d : ℝ)
    (hd : 0 < d) (hz : z ⬝ᵥ z = 1)
    (heigen : G *ᵥ z = (-d) • z)
    (hM : (ρ • (G * G) + C • G).PosSemidef) :
    C / d ≤ ρ := by
  have hmul : (ρ • (G * G) + C • G) *ᵥ z = (ρ * d ^ 2 - C * d) • z := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, heigen, Matrix.mulVec_smul, heigen]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := hM.dotProduct_mulVec_nonneg z
  rw [hmul] at h
  have hscalar : 0 ≤ ρ * d ^ 2 - C * d := by
    simpa [star_trivial, dotProduct_smul, hz, smul_eq_mul] using h
  exact negative_eigenvalue_bound ρ C d hd hscalar


end Matrices
end ShadowVerification

end

section

open scoped BigOperators Matrix
open Module
namespace ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n]

def Ζbm : Submodule ℝ (Matrix n n ℝ) where
  carrier := {A | A.IsSymm ∧ A.trace = 0}
  zero_mem' := ⟨Matrix.isSymm_zero, by simp⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, by simp [Matrix.trace_add, ha.2, hb.2]⟩
  smul_mem' c A hA := ⟨hA.1.smul c, by simp [Matrix.trace_smul, hA.2]⟩

noncomputable def pairing (A B : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

omit [DecidableEq n] in
theorem pairing_comm (A B : Matrix n n ℝ) : pairing A B = pairing B A := by
  simp only [pairing, mul_comm]

omit [DecidableEq n] in
theorem pairing_add_right (A B C : Matrix n n ℝ) :
    pairing A (B + C) = pairing A B + pairing A C := by
  simp only [pairing, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

omit [DecidableEq n] in
theorem pairing_sub_right (A B C : Matrix n n ℝ) :
    pairing A (B - C) = pairing A B - pairing A C := by
  simp only [pairing, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq n] in
theorem Ζck (A B : Matrix n n ℝ) (c : ℝ) :
    pairing A (c • B) = c * pairing A B := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq n] in
theorem Ζgd {ι : Type*} [Fintype ι] (A : Matrix n n ℝ)
    (B : ι → Matrix n n ℝ) : pairing A (∑ i, B i) = ∑ i, pairing A (B i) := by
  simp only [pairing, Matrix.sum_apply, Finset.mul_sum]
  calc
    (∑ r, ∑ s, ∑ i, A r s * B i r s) = ∑ r, ∑ i, ∑ s, A r s * B i r s := by
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_comm
    _ = ∑ i, ∑ r, ∑ s, A r s * B i r s := Finset.sum_comm

theorem pairing_one (A : Matrix n n ℝ) : pairing A 1 = A.trace := by
  simp [pairing, Matrix.one_apply, Matrix.trace, Matrix.diag]

omit [DecidableEq n] in
theorem pairing_transpose_right (A B : Matrix n n ℝ) (hA : A.IsSymm) :
    pairing A Bᵀ = pairing A B := by
  unfold pairing
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hA.apply j i]

noncomputable def projection (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ) - (A.trace / (Fintype.card n : ℝ)) • 1

theorem projection_symm (A : Matrix n n ℝ) : (projection A).IsSymm := by
  change (projection A)ᵀ = projection A
  simp only [projection, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.transpose_transpose, Matrix.transpose_one]
  rw [add_comm Aᵀ A]

theorem projection_trace [Nonempty n] (A : Matrix n n ℝ) : (projection A).trace = 0 := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [projection, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_transpose, Matrix.trace_one, smul_eq_mul]
  field_simp
  ring

theorem pairing_projection (A B : Matrix n n ℝ) (hA : A.IsSymm) (ht : A.trace = 0) :
    pairing A (projection B) = pairing A B := by
  rw [projection, pairing_sub_right, Ζck, Ζck,
    pairing_add_right, pairing_transpose_right A B hA, pairing_one, ht]
  ring

variable {ι : Type*} [Fintype ι]

noncomputable def frame (b : Basis ι ℝ (Ζbm (n := n))) (i : ι) : Matrix n n ℝ := (b i).val

def Ζaj (b : Basis ι ℝ (Ζbm (n := n))) : Prop := by
  classical
  exact ∀ i j, pairing (frame b i) (frame b j) = if i = j then 1 else 0

omit [DecidableEq n] in

theorem basis_coefficient (b : Basis ι ℝ (Ζbm (n := n))) (hb : Ζaj b)
    (A : Ζbm (n := n)) (i : ι) : b.repr A i = pairing (frame b i) A.val := by
  classical
  unfold Ζaj at hb
  have h := congrArg (fun X : Ζbm (n := n) => pairing (frame b i) X.val) (b.sum_repr A)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Ζgd,
    Ζck] at h
  change (∑ j, b.repr A j * pairing (frame b i) (frame b j)) = pairing (frame b i) A.val at h
  simpa [hb] using h

theorem Ζgx [Nonempty n]
    (b : Basis ι ℝ (Ζbm (n := n))) (hb : Ζaj b) (A : Matrix n n ℝ) :
    (∑ i, pairing (frame b i) A • frame b i) = projection A := by
  let P : Ζbm (n := n) := ⟨projection A, projection_symm A, projection_trace A⟩
  have h := congrArg (fun X : Ζbm (n := n) => X.val) (b.sum_repr P)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  change (∑ i, b.repr P i • frame b i) = projection A at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [basis_coefficient b hb]
  exact (pairing_projection (frame b i) A (b i).property.1 (b i).property.2).symm

end ShadowVerification.Frame

end

section

open scoped BigOperators Matrix
open Matrix
namespace ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem projection_row (x : n → ℝ) (k : n) :
    projection (vecMulVec (Pi.single k 1) x) =
      (1 / 2 : ℝ) • (vecMulVec (Pi.single k 1) x + vecMulVec x (Pi.single k 1)) -
        (x k / (Fintype.card n : ℝ)) • 1 := by
  simp [projection, transpose_vecMulVec, trace_vecMulVec]

theorem projection_row_square (x : n → ℝ) (hx : x ⬝ᵥ x = 1) (k : n) :
    projection (vecMulVec (Pi.single k 1) x) ^ 2 =
      (1 / 4 : ℝ) • vecMulVec (Pi.single k 1) (Pi.single k 1) +
      (1 / 4 : ℝ) • vecMulVec x x +
      (((1 / 4 : ℝ) - 1 / (Fintype.card n : ℝ)) * x k) •
        (vecMulVec (Pi.single k 1) x + vecMulVec x (Pi.single k 1)) +
      (x k ^ 2 / (Fintype.card n : ℝ) ^ 2) • (1 : Matrix n n ℝ) := by
  have hee : (Pi.single k (1 : ℝ)) ⬝ᵥ Pi.single k 1 = 1 := by simp
  have hxe : x ⬝ᵥ Pi.single k 1 = x k := by simp
  have hex : (Pi.single k (1 : ℝ)) ⬝ᵥ x = x k := by simp
  rw [projection_row, pow_two]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
    vecMulVec_mul_vecMulVec, vecMulVec_smul, hx, hee, hxe, hex, one_smul]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem coordinate_outer_sum :
    (∑ k : n, vecMulVec (Pi.single k (1 : ℝ)) (Pi.single k 1)) = 1 := by
  ext a b
  simp [Matrix.sum_apply, vecMulVec_apply, Matrix.one_apply, Pi.single_apply]

theorem weighted_row_sum (x : n → ℝ) :
    (∑ k, x k • (vecMulVec (Pi.single k 1) x + vecMulVec x (Pi.single k 1))) =
      (2 : ℝ) • vecMulVec x x := by
  ext a b
  simp [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.single_apply,
    Finset.sum_add_distrib, mul_comm]
  ring

theorem projection_row_square_sum (x : n → ℝ) (hx : x ⬝ᵥ x = 1) :
    (∑ k, projection (vecMulVec (Pi.single k 1) x) ^ 2) =
      ((1 / 4 : ℝ) + 1 / (Fintype.card n : ℝ) ^ 2) • (1 : Matrix n n ℝ) +
      ((Fintype.card n : ℝ) / 4 + 1 / 2 - 2 / (Fintype.card n : ℝ)) • vecMulVec x x := by
  have hsq : (∑ k, x k ^ 2) = 1 := by simpa only [dotProduct, pow_two] using hx
  have hcross : (∑ k, (((1 / 4 : ℝ) - 1 / (Fintype.card n : ℝ)) * x k) •
      (vecMulVec (Pi.single k 1) x + vecMulVec x (Pi.single k 1))) =
      ((1 / 4 : ℝ) - 1 / (Fintype.card n : ℝ)) • ((2 : ℝ) • vecMulVec x x) := by
    rw [← weighted_row_sum x, Finset.smul_sum]
    simp only [smul_smul]
  have hlast : (∑ k, (x k ^ 2 / (Fintype.card n : ℝ) ^ 2) • (1 : Matrix n n ℝ)) =
      (1 / (Fintype.card n : ℝ) ^ 2) • (1 : Matrix n n ℝ) := by
    rw [← Finset.sum_smul, ← Finset.sum_div, hsq]
  have hconst : (∑ _k : n, (1 / 4 : ℝ) • vecMulVec x x) =
      ((Fintype.card n : ℝ) / 4) • vecMulVec x x := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    ring
  simp_rw [projection_row_square x hx]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, coordinate_outer_sum, hcross, hlast, hconst]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem Ζkx (x : n → ℝ) (hx : x ⬝ᵥ x = 1) :
    projection (vecMulVec x x) = vecMulVec x x - (1 / (Fintype.card n : ℝ)) • 1 := by
  rw [projection, transpose_vecMulVec, trace_vecMulVec, hx]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem Ζni (x : n → ℝ) (hx : x ⬝ᵥ x = 1) :
    projection (vecMulVec x x) ^ 2 =
      (1 - 2 / (Fintype.card n : ℝ)) • vecMulVec x x +
      (1 / (Fintype.card n : ℝ) ^ 2) • (1 : Matrix n n ℝ) := by
  rw [Ζkx x hx, pow_two]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, vecMulVec_mul_vecMulVec, hx, one_smul]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem Ζnj [Nonempty n] (x : n → ℝ) (hx : x ⬝ᵥ x = 1) :
    ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) + 2)) • projection (vecMulVec x x) ^ 2 -
      (2 * (Fintype.card n : ℝ)) • (∑ k, projection (vecMulVec (Pi.single k 1) x) ^ 2) =
      (((Fintype.card n : ℝ) - 2) / 2) •
        ((Fintype.card n : ℝ) • vecMulVec x x - 1) := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Ζni x hx, projection_row_square_sum x hx]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

end ShadowVerification.Frame

end

section

open scoped BigOperators Matrix
open Matrix Module
namespace ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem pairing_outer (H : Matrix n n ℝ) (u v : n → ℝ) :
    pairing H (vecMulVec u v) = u ⬝ᵥ (H *ᵥ v) := by
  simp only [pairing, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {ι : Type*} [Fintype ι]

theorem Ζik [Nonempty n]
    (b : Basis ι ℝ (Ζbm (n := n))) (hb : Ζaj b) (x : n → ℝ) :
    (∑ i, (x ⬝ᵥ (frame b i *ᵥ x)) • frame b i) = projection (vecMulVec x x) := by
  simpa only [pairing_outer] using Ζgx b hb (vecMulVec x x)

theorem row_reconstruction [Nonempty n]
    (b : Basis ι ℝ (Ζbm (n := n))) (hb : Ζaj b) (x : n → ℝ) (k : n) :
    (∑ i, (frame b i *ᵥ x) k • frame b i) =
      projection (vecMulVec (Pi.single k 1) x) := by
  simpa [pairing_outer] using Ζgx b hb (vecMulVec (Pi.single k 1) x)

theorem Ζlm [Nonempty n]
    (b : Basis ι ℝ (Ζbm (n := n))) (hb : Ζaj b)
    (x : n → ℝ) (hx : x ⬝ᵥ x = 1) :
    (∑ i, (-(Fintype.card n : ℝ) * (x ⬝ᵥ (frame b i *ᵥ x))) • frame b i) =
      1 - (Fintype.card n : ℝ) • vecMulVec x x := by
  have hn : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [mul_smul]
  rw [← Finset.smul_sum, Ζik b hb, Ζkx x hx]
  ext a c
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  field_simp
  ring

omit [DecidableEq n] in
theorem contraction_sum {κ : Type*} [Fintype κ]
    (H : ι → Matrix n n ℝ) (Q : κ → Matrix ι ι ℝ) :
    Ζb H (∑ k, Q k) = ∑ k, Ζb H (Q k) := by
  classical
  simp only [Ζb, Matrix.sum_apply, Finset.sum_div, Finset.sum_smul]
  calc
    (∑ i, ∑ j, ∑ k, (Q k i j / 2) • (H i * H j + H j * H i)) =
        ∑ i, ∑ k, ∑ j, (Q k i j / 2) • (H i * H j + H j * H i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, (Q k i j / 2) • (H i * H j + H j * H i) := Finset.sum_comm

noncomputable def Ζby (H : ι → Matrix n n ℝ) (x : n → ℝ) : Matrix ι ι ℝ :=
  ((Fintype.card n : ℝ) * ((Fintype.card n : ℝ) + 2)) •
      rankOne (fun i => x ⬝ᵥ (H i *ᵥ x)) -
    (2 * (Fintype.card n : ℝ)) • ∑ k, rankOne (fun i => (H i *ᵥ x) k)

omit [DecidableEq n] [Fintype ι] in
theorem Ζky (H : ι → Matrix n n ℝ) (x : n → ℝ) (i j : ι) :
    Ζby H x i j =
      (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) + 2) *
        (x ⬝ᵥ (H i *ᵥ x)) * (x ⬝ᵥ (H j *ᵥ x)) -
      2 * (Fintype.card n : ℝ) * ((H i *ᵥ x) ⬝ᵥ (H j *ᵥ x)) := by
  simp only [Ζby, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, rankOne, dotProduct]
  ring



theorem pointwise_contraction [Nonempty n]
    (b : Basis ι ℝ (Ζbm (n := n))) (hb : Ζaj b)
    (x : n → ℝ) (hx : x ⬝ᵥ x = 1) :
    Ζb (frame b) (Ζby (frame b) x) =
      (((Fintype.card n : ℝ) - 2) / 2) •
        ((Fintype.card n : ℝ) • vecMulVec x x - 1) := by
  rw [Ζby, Ζeg, Ζau,
    Ζau, contraction_sum, Ζaz,
    Ζik b hb]
  simp_rw [Ζaz, row_reconstruction b hb, ← pow_two]
  exact Ζnj x hx





end ShadowVerification.Frame

end

section

open scoped BigOperators Matrix
open Matrix MeasureTheory Set
namespace ShadowVerification.Coordinates
open Spherical Projective

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def operator (H : Matrix n n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := H.toEuclideanLin.toContinuousLinearMap

theorem operator_apply (H : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ⇑(operator H x) = H *ᵥ ⇑x := rfl

theorem Ζil (H : Matrix n n ℝ) (hH : H.IsSymm) :
    (operator H : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n).IsSymmetric := by
  change H.toEuclideanLin.IsSymmetric
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  simpa using hH

theorem operator_trace (H : Matrix n n ℝ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ n) (operator H : _ →ₗ[ℝ] _) = H.trace := by
  change LinearMap.trace ℝ (EuclideanSpace ℝ n) H.toEuclideanLin = H.trace
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

theorem inner_operator (H : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    inner ℝ x (operator H y) = ⇑x ⬝ᵥ (H *ᵥ ⇑y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, operator_apply]
  exact dotProduct_comm _ _


omit [DecidableEq n] in
theorem Ζib (x : Sphere (EuclideanSpace ℝ n)) :
    ⇑(x : EuclideanSpace ℝ n) ⬝ᵥ ⇑(x : EuclideanSpace ℝ n) = 1 := by
  have hx : ‖(x : EuclideanSpace ℝ n)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have h : inner ℝ (x : EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n) = 1 := by
    simp [inner_self_eq_norm_sq_to_K, hx]
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using h

variable [Nonempty n] [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]

theorem Ζjk (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]
    (H : Matrix n n ℝ) (hH : H.IsSymm) (ht : H.trace = 0)
    (A : Set (Sphere (EuclideanSpace ℝ n))) (hA : MeasurableSet A) :
    HasDerivAt (fun t => Ζd mu A (Ζj (operator H) t))
      (∫ x in A, -(Fintype.card n : ℝ) *
        (⇑(x : EuclideanSpace ℝ n) ⬝ᵥ (H *ᵥ ⇑(x : EuclideanSpace ℝ n))) ∂probability mu) 0 := by
  have h := area_hasDeriv_trace_free mu (operator H) (Ζil H hH)
    (by rw [operator_trace, ht]) A hA
  simpa only [finrank_euclideanSpace, inner_operator] using h

theorem area_second_matrix (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]
    (H : Matrix n n ℝ) (hH : H.IsSymm) (ht : H.trace = 0)
    (A : Set (Sphere (EuclideanSpace ℝ n))) (hA : MeasurableSet A) :
    deriv (deriv (fun t => Ζd mu A (Ζj (operator H) t))) 0 =
      ∫ x in A, (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) + 2) *
        (⇑(x : EuclideanSpace ℝ n) ⬝ᵥ (H *ᵥ ⇑(x : EuclideanSpace ℝ n))) ^ 2 -
        2 * (Fintype.card n : ℝ) *
          (⇑(x : EuclideanSpace ℝ n) ⬝ᵥ (H *ᵥ (H *ᵥ ⇑(x : EuclideanSpace ℝ n))))
        ∂probability mu := by
  have h := Ζnh mu (operator H) (Ζil H hH)
    (by rw [operator_trace, ht]) A hA
  simpa only [finrank_euclideanSpace, inner_operator, operator_apply] using h

end ShadowVerification.Coordinates

end

section

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Matrix MeasureTheory
namespace ShadowVerification.MatrixIntegral

variable {n ι : Type*} [Fintype n] [Fintype ι]

noncomputable def contractionLinear (H : ι → Matrix n n ℝ) :
    Matrix ι ι ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun := Ζb H
  map_add' Q R := by
    classical
    simp only [Ζb, Matrix.add_apply, add_div, add_smul,
      Finset.sum_add_distrib]
  map_smul' r Q := Ζau H Q r

noncomputable def synthesis (H : ι → Matrix n n ℝ) : (ι → ℝ) →ₗ[ℝ] Matrix n n ℝ where
  toFun v := ∑ i, v i • H i
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

variable {X : Type*} [MeasurableSpace X] (mu : Measure X)

theorem contraction_integral (H : ι → Matrix n n ℝ) (Q : X → Matrix ι ι ℝ)
    (hQ : Integrable Q mu) :
    Ζb H (∫ x, Q x ∂mu) = ∫ x, Ζb H (Q x) ∂mu := by
  exact ((contractionLinear H).toContinuousLinearMap.integral_comp_comm hQ).symm

theorem synthesis_integral (H : ι → Matrix n n ℝ) (v : X → ι → ℝ)
    (hv : Integrable v mu) :
    synthesis H (∫ x, v x ∂mu) = ∫ x, synthesis H (v x) ∂mu := by
  exact ((synthesis H).toContinuousLinearMap.integral_comp_comm hv).symm

omit [Fintype ι] in
theorem Ζnk (Q : X → Matrix n n ℝ) (hQ : Integrable Q mu) (i j : n) :
    (∫ x, Q x ∂mu) i j = ∫ x, Q x i j ∂mu := by
  exact ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.integral_comp_comm hQ).symm

omit [Fintype ι] in
theorem integral_trace (Q : X → Matrix n n ℝ) (hQ : Integrable Q mu) :
    (∫ x, Q x ∂mu).trace = ∫ x, (Q x).trace ∂mu := by
  unfold Matrix.trace Matrix.diag
  simp_rw [Ζnk mu Q hQ]
  exact (integral_finsetSum Finset.univ (fun i _ => (hQ.eval i).eval i)).symm

omit [Fintype ι] in
theorem integral_isSymm (Q : X → Matrix n n ℝ) (hQ : Integrable Q mu)
    (hs : ∀ x, (Q x).IsSymm) : (∫ x, Q x ∂mu).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp_rw [Ζnk mu Q hQ]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => (hs x).apply i j)

end ShadowVerification.MatrixIntegral

end

section

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Matrix MeasureTheory Set Module
namespace ShadowVerification.Integrated
open Spherical Coordinates MatrixIntegral
open _root_.ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]

abbrev Ζa (n : Type*) [Fintype n] := Sphere (EuclideanSpace ℝ n)

noncomputable def Ζbt (x : n → ℝ) : Matrix n n ℝ :=
  1 - (Fintype.card n : ℝ) • vecMulVec x x

variable {ι : Type*} [Fintype ι]

noncomputable def Ζln (H : ι → Matrix n n ℝ) (x : n → ℝ) : ι → ℝ :=
  fun i => -(Fintype.card n : ℝ) * (x ⬝ᵥ (H i *ᵥ x))

omit [DecidableEq n] [MeasurableSpace (EuclideanSpace ℝ n)]
    [BorelSpace (EuclideanSpace ℝ n)] [Fintype ι] in
theorem Ζiz (H : ι → Matrix n n ℝ) :
    Continuous (fun x : Ζa n => Ζln H ⇑(x : EuclideanSpace ℝ n)) := by
  unfold Ζln dotProduct Matrix.mulVec
  fun_prop

omit [DecidableEq n] [MeasurableSpace (EuclideanSpace ℝ n)]
    [BorelSpace (EuclideanSpace ℝ n)] [Fintype ι] in
theorem Ζhi (H : ι → Matrix n n ℝ) :
    Continuous (fun x : Ζa n => Ζby H ⇑(x : EuclideanSpace ℝ n)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp_rw [Ζky]
  unfold dotProduct Matrix.mulVec
  fun_prop

omit [Fintype ι] [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)] in
theorem Ζes :
    Continuous (fun x : Ζa n => Ζbt ⇑(x : EuclideanSpace ℝ n)) := by
  unfold Ζbt Matrix.vecMulVec
  fun_prop

omit [DecidableEq n] [Fintype ι] in
theorem Ζp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (nu : Measure (Ζa n)) [IsFiniteMeasure nu] (f : Ζa n → F)
    (hf : Continuous f) : Integrable f nu := by
  let : CompactSpace (Ζa n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

variable (nu : Measure (Ζa n)) [IsFiniteMeasure nu]

noncomputable def Ζgy (H : ι → Matrix n n ℝ) : Matrix ι ι ℝ :=
  ∫ x, Ζby H ⇑(x : EuclideanSpace ℝ n) ∂nu

noncomputable def Ζbh : Matrix n n ℝ :=
  ∫ x, Ζbt ⇑(x : EuclideanSpace ℝ n) ∂nu

noncomputable def Ζjl (H : ι → Matrix n n ℝ) : ι → ℝ :=
  ∫ x, Ζln H ⇑(x : EuclideanSpace ℝ n) ∂nu

omit [DecidableEq n] in
theorem integratedKernel_entry (H : ι → Matrix n n ℝ) (i j : ι) :
    Ζgy nu H i j = ∫ x, Ζby H ⇑(x : EuclideanSpace ℝ n) i j ∂nu := by
  exact Ζnk nu _ (Ζp nu _ (Ζhi H)) i j

omit [DecidableEq n] in
theorem firstCoefficients_entry (H : ι → Matrix n n ℝ) (i : ι) :
    Ζjl nu H i =
      ∫ x, -(Fintype.card n : ℝ) *
        (⇑(x : EuclideanSpace ℝ n) ⬝ᵥ (H i *ᵥ ⇑(x : EuclideanSpace ℝ n))) ∂nu := by
  exact eval_integral
    (fun i => (Ζp nu _ (Ζiz H)).eval i) i



variable [Nonempty n]

theorem integrated_contraction (b : Basis ι ℝ (Ζbm (n := n))) (hb : Ζaj b) :
    Ζb (frame b) (Ζgy nu (frame b)) =
      (-((Fintype.card n : ℝ) - 2) / 2) • Ζbh nu := by
  rw [Ζgy, contraction_integral nu _ _
    (Ζp nu _ (Ζhi (frame b)))]
  simp_rw [pointwise_contraction b hb _ (Ζib _)]
  rw [Ζbh, ← integral_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  ext i j
  simp only [Ζbt, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem Ζlf
    (b : Basis ι ℝ (Ζbm (n := n))) (hb : Ζaj b) :
    (∑ i, Ζjl nu (frame b) i • frame b i) = Ζbh nu := by
  change synthesis (frame b) (∫ x, Ζln (frame b) ⇑(x : EuclideanSpace ℝ n) ∂nu) = _
  rw [synthesis_integral nu _ _
    (Ζp nu _ (Ζiz (frame b))), Ζbh]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  exact Ζlm b hb _ (Ζib x)


omit [Fintype ι] [Nonempty n] in
theorem Ζmw : (Ζbh nu).trace = 0 := by
  rw [Ζbh, integral_trace nu _
    (Ζp nu _ Ζes)]
  have hzero : ∀ x : Ζa n, (Ζbt ⇑(x : EuclideanSpace ℝ n)).trace = 0 := by
    intro x
    simp [Ζbt, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_vecMulVec, Ζib x]
  simp_rw [hzero]
  exact integral_zero _ _

omit [Fintype ι] [Nonempty n] in
theorem Ζoe : (Ζbh nu).IsSymm := by
  apply integral_isSymm nu _ (Ζp nu _ Ζes)
  intro x
  change (Ζbt ⇑(x : EuclideanSpace ℝ n))ᵀ = _
  simp [Ζbt, Matrix.transpose_sub, Matrix.transpose_smul, transpose_vecMulVec]

end ShadowVerification.Integrated

end

section

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Matrix MeasureTheory Set Module
namespace ShadowVerification.AreaContraction
open Spherical Projective Coordinates Integrated
open _root_.ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def Ζab (H : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) + 2) * (x ⬝ᵥ (H *ᵥ x)) ^ 2 -
    2 * (Fintype.card n : ℝ) * ((H *ᵥ x) ⬝ᵥ (H *ᵥ x))

omit [DecidableEq n] in
theorem Ζpk (H : Matrix n n ℝ) (hH : H.IsSymm) (x : n → ℝ) :
    Ζab H x =
      (Fintype.card n : ℝ) * ((Fintype.card n : ℝ) + 2) * (x ⬝ᵥ (H *ᵥ x)) ^ 2 -
        2 * (Fintype.card n : ℝ) * (x ⬝ᵥ (H *ᵥ (H *ᵥ x))) := by
  have h : x ⬝ᵥ (H *ᵥ (H *ᵥ x)) = (H *ᵥ x) ⬝ᵥ (H *ᵥ x) := by
    simpa only [hH.eq] using dotProduct_transpose_mulVec H x (H *ᵥ x)
  simp only [Ζab, h]

omit [DecidableEq n] in
theorem density_polarization {ι : Type*} (H : ι → Matrix n n ℝ) (x : n → ℝ) (i j : ι) :
    Ζby H x i j =
      (Ζab (H i + H j) x - Ζab (H i) x - Ζab (H j) x) / 2 := by
  rw [Ζky]
  simp only [Ζab, Matrix.add_mulVec, dotProduct_add, add_dotProduct]
  rw [dotProduct_comm (H j *ᵥ x) (H i *ᵥ x)]
  ring

omit [DecidableEq n] in
theorem Ζdr (H : Matrix n n ℝ) :
    Continuous (fun x : Ζa n => Ζab H ⇑(x : EuclideanSpace ℝ n)) := by
  unfold Ζab dotProduct Matrix.mulVec
  fun_prop

variable [Nonempty n] [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]
  (A : Set (Ζa n))

noncomputable def Ζaw (H : Matrix n n ℝ) : ℝ :=
  deriv (fun t => Ζd mu A (Ζj (operator H) t)) 0

noncomputable def Ζal (H : Matrix n n ℝ) : ℝ :=
  deriv (deriv (fun t => Ζd mu A (Ζj (operator H) t))) 0

theorem Ζdh (hA : MeasurableSet A) (H : Matrix n n ℝ)
    (hH : H.IsSymm) (ht : H.trace = 0) :
    Ζal mu A H = ∫ x in A, Ζab H ⇑(x : EuclideanSpace ℝ n) ∂probability mu := by
  simp_rw [Ζpk H hH]
  exact area_second_matrix mu H hH ht A hA

theorem firstArea_neg (hA : MeasurableSet A) (H : Matrix n n ℝ)
    (hH : H.IsSymm) (ht : H.trace = 0) : Ζaw mu A (-H) = -Ζaw mu A H := by
  unfold Ζaw
  rw [(Ζjk mu (-H) hH.neg (by simp [Matrix.trace_neg, ht]) A hA).deriv,
    (Ζjk mu H hH ht A hA).deriv, ← integral_neg]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp [Matrix.neg_mulVec, dotProduct_neg]

theorem secondArea_neg (hA : MeasurableSet A) (H : Matrix n n ℝ)
    (hH : H.IsSymm) (ht : H.trace = 0) : Ζal mu A (-H) = Ζal mu A H := by
  rw [Ζdh mu A hA (-H) hH.neg (by simp [Matrix.trace_neg, ht]),
    Ζdh mu A hA H hH ht]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp [Ζab, Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct]

variable {ι : Type*} [Fintype ι]

noncomputable def Ζez (H : ι → Matrix n n ℝ) : Matrix ι ι ℝ :=
  fun i j => (Ζal mu A (H i + H j) - Ζal mu A (H i) - Ζal mu A (H j)) / 2

theorem Ζju (hA : MeasurableSet A) (H : ι → Matrix n n ℝ)
    (hH : ∀ i, (H i).IsSymm) (ht : ∀ i, (H i).trace = 0) :
    Ζez mu A H = Ζgy ((probability mu).restrict A) H := by
  ext i j
  have hint : ∀ M : Matrix n n ℝ,
      Integrable (fun x : Ζa n => Ζab M ⇑(x : EuclideanSpace ℝ n))
        ((probability mu).restrict A) :=
    fun M => Ζp _ _ (Ζdr M)
  rw [integratedKernel_entry]
  change (Ζal mu A (H i + H j) - Ζal mu A (H i) - Ζal mu A (H j)) / 2 = _
  rw [Ζdh mu A hA _ ((hH i).add (hH j)) (by simp [Matrix.trace_add, ht]),
    Ζdh mu A hA _ (hH i) (ht i), Ζdh mu A hA _ (hH j) (ht j)]
  simp_rw [density_polarization]
  have hd : Integrable (fun x : Ζa n =>
      Ζab (H i + H j) ⇑(x : EuclideanSpace ℝ n) -
      Ζab (H i) ⇑(x : EuclideanSpace ℝ n)) ((probability mu).restrict A) := by
    exact Ζp _ _
      ((Ζdr (H i + H j)).sub (Ζdr (H i)))
  rw [integral_div, integral_sub hd (hint (H j)),
    integral_sub (hint (H i + H j)) (hint (H i))]

theorem firstArea_eq_coefficients (hA : MeasurableSet A) (H : ι → Matrix n n ℝ)
    (hH : ∀ i, (H i).IsSymm) (ht : ∀ i, (H i).trace = 0) :
    (fun i => Ζaw mu A (H i)) = Ζjl ((probability mu).restrict A) H := by
  funext i
  rw [firstCoefficients_entry]
  exact (Ζjk mu (H i) (hH i) (ht i) A hA).deriv

theorem area_contraction (hA : MeasurableSet A)
    (b : Basis ι ℝ (Ζbm (n := n))) (hb : Ζaj b) :
    Ζb (frame b) (Ζez mu A (frame b)) =
      (-((Fintype.card n : ℝ) - 2) / 2) • Ζbh ((probability mu).restrict A) := by
  rw [Ζju mu A hA (frame b)
    (fun i => (b i).property.1) (fun i => (b i).property.2)]
  exact integrated_contraction _ b hb


theorem firstArea_reconstruction (hA : MeasurableSet A)
    (b : Basis ι ℝ (Ζbm (n := n))) (hb : Ζaj b) :
    (∑ i, Ζaw mu A (frame b i) • frame b i) = Ζbh ((probability mu).restrict A) := by
  have h := firstArea_eq_coefficients mu A hA (frame b)
    (fun i => (b i).property.1) (fun i => (b i).property.2)
  change MatrixIntegral.synthesis (frame b) (fun i => Ζaw mu A (frame b i)) = _
  rw [h]
  exact Ζlf _ b hb

end ShadowVerification.AreaContraction

end

section

open scoped BigOperators Matrix
open Matrix Module
namespace ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def flatten : Matrix n n ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (n × n) where
  toFun A := WithLp.toLp 2 (fun p => A p.1 p.2)
  invFun x := fun i j => x (i, j)
  left_inv A := rfl
  right_inv x := by ext p; rfl
  map_add' A B := rfl
  map_smul' r A := rfl

omit [DecidableEq n] in
theorem flatten_pairing (A B : Matrix n n ℝ) :
    inner ℝ (flatten A) (flatten B) = pairing A B := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    flatten, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_prod_type, pairing]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

noncomputable def Ζdb : Submodule ℝ (EuclideanSpace ℝ (n × n)) :=
  (Ζbm (n := n)).map (flatten : Matrix n n ℝ ≃ₗ[ℝ] _).toLinearMap

noncomputable def Ζjv : Ζbm (n := n) ≃ₗ[ℝ] Ζdb (n := n) :=
  Submodule.equivMapOfInjective (flatten : Matrix n n ℝ ≃ₗ[ℝ] _).toLinearMap
    flatten.injective Ζbm

abbrev Ζm (n : Type*) [Fintype n] :=
  Fin (Module.finrank ℝ (Ζdb (n := n)))

noncomputable def Ζe : Basis (Ζm n) ℝ (Ζbm (n := n)) :=
  (stdOrthonormalBasis ℝ (Ζdb (n := n))).toBasis.map Ζjv.symm

omit [DecidableEq n] in
theorem Ζjw (i : Ζm n) :
    flatten (frame (Ζe (n := n)) i) =
      (stdOrthonormalBasis ℝ (Ζdb (n := n)) i).val := by
  change flatten ((Ζjv (n := n)).symm
    (stdOrthonormalBasis ℝ (Ζdb (n := n)) i)).val = _
  exact Submodule.map_equivMapOfInjective_symm_apply _ _ _ _

omit [DecidableEq n] in

theorem Ζbf : Ζaj (Ζe (n := n)) := by
  classical
  unfold Ζaj
  intro i j
  rw [← flatten_pairing, Ζjw, Ζjw]
  have h := (stdOrthonormalBasis ℝ (Ζdb (n := n))).inner_eq_ite i j
  by_cases hij : i = j
  · simpa only [Submodule.coe_inner, if_pos hij] using h
  · simpa only [Submodule.coe_inner, if_neg hij] using h

end ShadowVerification.Frame

end

section

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Matrix MeasureTheory Set Module

namespace ShadowVerification.Harmonicity
open Spherical Projective Coordinates Integrated AreaContraction
open _root_.ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]
  (A : Set (Ζa n))




end ShadowVerification.Harmonicity

end

section

open Set MeasureTheory
open scoped BigOperators

namespace ShadowVerification.Composition
open Spherical Projective Coordinates Integrated
open _root_.ShadowVerification.Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem action_trans (T U : E ≃L[ℝ] E) (x : Sphere E) :
    action (T.trans U) x = action U (action T x) := by
  apply Subtype.ext
  change NormedSpace.normalize (U (T x)) =
    NormedSpace.normalize (U (‖T x‖⁻¹ • T x))
  rw [map_smul, NormedSpace.normalize_smul_of_pos (by
    apply inv_pos.mpr
    exact norm_pos_iff.mpr (by simpa only [map_zero] using T.injective.ne (Ζt x)))]

theorem action_trans_image (T U : E ≃L[ℝ] E) (A : Set (Sphere E)) :
    action (T.trans U) '' A = action U '' (action T '' A) := by
  rw [image_image]
  congr 1
  funext x
  exact action_trans T U x

variable [MeasurableSpace E] (mu : Measure E)

theorem Ζdw (T U : E ≃L[ℝ] E) (A : Set (Sphere E)) :
    Ζd mu A (T.trans U) = Ζd mu (action T '' A) U := by
  unfold Ζd
  rw [action_trans_image]

end ShadowVerification.Composition

namespace ShadowVerification.Composition
open Spherical Projective Coordinates Integrated Harmonicity
open _root_.ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]


end ShadowVerification.Composition

end

section

open Set MeasureTheory
open scoped Topology
namespace ShadowVerification.DualFlow
open _root_.ShadowVerification.Dual _root_.ShadowVerification.Composition
open Projective Spherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem Ζnz (T U : E ≃L[ℝ] E)
    (h : ∀ x y : E, inner ℝ (T x) (U y) = inner ℝ x y) : U = dualEquiv T := by
  ext y
  apply ext_inner_left ℝ
  intro z
  obtain ⟨x, rfl⟩ := T.surjective z
  rw [h, Ζll]

theorem dual_trans (T U : E ≃L[ℝ] E) :
    dualEquiv (T.trans U) = (dualEquiv T).trans (dualEquiv U) := by
  symm
  apply Ζnz
  intro x y
  change inner ℝ (U (T x)) (dualEquiv U (dualEquiv T y)) = _
  rw [Ζll, Ζll]

theorem exp_mul_neg (H : E →L[ℝ] E) :
    NormedSpace.exp H * NormedSpace.exp (-H) = 1 := by
  have hh := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (Commute.refl H).neg_right
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  simpa using hh.symm

theorem dual_flow (H : E →L[ℝ] E) (t : ℝ) :
    dualEquiv (Ζj H t) = Ζj (-star H) t := by
  symm
  apply Ζnz
  intro x y
  simp only [Ζbx, flow]
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change inner ℝ x ((star (NormedSpace.exp (t • H)) *
    NormedSpace.exp (t • (-star H))) y) = inner ℝ x y
  rw [NormedSpace.star_exp, star_smul, star_trivial, smul_neg, exp_mul_neg]
  simp

theorem Ζfa (H : E →L[ℝ] E)
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (t : ℝ) :
    dualEquiv (Ζj H t) = Ζj (-H) t := by
  rw [dual_flow]
  have hstar : star H = H := hH.isSelfAdjoint
  rw [hstar]

theorem dual_trans_flow (T : E ≃L[ℝ] E) (H : E →L[ℝ] E) (t : ℝ) :
    dualEquiv (T.trans (Ζj H t)) = (dualEquiv T).trans (Ζj (-star H) t) := by
  rw [dual_trans, dual_flow]

theorem skew_flow_inner (H : E →L[ℝ] E) (hH : star H = -H) (t : ℝ) (x y : E) :
    inner ℝ (Ζj H t x) (Ζj H t y) = inner ℝ x y := by
  have h := Ζll (Ζj H t) x y
  rwa [dual_flow, hH, neg_neg] at h

theorem skew_flow_norm (H : E →L[ℝ] E) (hH : star H = -H) (t : ℝ) (x : E) :
    ‖Ζj H t x‖ = ‖x‖ := by
  have h := skew_flow_inner H hH t x x
  simp only [real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

variable [MeasurableSpace E] (mu : Measure E)


theorem dual_area_flow_symmetric (B : Set (Sphere E)) (T : E ≃L[ℝ] E)
    (H : E →L[ℝ] E) (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (t : ℝ) :
    Ζd mu B (dualEquiv (T.trans (Ζj H t))) =
      Ζd mu (action (dualEquiv T) '' B) (Ζj (-H) t) := by
  rw [dual_trans, Ζfa H hH, Ζdw]

end ShadowVerification.DualFlow

end

section

open Set MeasureTheory
namespace ShadowVerification.Invariance
open Spherical Projective Regularity DualFlow
open _root_.ShadowVerification.Dual _root_.ShadowVerification.Composition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem scalar_flow_apply (s t : ℝ) (x : E) :
    Ζj (s • (1 : E →L[ℝ] E)) t x = Real.exp (t * s) • x := by
  rw [Ζbx]
  apply Ζdj
  simp

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem Ζch (A : Set (Sphere E)) (hA : MeasurableSet A)
    (T : E ≃L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hT : ∀ x : Sphere E, ‖T x‖ = c) : Ζd mu A T = area mu A := by
  rw [Ζbu mu A hA]
  have hI (D : Set (Sphere E)) :
      Ζr ((probability mu).restrict D) (Module.finrank ℝ E)
        (T : E →L[ℝ] E) = (probability mu).real D * c⁻¹ ^ Module.finrank ℝ E := by
    unfold Ζr Ζfo
    simp_rw [ContinuousLinearEquiv.coe_coe, hT]
    simp [measureReal_def]
  unfold Ζcg
  rw [hI A]
  have hwhole : Ζr (probability mu) (Module.finrank ℝ E)
      (T : E →L[ℝ] E) = c⁻¹ ^ Module.finrank ℝ E := by
    simpa using hI univ
  rw [hwhole, mul_div_cancel_right₀ _ (pow_ne_zero _ (inv_ne_zero hc.ne'))]
  rfl

theorem skew_area (A : Set (Sphere E)) (hA : MeasurableSet A)
    (H : E →L[ℝ] E) (hH : star H = -H) (t : ℝ) :
    Ζd mu A (Ζj H t) = area mu A := by
  apply Ζch mu A hA _ 1 (by norm_num)
  intro x
  rw [skew_flow_norm H hH]
  exact mem_sphere_zero_iff_norm.mp x.property

theorem scalar_area (A : Set (Sphere E)) (hA : MeasurableSet A) (s t : ℝ) :
    Ζd mu A (Ζj (s • (1 : E →L[ℝ] E)) t) = area mu A := by
  apply Ζch mu A hA _ (Real.exp (t * s)) (Real.exp_pos _)
  intro x
  rw [scalar_flow_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mem_sphere_zero_iff_norm.mp x.property, mul_one]

theorem Ζds (A : Set (Sphere E)) (hA : MeasurableSet A)
    (T : E ≃L[ℝ] E) (H : E →L[ℝ] E) (hH : star H = -H) (t : ℝ) :
    Ζd mu A (T.trans (Ζj H t)) = Ζd mu A T := by
  rw [Ζdw, skew_area mu _ (Ζn T A hA) H hH]
  rfl

theorem Ζdf (A : Set (Sphere E)) (hA : MeasurableSet A)
    (T : E ≃L[ℝ] E) (s t : ℝ) :
    Ζd mu A (T.trans (Ζj (s • (1 : E →L[ℝ] E)) t)) =
      Ζd mu A T := by
  rw [Ζdw, scalar_area mu _ (Ζn T A hA)]
  rfl

theorem Ζko (B : Set (Sphere E)) (hB : MeasurableSet B)
    (T : E ≃L[ℝ] E) (H : E →L[ℝ] E) (hH : star H = -H) (t : ℝ) :
    Ζd mu B (dualEquiv (T.trans (Ζj H t))) =
      Ζd mu B (dualEquiv T) := by
  rw [dual_trans_flow, hH, neg_neg]
  exact Ζds mu B hB (dualEquiv T) H hH t

theorem Ζjm (B : Set (Sphere E)) (hB : MeasurableSet B)
    (T : E ≃L[ℝ] E) (s t : ℝ) :
    Ζd mu B (dualEquiv (T.trans (Ζj (s • (1 : E →L[ℝ] E)) t))) =
      Ζd mu B (dualEquiv T) := by
  rw [dual_trans_flow, star_smul, star_trivial, star_one, ← neg_smul]
  exact Ζdf mu B hB (dualEquiv T) (-s) t

end ShadowVerification.Invariance

end

section

noncomputable section
open Set MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.OrthogonalHaar
open Spherical

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

abbrev Group := unitary (E →L[ℝ] E)

instance groupCompact : CompactSpace (Group E) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_iff_isClosed_bounded).mpr
  refine ⟨isClosed_unitary, ?_⟩
  exact (isBounded_iff_forall_norm_le).mpr ⟨1, fun u hu =>
    le_of_eq (CStarRing.norm_of_mem_unitary hu)⟩

instance groupMeasurableSpace : MeasurableSpace (Group E) := borel (Group E)
instance groupBorelSpace : BorelSpace (Group E) := ⟨rfl⟩

noncomputable def haar : Measure (Group E) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Group E))

instance haarProbability : IsProbabilityMeasure (haar E) := by
  constructor
  exact Measure.haarMeasure_self

instance haarLeftInvariant : (haar E).IsMulLeftInvariant := by
  unfold haar
  infer_instance

instance haarIsHaar : (haar E).IsHaarMeasure := by
  unfold haar
  infer_instance

theorem Ζcl (R : Group E) : (haar E).map (· * R) = haar E := by
  have hm : Measurable (fun U : Group E => U * R) := (continuous_mul_const R).measurable
  let : IsProbabilityMeasure ((haar E).map (· * R)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

instance haarRightInvariant : (haar E).IsMulRightInvariant := ⟨Ζcl E⟩

variable {E}
omit [Nontrivial E]

noncomputable def rotate (R : Group E) (x : Sphere E) : Sphere E :=
  ⟨(R : E →L[ℝ] E) x, by
    rw [mem_sphere_zero_iff_norm, Unitary.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.property⟩

theorem rotate_mul (R S : Group E) (x : Sphere E) :
    rotate (R * S) x = rotate R (rotate S x) := rfl

theorem Ζo : Continuous (fun z : Group E × Sphere E => rotate z.1 z.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).clm_apply
    (continuous_subtype_val.comp continuous_snd)

theorem Ζet (R : Group E) (x y : Sphere E) :
    inner ℝ (rotate R x : E) (rotate R y : E) = inner ℝ (x : E) (y : E) :=
  Unitary.inner_map_map R x y

theorem Ζcv (x y : Sphere E) :
    ∃ R : Group E, rotate R x = y ∧ rotate R y = x := by
  let L := (ℝ ∙ ((x : E) - (y : E)))ᗮ.reflection
  let R : Group E := Unitary.linearIsometryEquiv.symm L
  have hn : ‖(x : E)‖ = ‖(y : E)‖ := by
    rw [mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp y.property]
  have hx : L x = (y : E) := Submodule.reflection_sub hn
  refine ⟨R, Subtype.ext hx, Subtype.ext ?_⟩
  change L y = (x : E)
  rw [← hx]
  exact Submodule.reflection_reflection _ _

end ShadowVerification.OrthogonalHaar

end

end

section

noncomputable section
open Set MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.SphericalRotation
open Spherical OrthogonalHaar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem rotate_eq_action (R : OrthogonalHaar.Group E) :
    rotate R = action (Unitary.linearIsometryEquiv R).toContinuousLinearEquiv := by
  funext x
  apply Subtype.ext
  rw [Ζlk]
  change (R : E →L[ℝ] E) x = ‖(R : E →L[ℝ] E) x‖⁻¹ • (R : E →L[ℝ] E) x
  rw [Unitary.norm_map, mem_sphere_zero_iff_norm.mp x.property]
  simp

theorem Ζae (R : OrthogonalHaar.Group E) :
    MeasurePreserving (rotate R) (probability mu) (probability mu) := by
  rw [rotate_eq_action]
  let T := (Unitary.linearIsometryEquiv R).toContinuousLinearEquiv
  have hm := (Ζji T).measurable
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hm hA]
  have hv := Invariance.Ζch mu (action T ⁻¹' A)
    (hA.preimage hm) T 1 (by norm_num) (fun x => by
      change ‖(R : E →L[ℝ] E) x‖ = 1
      rw [Unitary.norm_map]
      exact mem_sphere_zero_iff_norm.mp x.property)
  unfold Ζd at hv
  have hs : Function.Surjective (action T) := (Ζkg T).surjective
  rw [hs.image_preimage] at hv
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hv.symm

theorem orbit_map_eq (x y : Sphere E) :
    (haar E).map (fun R => rotate R x) = (haar E).map (fun R => rotate R y) := by
  obtain ⟨S, hS, _⟩ := Ζcv x y
  have hm : Measurable (fun R : OrthogonalHaar.Group E => rotate R x) :=
    (Ζo.comp (continuous_id.prodMk continuous_const)).measurable
  have hmul : Measurable (fun R : OrthogonalHaar.Group E => R * S) :=
    (continuous_mul_const S).measurable
  calc
    (haar E).map (fun R => rotate R x) =
        ((haar E).map (· * S)).map (fun R => rotate R x) := by rw [Ζcl]
    _ = (haar E).map (fun R => rotate R y) := by
      rw [Measure.map_map hm hmul]
      congr 1
      funext R
      exact (rotate_mul R S x).trans (congrArg (rotate R) hS)

theorem Ζaq (x : Sphere E) :
    (haar E).map (fun R => rotate R x) = probability mu := by
  apply Measure.ext
  intro A hA
  let F : Sphere E → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hA
  have hm (y : Sphere E) : Measurable (fun R : OrthogonalHaar.Group E => rotate R y) :=
    (Ζo.comp (continuous_id.prodMk continuous_const)).measurable
  have hc (y : Sphere E) :
      (∫⁻ R, F (rotate R x) ∂haar E) = ∫⁻ R, F (rotate R y) ∂haar E := by
    rw [← lintegral_map hF (hm x), ← lintegral_map hF (hm y), orbit_map_eq x y]
  calc
    ((haar E).map (fun R => rotate R x)) A = ∫⁻ R, F (rotate R x) ∂haar E := by
      rw [← lintegral_map hF (hm x)]
      simp [F, lintegral_indicator hA]
    _ = ∫⁻ y, ∫⁻ R, F (rotate R y) ∂haar E ∂probability mu := by
      simp_rw [← hc]
      simp
    _ = ∫⁻ R, ∫⁻ y, F (rotate R y) ∂probability mu ∂haar E := by
      apply lintegral_lintegral_swap
      exact (hF.comp (Ζo.comp continuous_swap).measurable).aemeasurable
    _ = probability mu A := by
      simp_rw [(Ζae mu _).lintegral_comp hF]
      simp [F, lintegral_indicator hA]

end ShadowVerification.SphericalRotation

end

end

section

noncomputable section
open Set MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.SphericalPolarIntegration
open Spherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem lintegral_norm (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f ‖x‖ ∂mu) = mu.toSphere univ *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r := by
  calc
    _ = ∫⁻ x : ({0}ᶜ : Set E), f ‖x.1‖ ∂mu.comap (↑) := by
      rw [lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl (fun x : E => f ‖x‖),
        restrict_compl_singleton]
    _ = ∫⁻ x : Sphere E × Ioi (0 : ℝ), f x.2.1
        ∂mu.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      simpa only [Function.comp_def, homeomorphUnitSphereProd_apply_snd_coe] using
        mu.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
          (Homeomorph.measurableEmbedding _) (fun x => f x.2.1)
    _ = _ := by
      rw [lintegral_prod _ (by fun_prop)]
      dsimp only
      rw [lintegral_const, mul_comm]
      unfold Measure.volumeIoiPow
      congr 1
      rw [lintegral_withDensity_eq_lintegral_mul _
        (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (Module.finrank ℝ E - 1)))
        (g := fun r : Ioi (0 : ℝ) => f r.1) (by fun_prop) (by fun_prop)]
      exact lintegral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r)

theorem Ζnl (nu : Measure E) [nu.IsAddHaarMeasure]
    (a : Sphere E) : probability mu = probability nu := by
  rw [← SphericalRotation.Ζaq mu a,
    ← SphericalRotation.Ζaq nu a]

theorem lintegral_ratio_ball (a : Sphere E) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in ball (0 : E) 1, f (DirectionNull.ratio a x) ∂mu) =
      (mu (ball (0 : E) 1)) *
        ∫⁻ x : Sphere E, f (inner ℝ (a : E) (x : E)) ∂probability mu := by
  let F : E → ℝ≥0∞ := (ball (0 : E) 1).indicator (fun x => f (DirectionNull.ratio a x))
  let J : Set (Ioi (0 : ℝ)) := Iio ⟨1, by norm_num⟩
  have hpolar := mu.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
    (Homeomorph.measurableEmbedding _)
    (fun x : Sphere E × Ioi (0 : ℝ) =>
      f (inner ℝ (a : E) (x.1 : E)) * J.indicator (fun _ => 1) x.2)
  have heq : (fun x : ({0}ᶜ : Set E) =>
      f (inner ℝ (a : E) ((homeomorphUnitSphereProd E x).1 : E)) *
        J.indicator (fun _ => 1) (homeomorphUnitSphereProd E x).2) = fun x => F x.1 := by
    funext x
    have hJ : (homeomorphUnitSphereProd E x).2 ∈ J ↔ ‖x.1‖ < 1 := by
      change ((homeomorphUnitSphereProd E x).2 : ℝ) < 1 ↔ _
      rw [homeomorphUnitSphereProd_apply_snd_coe]
    simp only [homeomorphUnitSphereProd_apply_fst_coe, inner_smul_right,
      F, DirectionNull.ratio, div_eq_inv_mul]
    by_cases hx : ‖x.1‖ < 1
    · rw [indicator_of_mem (hJ.mpr hx)]
      simp [hx]
    · rw [indicator_of_notMem (mt hJ.mp hx)]
      simp [hx]
  rw [heq, lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl F,
    restrict_compl_singleton, lintegral_indicator measurableSet_ball] at hpolar
  rw [hpolar, lintegral_prod_mul (f := fun x : Sphere E => f (inner ℝ (a : E) (x : E)))
    (g := J.indicator (fun _ => 1)) (by fun_prop)
    (by exact (measurable_const.indicator measurableSet_Iio).aemeasurable),
    lintegral_indicator measurableSet_Iio, lintegral_one]
  have hrad : (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) J =
      (Module.finrank ℝ E : ℝ≥0∞)⁻¹ := by
    rw [Measure.volumeIoiPow_apply_Iio]
    have hd := Module.finrank_pos (R := ℝ) (M := E)
    have he : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = (Module.finrank ℝ E : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hd
    simp [he, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hd)]
  rw [Measure.restrict_apply_univ, hrad]
  unfold probability
  rw [lintegral_smul_measure, Measure.toSphere_apply_univ, ENNReal.mul_inv, smul_eq_mul] <;>
    try { simp [Module.finrank_pos.ne'] }
  have hb : mu (ball (0 : E) 1) ≠ 0 := (measure_ball_pos mu 0 zero_lt_one).ne'
  have hbt : mu (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  calc
    _ = (Module.finrank ℝ E : ℝ≥0∞)⁻¹ *
        ∫⁻ x : Sphere E, f (inner ℝ (a : E) (x : E)) ∂mu.toSphere := mul_comm _ _
    _ = _ := by
      rw [← mul_assoc, mul_left_comm (mu (ball (0 : E) 1)),
        ENNReal.mul_inv_cancel hb hbt, mul_one]

end ShadowVerification.SphericalPolarIntegration

end

end

section

noncomputable section
open Set MeasureTheory Real
open scoped Topology ENNReal
namespace ShadowVerification.PlanarLatitude

def kernel (m : ℕ) (f : ℝ → ℝ≥0∞) (q : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1 then
    ENNReal.ofReal (q.2 ^ m) * f (q.1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) else 0

theorem kernel_measurable (m : ℕ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable (kernel m f) := by
  unfold kernel
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

theorem kernel_iterated (m : ℕ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q : ℝ × ℝ, kernel m f q) =
      ∫⁻ t : ℝ, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ m) *
        (if t ^ 2 + r ^ 2 < 1 then f (t / Real.sqrt (t ^ 2 + r ^ 2)) else 0) := by
  rw [Measure.volume_eq_prod, lintegral_prod _ (kernel_measurable m f hf).aemeasurable]
  apply lintegral_congr
  intro t
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro r
  by_cases hr : 0 < r <;> by_cases hb : t ^ 2 + r ^ 2 < 1 <;>
    simp [kernel, hr, hb]

theorem polar_kernel (m : ℕ) (f : ℝ → ℝ≥0∞) (R theta : ℝ)
    (hR : 0 < R) (htheta : theta ∈ Ioo (-Real.pi) Real.pi) :
    ENNReal.ofReal R * kernel m f (polarCoord.symm (R,theta)) =
      (Iio (1 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ (m+1))) R *
      (Ioi (0 : ℝ)).indicator
        (fun t => ENNReal.ofReal (Real.sin t ^ m) * f (Real.cos t)) theta := by
  have hsq : (R * Real.cos theta) ^ 2 + (R * Real.sin theta) ^ 2 = R ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq theta]
  have hr : R ^ 2 < 1 ↔ R < 1 := by constructor <;> intro h <;> nlinarith
  have ht : 0 < Real.sin theta ↔ 0 < theta := by
    constructor
    · intro h
      by_contra! hn
      exact (not_lt_of_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le hn htheta.1.le)) h
    · intro h
      exact Real.sin_pos_of_pos_of_lt_pi h htheta.2
  have hratio : R * Real.cos theta / Real.sqrt (R ^ 2) = Real.cos theta := by
    rw [Real.sqrt_sq hR.le]
    field_simp
  simp only [kernel, polarCoord_symm_apply, hsq, mul_pos_iff_of_pos_left hR, ht, hr, hratio]
  by_cases ht0 : 0 < theta <;> by_cases hr1 : R < 1
  · simp only [ht0, hr1, and_self, ite_true, indicator, mem_Iio, mem_Ioi]
    rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hR.le _), pow_succ,
      ENNReal.ofReal_mul (pow_nonneg hR.le _)]
    ac_rfl
  · simp [ht0, hr1]
  · simp [ht0, hr1]
  · simp [ht0, hr1]

theorem kernel_integral (m : ℕ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q : ℝ × ℝ, kernel m f q) =
      ENNReal.ofReal ((1 : ℝ) / (m+2)) *
        ∫⁻ theta in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin theta ^ m) * f (Real.cos theta) := by
  rw [← lintegral_comp_polarCoord_symm]
  simp only [smul_eq_mul]
  have heq := setLIntegral_congr_fun (μ := volume) (polarCoord.open_target.measurableSet)
    (fun q hq => polar_kernel m f q.1 q.2 hq.1 hq.2)
  rw [heq]
  change (∫⁻ q : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    (Iio (1 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ (m+1))) q.1 *
      (Ioi (0 : ℝ)).indicator
        (fun t => ENNReal.ofReal (Real.sin t ^ m) * f (Real.cos t)) q.2) = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (f := (Iio (1 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ (m+1))))
      (g := (Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal (Real.sin t ^ m) * f (Real.cos t)))
      ((by fun_prop : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ (m+1)))).indicator measurableSet_Iio).aemeasurable
      ((by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal (Real.sin t ^ m) * f (Real.cos t))).indicator measurableSet_Ioi).aemeasurable,
    lintegral_indicator measurableSet_Iio, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Iio, Measure.restrict_restrict measurableSet_Ioi]
  have hfirst : Iio (1 : ℝ) ∩ Ioi 0 = Ioo 0 1 := by ext r; simp; tauto
  have hsecond : Ioi (0 : ℝ) ∩ Ioo (-Real.pi) Real.pi = Ioo 0 Real.pi := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    constructor <;> intro h
    · exact ⟨h.1,h.2.2⟩
    · exact ⟨h.1, by linarith [Real.pi_pos], h.2⟩
  rw [hfirst, hsecond]
  congr 1
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    norm_num [add_assoc]
  · exact (continuous_pow _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact pow_nonneg hr.1.le _

end ShadowVerification.PlanarLatitude

end

end

section

noncomputable section
open Set MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.SphericalAngularMeasure
open Spherical AxisCoordinates SphericalPolarIntegration

def Ζan (m : ℕ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ theta in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin theta ^ m) * f (Real.cos theta)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]

def Ζgt (a : Sphere E) : Measure E :=
  (volume.prod (Measure.addHaar : Measure (perpendicular a))).map (equivalence a)

instance axialHaar_isAddHaarMeasure (a : Sphere E) : (Ζgt a).IsAddHaarMeasure := by
  unfold Ζgt
  infer_instance

omit [Nontrivial E] in
theorem ball_integral (a : Sphere E) [Nontrivial (perpendicular a)]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in ball (0 : E) 1, f (DirectionNull.ratio a x) ∂Ζgt a) =
      (Measure.addHaar : Measure (perpendicular a)).toSphere univ *
        ENNReal.ofReal ((1 : ℝ) / (Module.finrank ℝ (perpendicular a) + 1)) *
          Ζan (Module.finrank ℝ (perpendicular a) - 1) f := by
  let nu : Measure (perpendicular a) := Measure.addHaar
  let F : E → ℝ≥0∞ := (ball (0 : E) 1).indicator (fun x => f (DirectionNull.ratio a x))
  have hF : Measurable F := (hf.comp (DirectionNull.ratio_measurable a)).indicator measurableSet_ball
  have heq (t : ℝ) (v : perpendicular a) : F (equivalence a (t,v)) =
      if t ^ 2 + ‖v‖ ^ 2 < 1 then f (t / Real.sqrt (t ^ 2 + ‖v‖ ^ 2)) else 0 := by
    have hb : equivalence a (t,v) ∈ ball (0 : E) 1 ↔ t ^ 2 + ‖v‖ ^ 2 < 1 := by
      rw [mem_ball_zero_iff]
      have hn := Ζmv a t v
      have hnorm := norm_nonneg (equivalence a (t,v))
      constructor <;> intro h <;> nlinarith
    simp only [F, indicator, hb, ratio_equivalence]
  rw [← lintegral_indicator measurableSet_ball]
  change (∫⁻ x, F x ∂(volume.prod nu).map (equivalence a)) = _
  have he : Measurable (equivalence a) := (equivalence a).toContinuousLinearEquiv.continuous.measurable
  rw [lintegral_map hF he,
    lintegral_prod (μ := volume) (ν := nu) (fun z : ℝ × perpendicular a => F (equivalence a z))
      (by fun_prop)]
  simp_rw [heq]
  have hn (t : ℝ) := lintegral_norm nu
    (fun r : ℝ => if t ^ 2 + r ^ 2 < 1 then f (t / Real.sqrt (t ^ 2 + r ^ 2)) else 0)
    (Measurable.ite (by measurability) (by fun_prop) measurable_const)
  simp_rw [hn]
  rw [lintegral_const_mul' _ _ (measure_ne_top _ _), ← PlanarLatitude.kernel_iterated _ f hf,
    PlanarLatitude.kernel_integral _ f hf, ← mul_assoc]
  have hd : 0 < Module.finrank ℝ (perpendicular a) := Module.finrank_pos
  have hc : ((Module.finrank ℝ (perpendicular a) - 1 : ℕ) : ℝ) + 2 =
      (Module.finrank ℝ (perpendicular a) : ℝ) + 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
    ring
  rw [hc]
  rfl

theorem lintegral_coordinate (mu : Measure E) [mu.IsAddHaarMeasure]
    (hd : 1 < Module.finrank ℝ E) (a : Sphere E)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Sphere E, f (inner ℝ (a : E) (x : E)) ∂probability mu) =
      (Ζan (Module.finrank ℝ E - 2) (fun _ => 1))⁻¹ *
        Ζan (Module.finrank ℝ E - 2) f := by
  let : Nontrivial (perpendicular a) := Ζbp a hd
  let N := Module.finrank ℝ (perpendicular a)
  let C : ℝ≥0∞ := (Measure.addHaar : Measure (perpendicular a)).toSphere univ *
    ENNReal.ofReal ((1 : ℝ) / (N+1))
  have hn : N - 1 = Module.finrank ℝ E - 2 := by
    have h := Ζgf a
    dsimp [N]
    omega
  have hC0 : C ≠ 0 := by
    apply mul_ne_zero
    · intro h
      exact (Measure.addHaar : Measure (perpendicular a)).toSphere_ne_zero
        (Measure.measure_univ_eq_zero.mp h)
    · apply ne_of_gt
      positivity
  have hCt : C ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  have hb0 : Ζgt a (ball (0 : E) 1) ≠ 0 := (measure_ball_pos _ _ zero_lt_one).ne'
  have hbt : Ζgt a (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hball (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      Ζgt a (ball (0 : E) 1) *
          (∫⁻ x : Sphere E, g (inner ℝ (a : E) (x : E)) ∂probability mu) =
        C * Ζan (Module.finrank ℝ E - 2) g := by
    rw [Ζnl mu (Ζgt a) a,
      ← lintegral_ratio_ball (Ζgt a) a g hg, ball_integral a g hg]
    simp only [C, N, hn]
  have hone := hball (fun _ => 1) measurable_const
  simp only [lintegral_one, measure_univ, mul_one] at hone
  have hJ0 : Ζan (Module.finrank ℝ E - 2) (fun _ => 1) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hone
    exact hb0 hone
  have hJt : Ζan (Module.finrank ℝ E - 2) (fun _ => 1) ≠ ∞ :=
    (ENNReal.lt_top_of_mul_ne_top_right (hone ▸ hbt) hC0).ne
  have he := hball f hf
  rw [hone, mul_assoc] at he
  have he' := (ENNReal.mul_right_inj hC0 hCt).mp he
  calc
    _ = (Ζan (Module.finrank ℝ E - 2) (fun _ => 1))⁻¹ *
        (Ζan (Module.finrank ℝ E - 2) (fun _ => 1) *
          ∫⁻ x : Sphere E, f (inner ℝ (a : E) (x : E)) ∂probability mu) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hJ0 hJt, one_mul]
    _ = _ := by rw [he']

end ShadowVerification.SphericalAngularMeasure

end

end

section

noncomputable section
open Set MeasureTheory Real
open scoped Topology
namespace ShadowVerification.CapFunctions

def Ζz (m : ℕ) (r : ℝ) : ℝ := ∫ t in 0..r, Real.sin t ^ m
def Ζlo (m : ℕ) (r : ℝ) : ℝ := ∫ t in 0..r, Real.cos t ^ m
def normalizer (m : ℕ) : ℝ := (Ζz m (Real.pi / 2))⁻¹
def Ζar (m : ℕ) (r : ℝ) : ℝ := normalizer m * Ζz m r
def Ζeu (m : ℕ) (r : ℝ) : ℝ := normalizer m * Ζlo m r
def Ζof (m : ℕ) (r : ℝ) : ℝ :=
  normalizer m * ∫ t in 0..r, Real.cos t ^ 2 * Real.sin t ^ m
def Ζfw (m : ℕ) (r : ℝ) : ℝ :=
  normalizer m * Real.cos r * Real.sin r ^ (m+1)

theorem sinPrimitive_hasDeriv (m : ℕ) (r : ℝ) :
    HasDerivAt (Ζz m) (Real.sin r ^ m) r :=
  intervalIntegral.integral_hasDerivAt_right (by apply Continuous.intervalIntegrable; fun_prop)
    (by exact (Real.continuous_sin.pow m).stronglyMeasurable.stronglyMeasurableAtFilter)
    (by fun_prop)

theorem cosPrimitive_hasDeriv (m : ℕ) (r : ℝ) :
    HasDerivAt (Ζlo m) (Real.cos r ^ m) r :=
  intervalIntegral.integral_hasDerivAt_right (by apply Continuous.intervalIntegrable; fun_prop)
    (by exact (Real.continuous_cos.pow m).stronglyMeasurable.stronglyMeasurableAtFilter)
    (by fun_prop)

theorem Ζkp (m : ℕ) (r : ℝ) (hr : 0 < r) (hpi : r ≤ Real.pi) :
    0 < Ζz m r := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (by apply Continuous.intervalIntegrable; fun_prop) _ hr
  intro t ht
  exact pow_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_le hpi)) _

theorem Ζcm (m : ℕ) : 0 < normalizer m :=
  inv_pos.mpr (Ζkp m _ (by positivity) (by linarith [Real.pi_pos]))

theorem sinPrimitive_reflection (m : ℕ) (r : ℝ) :
    Ζz m (Real.pi-r) + Ζz m r = Ζz m Real.pi := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := r)
    (fun x : ℝ => Real.sin x ^ m) Real.pi
  simp only [Real.sin_pi_sub, sub_zero] at h
  rw [Ζz, Ζz, h]
  exact intervalIntegral.integral_add_adjacent_intervals (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)

theorem sinPrimitive_pi (m : ℕ) : Ζz m Real.pi = 2 * Ζz m (Real.pi/2) := by
  have h := sinPrimitive_reflection m (Real.pi/2)
  have he : Real.pi-Real.pi/2 = Real.pi/2 := by ring
  rw [he] at h
  linarith

theorem Ζgi (m : ℕ) : Ζar m 0 = 0 := by simp [Ζar,Ζz]

theorem Ζdx (m : ℕ) : Ζar m (Real.pi/2) = 1 := by
  exact inv_mul_cancel₀ (Ζkp m _ (by positivity) (by linarith [Real.pi_pos])).ne'

theorem beltMass_zero (m : ℕ) : Ζeu m 0 = 0 := by simp [Ζeu,Ζlo]

theorem Ζhr (m : ℕ) (r : ℝ) :
    Ζeu m r = 1 - Ζar m (Real.pi/2-r) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := r)
    (fun x : ℝ => Real.sin x ^ m) (Real.pi/2)
  simp only [Real.sin_pi_div_two_sub, sub_zero] at h
  have hi := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ))
    (b := Real.pi/2-r) (c := Real.pi/2) (μ := volume) (f := fun x => Real.sin x ^ m)
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [← h] at hi
  change Ζz m (Real.pi/2-r) + Ζlo m r = Ζz m (Real.pi/2) at hi
  have hn := Ζdx m
  unfold Ζeu Ζar at *
  linear_combination normalizer m * hi + hn

theorem beltMass_half_pi (m : ℕ) : Ζeu m (Real.pi/2) = 1 := by
  rw [Ζhr, sub_self, Ζgi, sub_zero]

theorem Ζkq (m : ℕ) (r : ℝ) :
    HasDerivAt (Ζar m) (normalizer m * Real.sin r ^ m) r :=
  (sinPrimitive_hasDeriv m r).const_mul _

theorem beltMass_hasDeriv (m : ℕ) (r : ℝ) :
    HasDerivAt (Ζeu m) (normalizer m * Real.cos r ^ m) r :=
  (cosPrimitive_hasDeriv m r).const_mul _

theorem Ζog (m : ℕ) : Continuous (Ζar m) :=
  continuous_iff_continuousAt.mpr fun r => (Ζkq m r).continuousAt

theorem beltMass_continuous (m : ℕ) : Continuous (Ζeu m) :=
  continuous_iff_continuousAt.mpr fun r => (beltMass_hasDeriv m r).continuousAt

theorem Ζcn (m : ℕ) : StrictMonoOn (Ζar m) (Icc 0 (Real.pi/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (Ζog m).continuousOn
  intro r hr
  rw [interior_Icc] at hr
  rw [(Ζkq m r).deriv]
  exact mul_pos (Ζcm m) (pow_pos
    (Real.sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2,Real.pi_pos])) _)

theorem moment_boundary_hasDeriv (m : ℕ) (r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos t * Real.sin t ^ (m+1))
      (((m+2 : ℕ) : ℝ) * Real.cos r ^ 2 * Real.sin r ^ m - Real.sin r ^ m) r := by
  have h := (Real.hasDerivAt_cos r).mul ((Real.hasDerivAt_sin r).pow (m+1))
  apply h.congr_deriv
  simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
  linear_combination -(Real.sin r ^ m) * (Real.sin_sq_add_cos_sq r)

theorem moment_identity (m : ℕ) (r : ℝ) :
    ((m+2 : ℕ) : ℝ) * Ζof m r - Ζar m r = Ζfw m r := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := r) (fun t _ => moment_boundary_hasDeriv m t) (by apply Continuous.intervalIntegrable; fun_prop)
  simp only [Real.cos_zero,Real.sin_zero,zero_pow (Nat.succ_ne_zero m),mul_zero,sub_zero] at h
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)] at h
  simp_rw [mul_assoc] at h
  rw [intervalIntegral.integral_const_mul] at h
  unfold Ζof Ζar Ζfw Ζz
  linear_combination normalizer m * h

theorem momentBound_pos (m : ℕ) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (Real.pi/2)) :
    0 < Ζfw m r := by
  exact mul_pos (mul_pos (Ζcm m)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hr.1],hr.2⟩))
    (pow_pos (Real.sin_pos_of_pos_of_lt_pi hr.1 (by linarith [Real.pi_pos,hr.2])) _)

end ShadowVerification.CapFunctions

end

end

section

noncomputable section
open Set MeasureTheory Real
open scoped Topology ENNReal
namespace ShadowVerification.AngularNormalization
open Spherical SphericalAngularMeasure CapFunctions

theorem Ζfi (w : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hw : Continuous w) (hpos : ∀ t ∈ Ioo (0 : ℝ) r, 0 ≤ w t) :
    (∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (w t)) = ENNReal.ofReal (∫ t in 0..r, w t) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hw.integrableOn_Icc.mono_set Ioo_subset_Icc_self)]
  · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hpos t ht

theorem angularIntegral_one (m : ℕ) :
    Ζan m (fun _ => 1) = ENNReal.ofReal (Ζz m Real.pi) := by
  simp only [Ζan,mul_one]
  exact Ζfi _ _ Real.pi_pos.le (by fun_prop)
    (fun t ht => pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le) _)

theorem angularIntegral_slice (m : ℕ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) Real.pi)
    (h : ℝ → ℝ≥0∞) :
    Ζan m ((Ioi (Real.cos r)).indicator h) =
      ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (Real.sin t ^ m) * h (Real.cos t) := by
  unfold Ζan
  have heq := setLIntegral_congr_fun (μ := volume) (s := Ioo (0 : ℝ) Real.pi) measurableSet_Ioo
    (f := fun t : ℝ => ENNReal.ofReal (Real.sin t ^ m) *
      (Ioi (Real.cos r)).indicator h (Real.cos t))
    (g := (Iio r).indicator (fun t : ℝ => ENNReal.ofReal (Real.sin t ^ m) * h (Real.cos t)))
    (fun t ht => ?_)
  · rw [heq,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
    have hset : Iio r ∩ Ioo (0 : ℝ) Real.pi = Ioo 0 r := by
      ext t
      simp only [mem_inter_iff,mem_Iio,mem_Ioo]
      constructor <;> intro ht
      · exact ⟨ht.2.1,ht.1⟩
      · exact ⟨ht.2,ht.1,ht.2.trans_le hr.2⟩
    rw [hset]
  · have hc : Real.cos r < Real.cos t ↔ t < r :=
      Real.strictAntiOn_cos.lt_iff_gt hr ⟨ht.1.le,ht.2.le⟩
    by_cases htr : t < r <;> simp [indicator,hc,htr]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]

def slice (a : Sphere E) (r : ℝ) : Set (Sphere E) :=
  {x | Real.cos r < inner ℝ (a : E) (x : E)}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem slice_measurable (a : Sphere E) (r : ℝ) : MeasurableSet (slice a r) :=
  measurableSet_lt measurable_const (by fun_prop)

theorem lintegral_slice (mu : Measure E) [mu.IsAddHaarMeasure]
    (hd : 1 < Module.finrank ℝ E) (a : Sphere E) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) Real.pi)
    (h : ℝ → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ x in slice a r, h (inner ℝ (a : E) (x : E)) ∂probability mu) =
      (ENNReal.ofReal (Ζz (Module.finrank ℝ E - 2) Real.pi))⁻¹ *
        ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (Real.sin t ^ (Module.finrank ℝ E - 2)) * h (Real.cos t) := by
  have heq : (fun x : Sphere E =>
      (Ioi (Real.cos r)).indicator h (inner ℝ (a : E) (x : E))) =
      (slice a r).indicator (fun x : Sphere E => h (inner ℝ (a : E) (x : E))) := by
    funext x
    by_cases hc : Real.cos r < inner ℝ (a : E) (x : E) <;> simp [indicator, slice, hc]
  have hcoord := lintegral_coordinate mu hd a ((Ioi (Real.cos r)).indicator h)
    (hh.indicator measurableSet_Ioi)
  rw [heq,lintegral_indicator (slice_measurable a r),angularIntegral_one,
    angularIntegral_slice _ r hr h] at hcoord
  exact hcoord

end ShadowVerification.AngularNormalization

end

end

section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.SphericalDensity
open Spherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ae_density_ratio (nu : Measure (Sphere E)) [IsFiniteMeasure nu]
    (A : Set (Sphere E)) (hA : MeasurableSet A) :
    ∀ᵐ e ∂nu, e ∉ A →
      Tendsto (fun r => nu (A ∩ closedBall e r) / nu (closedBall e r)) (𝓝[>] 0) (𝓝 0) := by
  let j : Sphere E → E := Subtype.val
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have himage : MeasurableSet (j '' A) := hj.measurableSet_image.mpr hA
  have hd := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (nu.map j) himage
  have hp := ae_of_ae_map hj.measurable.aemeasurable hd
  filter_upwards [hp] with e he hnot
  have hnot' : j e ∉ j '' A := by simpa only [Set.mem_image, hj.injective.eq_iff, exists_eq_right] using hnot
  simp only [Set.indicator_of_notMem hnot'] at he
  have hb (r : ℝ) : j ⁻¹' closedBall (j e) r = closedBall e r := rfl
  have hi (r : ℝ) : j ⁻¹' (j '' A ∩ closedBall (j e) r) = A ∩ closedBall e r := by
    rw [preimage_inter, preimage_image_eq A hj.injective, hb]
  have heq (r : ℝ) :
      (nu.map j) (j '' A ∩ closedBall (j e) r) / (nu.map j) (closedBall (j e) r) =
        nu (A ∩ closedBall e r) / nu (closedBall e r) := by
    rw [Measure.map_apply hj.measurable (himage.inter isClosed_closedBall.measurableSet),
      Measure.map_apply hj.measurable isClosed_closedBall.measurableSet, hi, hb]
  simpa only [heq] using he

theorem exists_density_zero (nu : Measure (Sphere E)) [IsFiniteMeasure nu]
    (A : Set (Sphere E)) (hA : MeasurableSet A) (hcompl : nu Aᶜ ≠ 0) :
    ∃ e : Sphere E, e ∉ A ∧
      Tendsto (fun r => nu (A ∩ closedBall e r) / nu (closedBall e r)) (𝓝[>] 0) (𝓝 0) := by
  have hd := ae_density_ratio nu A hA
  have he : ∃ e ∈ Aᶜ, e ∉ A →
      Tendsto (fun r => nu (A ∩ closedBall e r) / nu (closedBall e r)) (𝓝[>] 0) (𝓝 0) :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hcompl (hd.filter_mono ae_restrict_le)
  obtain ⟨e, he, hd⟩ := he
  exact ⟨e, he, hd he⟩

variable [Nontrivial E] (mu : Measure E) [mu.IsAddHaarMeasure]

theorem Ζpl (A : Set (Sphere E)) (hA : MeasurableSet A)
    (hp : area mu A < 1) :
    ∃ e : Sphere E, e ∉ A ∧
      Tendsto (fun r => probability mu (A ∩ closedBall e r) / probability mu (closedBall e r))
        (𝓝[>] 0) (𝓝 0) := by
  apply exists_density_zero (probability mu) A hA
  intro hz
  have h := measure_add_measure_compl hA (μ := probability mu)
  rw [hz, add_zero, probability_univ] at h
  have ha : area mu A = 1 := by simp [area, measureReal_def, h]
  linarith

end ShadowVerification.SphericalDensity

end

section

open Set MeasureTheory
namespace ShadowVerification.Antipodal
open Spherical

variable {E : Type*} [NormedAddCommGroup E]

noncomputable def antipode (x : Sphere E) : Sphere E :=
  ⟨-x, by simpa only [mem_sphere_zero_iff_norm, norm_neg] using x.property⟩

theorem Ζim (x : Sphere E) : (antipode x : E) = -(x : E) := rfl

theorem Ζu (x : Sphere E) : antipode (antipode x) = x := by
  apply Subtype.ext
  exact neg_neg (x : E)

theorem Ζcb : Continuous (antipode (E := E)) :=
  Continuous.subtype_mk continuous_subtype_val.neg _

noncomputable def Ζdt : Sphere E ≃ₜ Sphere E where
  toFun := antipode
  invFun := antipode
  left_inv := Ζu
  right_inv := Ζu
  continuous_toFun := Ζcb
  continuous_invFun := Ζcb

def Ζg (A : Set (Sphere E)) : Prop := ∀ x ∈ A, antipode x ∈ A

def symmetrize (A : Set (Sphere E)) : Set (Sphere E) := A ∪ antipode '' A

theorem subset_symmetrize (A : Set (Sphere E)) : A ⊆ symmetrize A := subset_union_left

theorem Ζax (A : Set (Sphere E)) : Ζg (symmetrize A) := by
  rintro x (hx | ⟨y, hy, rfl⟩)
  · exact Or.inr ⟨x, hx, rfl⟩
  · exact Or.inl (by simpa only [Ζu] using hy)

variable [InnerProductSpace ℝ E]

theorem action_antipode (T : E ≃L[ℝ] E) (x : Sphere E) :
    action T (antipode x) = antipode (action T x) := by
  apply Subtype.ext
  change NormedSpace.normalize (T (-(x : E))) = -NormedSpace.normalize (T x)
  rw [map_neg, NormedSpace.normalize_neg]

theorem Ζfx (T : E ≃L[ℝ] E) (A : Set (Sphere E))
    (hA : Ζg A) : Ζg (action T '' A) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨antipode x, hA x hx, action_antipode T x⟩


theorem Ζja (A B : Set (Sphere E)) (hAB : Avoids A B) :
    Avoids A (symmetrize B) := by
  rintro x hx y (hy | ⟨z, hz, rfl⟩)
  · exact hAB x hx y hy
  · change inner ℝ (x : E) (-(z : E)) ≠ 0
    rw [inner_neg_right, neg_ne_zero]
    exact hAB x hx z hz

theorem Ζjn (A : Set (Sphere E)) : shadow (symmetrize A) = shadow A := by
  ext y
  constructor
  · rintro ⟨x, hx | ⟨z, hz, rfl⟩, hxy⟩
    · exact ⟨x, hx, hxy⟩
    · refine ⟨z, hz, ?_⟩
      change inner ℝ (-(z : E)) (y : E) = 0 at hxy
      simpa only [inner_neg_left, neg_eq_zero] using hxy
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, Or.inl hx, hxy⟩

variable [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] in
theorem Ζbn (A : Set (Sphere E)) (hA : MeasurableSet A) :
    MeasurableSet (symmetrize A) := by
  apply hA.union
  exact Ζdt.measurableEmbedding.measurableSet_image.mpr hA

end ShadowVerification.Antipodal

end

section

open Set MeasureTheory
namespace ShadowVerification.Profile
open Spherical Antipodal
open _root_.ShadowVerification.Dual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

def Ζlp (p : ℝ) : Set ℝ :=
  {q | ∃ A : Set (Sphere E), MeasurableSet A ∧ Ζg A ∧
    area mu A = p ∧ area mu (shadow A) = q}

noncomputable def profile (p : ℝ) : ℝ := sInf (Ζlp mu p)

structure Ζac (p : ℝ) (A : Set (Sphere E)) : Prop where
  measurable : MeasurableSet A
  antipodal : Ζg A
  mass : area mu A = p
  minimal : area mu (shadow A) = profile mu p

structure Ζx (p : ℝ) (A B : Set (Sphere E)) : Prop where
  measurable_left : MeasurableSet A
  measurable_right : MeasurableSet B
  antipodal_left : Ζg A
  antipodal_right : Ζg B
  mass_left : area mu A = p
  avoids : Avoids A B
  mass_right : area mu B = 1 - profile mu p

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [mu.IsAddHaarMeasure] in
theorem Ζkz (p : ℝ) : BddBelow (Ζlp mu p) := by
  refine ⟨0, ?_⟩
  rintro q ⟨A, _, _, _, rfl⟩
  exact Ζcq mu (shadow A)

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [mu.IsAddHaarMeasure] in
theorem shadow_mem_values (A : Set (Sphere E)) (hA : MeasurableSet A) (hanti : Ζg A) :
    area mu (shadow A) ∈ Ζlp mu (area mu A) :=
  ⟨A, hA, hanti, rfl, rfl⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [mu.IsAddHaarMeasure] in
theorem Ζbk (A : Set (Sphere E)) (hA : MeasurableSet A) (hanti : Ζg A) :
    profile mu (area mu A) ≤ area mu (shadow A) :=
  csInf_le (Ζkz mu _) (shadow_mem_values mu A hA hanti)

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [mu.IsAddHaarMeasure] in
theorem Ζgj (A : Set (Sphere E))
    (hA : MeasurableSet A) (hanti : Ζg A) : 0 ≤ profile mu (area mu A) := by
  apply le_csInf ⟨_, shadow_mem_values mu A hA hanti⟩
  rintro q ⟨D, _, _, _, rfl⟩
  exact Ζcq mu (shadow D)

theorem Ζnm (A : Set (Sphere E))
    (hA : MeasurableSet A) (hanti : Ζg A) : profile mu (area mu A) ≤ 1 :=
  (Ζbk mu A hA hanti).trans (Ζcr mu (shadow A))

theorem Ζgk (A B : Set (Sphere E)) (hB : MeasurableSet B) (hAB : Avoids A B) :
    area mu B + area mu (shadow A) ≤ 1 := by
  have hsub : shadow A ⊆ Bᶜ := by
    rintro y ⟨x, hx, hxy⟩ hy
    exact hAB x hx y hy hxy
  have hh : area mu (shadow A) ≤ area mu Bᶜ := measureReal_mono hsub
  have hc : area mu Bᶜ = 1 - area mu B := by
    unfold area
    rw [measureReal_compl hB, probReal_univ]
  rw [hc] at hh
  linarith

theorem Ζfy (A B : Set (Sphere E))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hanti : Ζg A) (hAB : Avoids A B) :
    area mu B + profile mu (area mu A) ≤ 1 := by
  have hh := Ζgk mu A B hB hAB
  have hf := Ζbk mu A hA hanti
  linarith

theorem Ζpm (A B : Set (Sphere E))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hanti : Ζg A) (hAB : Avoids A B)
    (T : E ≃L[ℝ] E) :
    Ζd mu B (dualEquiv T) + profile mu (Ζd mu A T) ≤ 1 :=
  Ζfy mu _ _ (Ζn T A hA)
    (Ζn (dualEquiv T) B hB) (Ζfx T A hanti)
    (Ζod T A B hAB)

noncomputable def Ζfl (A : Set (Sphere E)) : Set (Sphere E) :=
  (toMeasurable (probability mu) (shadow A))ᶜ

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [mu.IsAddHaarMeasure] in
theorem avoidanceCore_measurable (A : Set (Sphere E)) : MeasurableSet (Ζfl mu A) :=
  (measurableSet_toMeasurable _ _).compl

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [mu.IsAddHaarMeasure] in
theorem avoids_avoidanceCore (A : Set (Sphere E)) : Avoids A (Ζfl mu A) := by
  intro x hx y hy hxy
  exact hy (subset_toMeasurable (probability mu) (shadow A) ⟨x, hx, hxy⟩)

theorem avoidanceCore_area (A : Set (Sphere E)) :
    area mu (Ζfl mu A) = 1 - area mu (shadow A) := by
  unfold Ζfl area
  rw [measureReal_compl (measurableSet_toMeasurable _ _), probReal_univ]
  simp only [measureReal_def, measure_toMeasurable]

noncomputable def Ζao (A : Set (Sphere E)) : Set (Sphere E) :=
  symmetrize (Ζfl mu A)

omit [FiniteDimensional ℝ E] [Nontrivial E] [mu.IsAddHaarMeasure] in
theorem Ζav (A : Set (Sphere E)) : MeasurableSet (Ζao mu A) :=
  Ζbn _ (avoidanceCore_measurable mu A)

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [mu.IsAddHaarMeasure] in
theorem Ζeh (A : Set (Sphere E)) : Ζg (Ζao mu A) :=
  Ζax _

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [mu.IsAddHaarMeasure] in
theorem Ζcd (A : Set (Sphere E)) : Avoids A (Ζao mu A) :=
  Ζja _ _ (avoids_avoidanceCore mu A)

theorem Ζcw (A : Set (Sphere E)) :
    area mu (Ζao mu A) = 1 - area mu (shadow A) := by
  have hlo : area mu (Ζfl mu A) ≤ area mu (Ζao mu A) :=
    measureReal_mono (subset_symmetrize _)
  rw [avoidanceCore_area mu A] at hlo
  have hhi := Ζgk mu A _ (Ζav mu A)
    (Ζcd mu A)
  linarith

theorem Ζin (p : ℝ) (A : Set (Sphere E)) (hA : Ζac mu p A) :
    Ζx mu p A (Ζao mu A) where
  measurable_left := hA.measurable
  measurable_right := Ζav mu A
  antipodal_left := hA.antipodal
  antipodal_right := Ζeh mu A
  mass_left := hA.mass
  avoids := Ζcd mu A
  mass_right := by rw [Ζcw mu A, hA.minimal]

theorem optimizer_of_optimalPair (p : ℝ) (A B : Set (Sphere E)) (h : Ζx mu p A B) :
    Ζac mu p A := by
  refine ⟨h.measurable_left, h.antipodal_left, h.mass_left, ?_⟩
  have hlo := Ζbk mu A h.measurable_left h.antipodal_left
  rw [h.mass_left] at hlo
  have hhi := Ζgk mu A B h.measurable_right h.avoids
  rw [h.mass_right] at hhi
  linarith

end ShadowVerification.Profile

end

section

open Set Filter
open scoped Topology BigOperators

namespace ShadowVerification.Elliptic

theorem second_deriv_nonpos_at_max {f : ℝ → ℝ} {x : ℝ}
    (hc : ContinuousAt f x) (hm : IsLocalMax f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra! h
  have hmin := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hm, hmin] with y hy hy'
    exact le_antisymm hy hy'
  have hz := heq.deriv.deriv_eq
  simp only [deriv_const', deriv_const] at hz
  linarith

variable {E ι : Type*} [NormedAddCommGroup E] [Fintype ι]

section Normed
variable [NormedSpace ℝ E]

noncomputable def firstLine (u : E → ℝ) (x v : E) : ℝ :=
  deriv (fun t : ℝ => u (x + t • v)) 0

noncomputable def Ζdk (u : E → ℝ) (x v : E) : ℝ :=
  deriv (deriv (fun t : ℝ => u (x + t • v))) 0

noncomputable def Ζas (V : ι → E → E) (b : E → E) (u : E → ℝ) (x : E) : ℝ :=
  (∑ i, Ζdk u x (V i x)) + firstLine u x (b x)

theorem Ζgl {u : E → ℝ} {x : E} (hm : IsLocalMax u x) (v : E) :
    firstLine u x v = 0 := by
  have h : IsLocalMax (fun t : ℝ => u (x + t • v)) 0 := by
    have hm' : IsLocalMax u (x + (0 : ℝ) • v) := by simpa using hm
    simpa only [Function.comp_def, zero_smul, add_zero] using
      (hm'.comp_continuous (g := fun t : ℝ => x + t • v) (b := 0) (by fun_prop))
  exact h.deriv_eq_zero

theorem Ζio {u : E → ℝ} {x : E}
    (hc : ContinuousAt u x) (hm : IsLocalMax u x) (v : E) :
    Ζdk u x v ≤ 0 := by
  have h : IsLocalMax (fun t : ℝ => u (x + t • v)) 0 := by
    have hm' : IsLocalMax u (x + (0 : ℝ) • v) := by simpa using hm
    simpa only [Function.comp_def, zero_smul, add_zero] using
      (hm'.comp_continuous (g := fun t : ℝ => x + t • v) (b := 0) (by fun_prop))
  apply second_deriv_nonpos_at_max _ h
  have hc' : ContinuousAt u (x + (0 : ℝ) • v) := by simpa using hc
  exact hc'.comp (f := fun t : ℝ => x + t • v) (by fun_prop)

theorem Ζla (V : ι → E → E) (b : E → E)
    {u : E → ℝ} {x : E} (hc : ContinuousAt u x) (hm : IsLocalMax u x) :
    Ζas V b u x ≤ 0 := by
  unfold Ζas
  rw [Ζgl hm, add_zero]
  exact Finset.sum_nonpos (fun i _ => Ζio hc hm (V i x))

theorem strict_weak_maximum (V : ι → E → E) (b : E → E)
    (u : E → ℝ) (K : Set E) (hK : IsCompact K) (hc : ContinuousOn u K)
    (hboundary : ∀ x ∈ K \ interior K, u x ≤ 0)
    (hP : ∀ x ∈ interior K, 0 < Ζas V b u x) :
    ∀ x ∈ K, u x ≤ 0 := by
  intro x hx
  by_contra! hpos
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hc
  have hzp : 0 < u z := lt_of_lt_of_le hpos (hmax hx)
  have hzi : z ∈ interior K := by
    by_contra hn
    exact (not_lt_of_ge (hboundary z ⟨hz, hn⟩)) hzp
  have hKn : K ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hzi
  have hzmax : IsLocalMax u z := hmax.isLocalMax hKn
  have hzc : ContinuousAt u z := (hc z hz).continuousAt hKn
  exact (not_lt_of_ge (Ζla V b hzc hzmax)) (hP z hzi)

theorem Ζfz (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (a + b * s + c * s ^ 2))
      ((b + 2 * c * t) * Real.exp (a + b * t + c * t ^ 2)) t := by
  have h := (((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)).add
    (((hasDerivAt_id t).pow 2).const_mul c)).exp
  convert h using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  · rfl
  · simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    ring

theorem exp_quadratic_second_deriv (a b c : ℝ) :
    deriv (deriv (fun s : ℝ => Real.exp (a + b * s + c * s ^ 2))) 0 =
      (b ^ 2 + 2 * c) * Real.exp a := by
  have hfirst : deriv (fun s : ℝ => Real.exp (a + b * s + c * s ^ 2)) =
      fun t => (b + 2 * c * t) * Real.exp (a + b * t + c * t ^ 2) :=
    funext (fun t => (Ζfz a b c t).deriv)
  rw [hfirst]
  have h := ((hasDerivAt_const 0 b).add ((hasDerivAt_id 0).const_mul (2 * c))).mul
    (Ζfz a b c 0)
  calc
    _ = (0 + 2 * c * 1) * Real.exp (a + b * 0 + c * 0 ^ 2) +
        (b + 2 * c * 0) * ((b + 2 * c * 0) * Real.exp (a + b * 0 + c * 0 ^ 2)) := h.deriv
    _ = _ := by simp; ring

theorem second_deriv_add {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun t => f t + g t)) x = deriv (deriv f) x + deriv (deriv g) x := by
  have heq : deriv (fun t => f t + g t) =ᶠ[𝓝 x] fun t => deriv f t + deriv g t := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hy hy'
    exact deriv_add (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num))
  rw [heq.deriv_eq]
  exact deriv_add ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
    ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))

theorem frameOp_add (V : ι → E → E) (b : E → E) (u w : E → ℝ) (x : E)
    (hu : ∀ v : E, ContDiffAt ℝ 2 (fun t : ℝ => u (x + t • v)) 0)
    (hw : ∀ v : E, ContDiffAt ℝ 2 (fun t : ℝ => w (x + t • v)) 0) :
    Ζas V b (fun y => u y + w y) x = Ζas V b u x + Ζas V b w x := by
  unfold Ζas Ζdk firstLine
  simp_rw [second_deriv_add (hu _) (hw _)]
  have hd : deriv (fun t : ℝ => u (x + t • b x) + w (x + t • b x)) 0 =
      deriv (fun t : ℝ => u (x + t • b x)) 0 + deriv (fun t : ℝ => w (x + t • b x)) 0 :=
    deriv_add ((hu (b x)).differentiableAt (by norm_num))
      ((hw (b x)).differentiableAt (by norm_num))
  rw [hd, Finset.sum_add_distrib]
  ring

theorem frameOp_const_mul (V : ι → E → E) (b : E → E) (u : E → ℝ) (x : E) (c : ℝ) :
    Ζas V b (fun y => c * u y) x = c * Ζas V b u x := by
  simp only [Ζas, Ζdk, firstLine, deriv_const_mul_field', deriv_const_mul_field,
    Finset.mul_sum, mul_add]

theorem frameOp_sub_const (V : ι → E → E) (b : E → E) (u : E → ℝ) (x : E) (c : ℝ) :
    Ζas V b (fun y => u y - c) x = Ζas V b u x := by
  simp only [Ζas, Ζdk, firstLine, sub_eq_add_neg, deriv_add_const', deriv_add_const]

end Normed

section Inner
variable [InnerProductSpace ℝ E]

noncomputable def gaussian (a : ℝ) (y x : E) : ℝ := Real.exp (-a * ‖x - y‖ ^ 2)

theorem Ζkr (a : ℝ) (y x v : E) :
    (fun t : ℝ => gaussian a y (x + t • v)) =
      fun t => Real.exp ((-a * ‖x - y‖ ^ 2) +
        (-2 * a * inner ℝ (x - y) v) * t + (-a * ‖v‖ ^ 2) * t ^ 2) := by
  funext t
  unfold gaussian
  congr 1
  rw [show x + t • v - y = (x - y) + t • v by abel,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
  rw [mul_pow, sq_abs]
  ring

theorem Ζlq (a : ℝ) (y x v : E) :
    ContDiffAt ℝ 2 (fun t : ℝ => gaussian a y (x + t • v)) 0 := by
  rw [Ζkr]
  fun_prop

theorem Ζoh (a : ℝ) (y x v : E) :
    firstLine (gaussian a y) x v =
      (-2 * a * inner ℝ (x - y) v) * gaussian a y x := by
  unfold firstLine
  rw [Ζkr]
  simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, gaussian] using
    (Ζfz (-a * ‖x - y‖ ^ 2)
      (-2 * a * inner ℝ (x - y) v) (-a * ‖v‖ ^ 2) 0).deriv

theorem gaussian_secondLine (a : ℝ) (y x v : E) :
    Ζdk (gaussian a y) x v =
      (4 * a ^ 2 * (inner ℝ (x - y) v) ^ 2 - 2 * a * ‖v‖ ^ 2) * gaussian a y x := by
  unfold Ζdk
  rw [Ζkr, exp_quadratic_second_deriv]
  unfold gaussian
  ring

theorem gaussian_frameOp (V : ι → E → E) (b : E → E) (a : ℝ) (y x : E) :
    Ζas V b (gaussian a y) x = gaussian a y x *
      (4 * a ^ 2 * (∑ i, (inner ℝ (x - y) (V i x)) ^ 2) -
        2 * a * (∑ i, ‖V i x‖ ^ 2) - 2 * a * inner ℝ (x - y) (b x)) := by
  simp only [Ζas, gaussian_secondLine, Ζoh,
    ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem gaussian_frameOp_pos (V : ι → E → E) (b : E → E)
    (a lam K r : ℝ) (y x : E) (ha : 0 < a) (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    (hd : r ≤ ‖x - y‖)
    (hell : lam * ‖x - y‖ ^ 2 ≤ ∑ i, (inner ℝ (x - y) (V i x)) ^ 2)
    (hbound : (∑ i, ‖V i x‖ ^ 2) + inner ℝ (x - y) (b x) ≤ K)
    (hchoice : K < 2 * a * lam * r ^ 2) :
    0 < Ζas V b (gaussian a y) x := by
  rw [gaussian_frameOp]
  apply mul_pos (Real.exp_pos _)
  have hs : lam * r ^ 2 ≤ ∑ i, (inner ℝ (x - y) (V i x)) ^ 2 := by
    have hsq : r ^ 2 ≤ ‖x - y‖ ^ 2 := sq_le_sq₀ hr (norm_nonneg _) |>.mpr hd
    exact (mul_le_mul_of_nonneg_left hsq hlam).trans hell
  have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * a)
  have hpos : 0 < 2 * a *
      (2 * a * (∑ i, (inner ℝ (x - y) (V i x)) ^ 2) -
        ((∑ i, ‖V i x‖ ^ 2) + inner ℝ (x - y) (b x))) := by
    apply mul_pos (by positivity)
    nlinarith
  nlinarith

theorem no_tangent_ball_contact [ProperSpace E]
    (V : ι → E → E) (b : E → E) (u : E → ℝ) (M a r : ℝ) (y z : E)
    (hr : 0 < r) (ha : 0 < a) (hz : ‖z - y‖ = r)
    (hc : Continuous u) (huz : u z = M) (hm : IsLocalMax u z)
    (hupper : ∀ x, ‖x - y‖ ≤ r → u x ≤ M)
    (hstrict : ∀ x, ‖x - y‖ < r → u x < M)
    (hsmooth : ∀ x, r / 2 ≤ ‖x - y‖ → ‖x - y‖ ≤ r →
      ∀ v : E, ContDiffAt ℝ 2 (fun t : ℝ => u (x + t • v)) 0)
    (hsub : ∀ x, r / 2 ≤ ‖x - y‖ → ‖x - y‖ ≤ r → 0 ≤ Ζas V b u x)
    (hgauss : ∀ x, r / 2 ≤ ‖x - y‖ → ‖x - y‖ ≤ r →
      0 < Ζas V b (gaussian a y) x) : False := by
  classical
  let K : Set E := {x | r / 2 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ r}
  have hK : IsCompact K := by
    apply (isCompact_closedBall y r).of_isClosed_subset
    · change IsClosed {x : E | r / 2 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ r}
      exact (isClosed_le continuous_const (show Continuous (fun x : E => ‖x - y‖) by fun_prop)).inter
        (isClosed_le (show Continuous (fun x : E => ‖x - y‖) by fun_prop) continuous_const)
    · intro x hx
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx.2
  obtain ⟨m, hmBall, hmMax⟩ := (isCompact_closedBall y (r / 2)).exists_isMaxOn
    (show (Metric.closedBall y (r / 2)).Nonempty from ⟨y, by simp; positivity⟩)
    hc.continuousOn
  have hmd : ‖m - y‖ ≤ r / 2 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hmBall
  have hmM : u m < M := hstrict m (by linarith)
  let ε := M - u m
  have hε : 0 < ε := sub_pos.mpr hmM
  let γ := Real.exp (-a * r ^ 2)
  let vfun : E → ℝ := fun x => (u x - M) + ε * (gaussian a y x - γ)
  have hvc : Continuous vfun := by
    dsimp [vfun, gaussian]
    fun_prop
  have hvbound : ∀ x ∈ K, vfun x ≤ 0 := by
    apply strict_weak_maximum V b vfun K hK hvc.continuousOn
    · intro x hx
      have hdx : r / 2 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ r := hx.1
      by_cases htop : ‖x - y‖ = r
      · have huM := hupper x hdx.2
        simpa [vfun, gaussian, γ, htop] using sub_nonpos.mpr huM
      · have hbot : ‖x - y‖ = r / 2 := by
          by_contra hn
          have hi : x ∈ {w : E | r / 2 < ‖w - y‖ ∧ ‖w - y‖ < r} := by
            exact ⟨lt_of_le_of_ne hdx.1 (Ne.symm hn), lt_of_le_of_ne hdx.2 htop⟩
          have hop : IsOpen {w : E | r / 2 < ‖w - y‖ ∧ ‖w - y‖ < r} :=
            (isOpen_lt continuous_const (show Continuous (fun w : E => ‖w - y‖) by fun_prop)).inter
              (isOpen_lt (show Continuous (fun w : E => ‖w - y‖) by fun_prop) continuous_const)
          have hKi : K ∈ 𝓝 x := Filter.mem_of_superset (hop.mem_nhds hi)
            (fun w hw => ⟨hw.1.le, hw.2.le⟩)
          exact hx.2 (mem_interior_iff_mem_nhds.mpr hKi)
        have hum : u x ≤ u m := hmMax (by simp [Metric.mem_closedBall, dist_eq_norm, hbot])
        have hg1 : gaussian a y x ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
        have hw1 : gaussian a y x - γ ≤ 1 := by
          have hγ : 0 < γ := Real.exp_pos _
          linarith
        have hprod := mul_le_mul_of_nonneg_left hw1 hε.le
        dsimp [vfun, ε] at *
        nlinarith
    · intro x hxi
      have hx : x ∈ K := interior_subset hxi
      have hlin : Ζas V b vfun x =
          Ζas V b u x + ε * Ζas V b (gaussian a y) x := by
        dsimp [vfun]
        rw [frameOp_add V b (fun w => u w - M) (fun w => ε * (gaussian a y w - γ)) x
          (fun w => (hsmooth x hx.1 hx.2 w).sub contDiffAt_const)
          (fun w => contDiffAt_const.mul ((Ζlq a y x w).sub contDiffAt_const))]
        rw [frameOp_sub_const, frameOp_const_mul, frameOp_sub_const]
      rw [hlin]
      exact add_pos_of_nonneg_of_pos (hsub x hx.1 hx.2) (mul_pos hε (hgauss x hx.1 hx.2))
  let q : E := -(z - y)
  have hzlow : r / 2 ≤ ‖z - y‖ := by rw [hz]; linarith
  have hv0 : vfun z = 0 := by simp [vfun, huz, gaussian, hz, γ]
  have hdv : firstLine vfun z q = ε * (2 * a * r ^ 2 * γ) := by
    unfold firstLine vfun
    have hd : deriv (fun t : ℝ => (u (z + t • q) - M) +
        ε * (gaussian a y (z + t • q) - γ)) 0 =
        deriv (fun t : ℝ => u (z + t • q) - M) 0 +
        deriv (fun t : ℝ => ε * (gaussian a y (z + t • q) - γ)) 0 :=
      deriv_add ((hsmooth z hzlow hz.le q).sub contDiffAt_const |>.differentiableAt (by norm_num))
        ((contDiffAt_const.mul ((Ζlq a y z q).sub contDiffAt_const)).differentiableAt (by norm_num))
    rw [hd, deriv_sub_const, deriv_const_mul_field, deriv_sub_const]
    change firstLine u z q + ε * firstLine (gaussian a y) z q = _
    rw [Ζgl hm, Ζoh]
    simp only [q, inner_neg_right, real_inner_self_eq_norm_sq, hz, gaussian, γ]
    ring
  have hdpos : 0 < deriv (fun t : ℝ => vfun (z + t • q)) 0 := by
    change 0 < firstLine vfun z q
    rw [hdv]
    exact mul_pos hε (mul_pos (mul_pos (mul_pos (by norm_num) ha) (sq_pos_of_pos hr)) (Real.exp_pos _))
  have hv00 : (fun t : ℝ => vfun (z + t • q)) 0 = 0 := by simpa using hv0
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos hdpos hv00
  have hex : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧ t < 1 / 2 ∧ 0 < vfun (z + t • q) := by
    filter_upwards [nhdsWithin_le_nhds hsign, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht ht0 ht1
    refine ⟨ht0, ht1, ?_⟩
    have ht0' : 0 < t := ht0
    simp only [sub_zero, sign_pos ht0'] at ht
    exact sign_eq_one_iff.mp ht
  obtain ⟨t, ht0, ht1, htp⟩ := hex.exists
  have hnorm : ‖z + t • q - y‖ = (1 - t) * r := by
    rw [show z + t • q - y = (1 - t) • (z - y) by dsimp [q]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hz]
  have htK : z + t • q ∈ K := by
    change r / 2 ≤ ‖z + t • q - y‖ ∧ ‖z + t • q - y‖ ≤ r
    rw [hnorm]
    constructor <;> nlinarith
  exact (not_lt_of_ge (hvbound _ htK)) htp

theorem local_strong_maximum [ProperSpace E]
    (V : ι → E → E) (b : E → E) (u : E → ℝ) (x₀ : E)
    (R lam C B : ℝ) (_hR : 0 < R) (hlam : 0 < lam)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hc : Continuous u)
    (hmax : ∀ x, ‖x - x₀‖ < R → u x ≤ u x₀)
    (hsmooth : ∀ x, ‖x - x₀‖ < R → ∀ v : E,
      ContDiffAt ℝ 2 (fun t : ℝ => u (x + t • v)) 0)
    (hsub : ∀ x, ‖x - x₀‖ < R → 0 ≤ Ζas V b u x)
    (hell : ∀ x, ‖x - x₀‖ < R → ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ ∑ i, (inner ℝ v (V i x)) ^ 2)
    (htrace : ∀ x, ‖x - x₀‖ < R → (∑ i, ‖V i x‖ ^ 2) ≤ C)
    (hdrift : ∀ x, ‖x - x₀‖ < R → ‖b x‖ ≤ B) :
    ∀ y, ‖y - x₀‖ < R / 4 → u y = u x₀ := by
  intro y hy
  by_contra hne
  let S : Set E := {x | u x = u x₀}
  have hS : IsClosed S := isClosed_eq hc continuous_const
  obtain ⟨z, hzS, hzdist⟩ := hS.exists_infDist_eq_dist ⟨x₀, rfl⟩ y
  let r := ‖z - y‖
  have hr : 0 < r := by
    apply norm_pos_iff.mpr
    intro heq
    have hzy : z = y := sub_eq_zero.mp heq
    exact hne (hzy ▸ hzS)
  have hrad : r ≤ ‖y - x₀‖ := by
    have hh := Metric.infDist_le_dist_of_mem (x := y) (show x₀ ∈ S from rfl)
    rw [hzdist] at hh
    simpa only [dist_eq_norm, norm_sub_rev, r] using hh
  have hinside : ∀ x, ‖x - y‖ ≤ r → ‖x - x₀‖ < R := by
    intro x hx
    have htri := norm_add_le (x - y) (y - x₀)
    rw [sub_add_sub_cancel] at htri
    linarith
  have hzR : ‖z - x₀‖ < R := hinside z le_rfl
  have hupper : ∀ x, ‖x - y‖ ≤ r → u x ≤ u x₀ :=
    fun x hx => hmax x (hinside x hx)
  have hstrict : ∀ x, ‖x - y‖ < r → u x < u x₀ := by
    intro x hx
    apply lt_of_le_of_ne (hupper x hx.le)
    intro heq
    have hh := Metric.infDist_le_dist_of_mem (x := y) (show x ∈ S from heq)
    rw [hzdist, dist_eq_norm, dist_eq_norm, norm_sub_rev y z, norm_sub_rev y x] at hh
    exact (not_le_of_gt hx) hh
  have hlocal : IsLocalMax u z := by
    have hopen : IsOpen {x : E | ‖x - x₀‖ < R} :=
      isOpen_lt (show Continuous (fun x : E => ‖x - x₀‖) by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hzR] with x hx
    change u x ≤ u z
    rw [show u z = u x₀ from hzS]
    exact hmax x hx
  let K := C + B * r
  have hK : 0 ≤ K := add_nonneg hC (mul_nonneg hB hr.le)
  let a := (K + 1) / (2 * lam * (r / 2) ^ 2)
  have hden : 0 < 2 * lam * (r / 2) ^ 2 := by positivity
  have ha : 0 < a := div_pos (by linarith) hden
  have hchoice : K < 2 * a * lam * (r / 2) ^ 2 := by
    have heq : 2 * a * lam * (r / 2) ^ 2 = K + 1 := by
      dsimp [a]
      field_simp
    rw [heq]
    linarith
  apply no_tangent_ball_contact V b u (u x₀) a r y z hr ha rfl hc hzS hlocal
    hupper hstrict
  · intro x _ hx v
    exact hsmooth x (hinside x hx) v
  · intro x _ hx
    exact hsub x (hinside x hx)
  · intro x hxlow hx
    apply gaussian_frameOp_pos V b a lam K (r / 2) y x ha hlam.le
      (by positivity) hxlow (hell x (hinside x hx) (x - y)) _ hchoice
    have hi : inner ℝ (x - y) (b x) ≤ r * B := by
      apply (real_inner_le_norm _ _).trans
      exact mul_le_mul hx (hdrift x (hinside x hx)) (norm_nonneg _) hr.le
    have ht := htrace x (hinside x hx)
    dsimp [K]
    nlinarith

end Inner

end ShadowVerification.Elliptic

end

section

open Filter
open scoped Topology BigOperators

namespace ShadowVerification.Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem second_deriv_comp (u : E → ℝ) (γ v : ℝ → E) (t : ℝ) (a : E)
    (hu : ContDiffAt ℝ 2 u (γ t))
    (hγ : ∀ s, HasDerivAt γ (v s) s) (hv : HasDerivAt v a t) :
    deriv (deriv (fun s => u (γ s))) t =
      (fderiv ℝ (fderiv ℝ u) (γ t) (v t)) (v t) +
        fderiv ℝ u (γ t) a := by
  have hnear : ∀ᶠ y in 𝓝 (γ t), DifferentiableAt ℝ u y := by
    filter_upwards [hu.eventually (by norm_num)] with y hy
    exact hy.differentiableAt (by norm_num)
  have heq : deriv (fun s => u (γ s)) =ᶠ[𝓝 t]
      fun s => fderiv ℝ u (γ s) (v s) := by
    filter_upwards [(hγ t).continuousAt.tendsto.eventually hnear] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt s (hγ s)).deriv
  rw [heq.deriv_eq]
  have hDu : DifferentiableAt ℝ (fderiv ℝ u) (γ t) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact ((hDu.hasFDerivAt.comp_hasDerivAt t (hγ t)).clm_apply hv).deriv

theorem Ζaa (u : E → ℝ) (x v : E)
    (hu : DifferentiableAt ℝ u x) :
    Elliptic.firstLine u x v = fderiv ℝ u x v := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact (hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).deriv

theorem Ζcx (u : E → ℝ) (x v : E)
    (hu : ContDiffAt ℝ 2 u x) :
    Elliptic.Ζdk u x v = (fderiv ℝ (fderiv ℝ u) x v) v := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := by
    intro t
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  simpa [Elliptic.Ζdk] using
    second_deriv_comp u (fun s : ℝ => x + s • v) (fun _ => v) 0 0
      (by simpa using hu) hline (hasDerivAt_const 0 v)

end ShadowVerification.Curves

namespace ShadowVerification.Curves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem Ζev (u : E → ℝ) (H : E →L[ℝ] E) (x : E)
    (hu : DifferentiableAt ℝ u x) :
    deriv (fun t => u (Projective.flow H x t)) 0 =
      Elliptic.firstLine u x (H x) := by
  rw [Ζaa u x (H x) hu]
  simpa only [Projective.Ζdc, Function.comp_def] using
    (hu.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (Projective.Ζcf H x 0) (Projective.Ζdc H x).symm).deriv

theorem flow_second_deriv (u : E → ℝ) (H : E →L[ℝ] E) (x : E)
    (hu : ContDiffAt ℝ 2 u x) :
    deriv (deriv (fun t => u (Projective.flow H x t))) 0 =
      Elliptic.Ζdk u x (H x) + Elliptic.firstLine u x (H (H x)) := by
  rw [Ζcx u x (H x) hu,
    Ζaa u x (H (H x)) (hu.differentiableAt (by norm_num))]
  simpa only [Projective.Ζdc] using
    second_deriv_comp u (Projective.flow H x) (Projective.flow H (H x)) 0
      (H (H x)) (by simpa only [Projective.Ζdc] using hu)
      (Projective.Ζcf H x)
      (by simpa only [Projective.Ζdc] using Projective.Ζcf H (H x) 0)

theorem Ζoi (u : E → ℝ) (H K : E →L[ℝ] E) (x : E)
    (hu : ContDiffAt ℝ 2 u x) :
    (deriv (deriv (fun t => u (Projective.flow (H + K) x t))) 0 -
      deriv (deriv (fun t => u (Projective.flow H x t))) 0 -
      deriv (deriv (fun t => u (Projective.flow K x t))) 0) / 2 =
      ((fderiv ℝ (fderiv ℝ u) x (H x)) (K x) +
        (fderiv ℝ (fderiv ℝ u) x (K x)) (H x)) / 2 +
      fderiv ℝ u x ((1 / 2 : ℝ) • (H (K x) + K (H x))) := by
  simp_rw [flow_second_deriv u _ x hu, Ζcx u x _ hu,
    Ζaa u x _ (hu.differentiableAt (by norm_num))]
  simp only [add_apply, map_add, map_smul, smul_eq_mul]
  ring



end ShadowVerification.Curves

end

section

open Filter
open scoped Topology
namespace ShadowVerification.Contact

noncomputable def support (q p k rho s : ℝ) : ℝ :=
  q + k * (s - p) - (rho / 2) * (s - p) ^ 2

noncomputable def slope (p k rho s : ℝ) : ℝ := k - rho * (s - p)

theorem support_hasDeriv (q p k rho s : ℝ) :
    HasDerivAt (support q p k rho) (slope p k rho s) s := by
  have h := ((hasDerivAt_const s q).add (((hasDerivAt_id s).sub_const p).const_mul k)).sub
    ((((hasDerivAt_id s).sub_const p).pow 2).const_mul (rho / 2))
  have he : (0 + k * 1 - rho / 2 * (↑(2 : ℕ) * (id s - p) ^ (2 - 1) * 1)) =
      slope p k rho s := by
    dsimp [slope]
    ring
  rw [he] at h
  exact h

theorem contact_hasDeriv (q p k rho : ℝ) (a b : ℝ → ℝ) (s da db : ℝ)
    (ha : HasDerivAt a da s) (hb : HasDerivAt b db s) :
    HasDerivAt (fun t => b t + support q p k rho (a t))
      (db + slope p k rho (a s) * da) s :=
  hb.add ((support_hasDeriv q p k rho (a s)).comp s ha)

theorem contact_second_deriv (q p k rho : ℝ) (a b : ℝ → ℝ)
    (ha : ContDiffAt ℝ 2 a 0) (hb : ContDiffAt ℝ 2 b 0) :
    deriv (deriv (fun t => b t + support q p k rho (a t))) 0 =
      deriv (deriv b) 0 + slope p k rho (a 0) * deriv (deriv a) 0 -
        rho * (deriv a 0) ^ 2 := by
  have heq : deriv (fun t => b t + support q p k rho (a t)) =ᶠ[𝓝 0]
      fun t => deriv b t + slope p k rho (a t) * deriv a t := by
    filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num)] with t hat hbt
    exact (contact_hasDeriv q p k rho a b t (deriv a t) (deriv b t)
      (hat.differentiableAt (by norm_num)).hasDerivAt
      (hbt.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [heq.deriv_eq]
  have hda := ((ha.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hdb := ((hb.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hs : HasDerivAt (fun t => slope p k rho (a t)) (-rho * deriv a 0) 0 := by
    have h := (hasDerivAt_const 0 k).sub
      ((((ha.differentiableAt (by norm_num)).hasDerivAt).sub_const p).const_mul rho)
    have he : 0 - rho * deriv a 0 = -rho * deriv a 0 := by ring
    rw [he] at h
    exact h
  have hd := hdb.add (hs.mul hda)
  change deriv (deriv b + (fun t => slope p k rho (a t)) * deriv a) 0 = _
  rw [hd.deriv]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem flow_contDiff (H : E →L[ℝ] E) (x : E) (k : ℕ) :
    ContDiff ℝ k (Projective.flow H x) := by
  have he : ContDiff ℝ k (NormedSpace.exp : (E →L[ℝ] E) → E →L[ℝ] E) :=
    contDiff_iff_contDiffAt.mpr fun L => (NormedSpace.exp_analytic (𝕂 := ℝ) L).contDiffAt
  exact (he.comp (contDiff_id.smul contDiff_const)).clm_apply contDiff_const

theorem Ζdy (u : E → ℝ) (H : E →L[ℝ] E) (x : E)
    (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 2 (fun t => u (Projective.flow H x t)) 0 := by
  have h : ContDiffAt ℝ 2 u (Projective.flow H x 0) := by simpa only [Projective.Ζdc] using hu
  exact h.comp 0 (flow_contDiff H x 2).contDiffAt

end ShadowVerification.Contact

end

section

open Filter
open scoped Topology Asymptotics
namespace ShadowVerification.ProfileSupport

def Ζi (f : ℝ → ℝ) (p k rho : ℝ) : Prop :=
  (fun s => f s - Contact.support (f p) p k rho s) =o[𝓝 p] (fun s => (s - p) ^ 2)

theorem support_at_center (q p k rho : ℝ) : Contact.support q p k rho p = q := by
  simp [Contact.support]

theorem Ζlr (p k rho : ℝ) : Contact.slope p k rho p = k := by
  simp [Contact.slope]

theorem Ζhj (f : ℝ → ℝ) (p k rho : ℝ)
    (h : Ζi f p k rho) (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ s in 𝓝 p, Contact.support (f p) p k (rho + eps) s ≤ f s := by
  have hh := h.def (show 0 < eps / 2 by positivity)
  filter_upwards [hh] with s hs
  have hn := neg_abs_le (f s - Contact.support (f p) p k rho s)
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (s - p))] at hs
  unfold Contact.support at hs hn ⊢
  nlinarith

theorem positive_lower_support (f : ℝ → ℝ) (p k rho : ℝ)
    (h : Ζi f p k rho) :
    ∃ rho₀ > 0, rho < rho₀ ∧
      ∀ᶠ s in 𝓝 p, Contact.support (f p) p k rho₀ s ≤ f s := by
  refine ⟨rho + (|rho| + 1), by linarith [neg_abs_le rho], by linarith [abs_nonneg rho], ?_⟩
  exact Ζhj f p k rho h (|rho| + 1) (by positivity)

end ShadowVerification.ProfileSupport

end

section

open Matrix Set Filter
open scoped BigOperators Topology
namespace ShadowVerification.WeightedFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def factor (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := by
  classical
  exact if h : A.PosSemidef then
    fun k i => Real.sqrt (h.isHermitian.eigenvalues k) *
      (h.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) i k
  else 0

theorem factor_identity (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (i j : ι) :
    A i j = ∑ k, factor A k i * factor A k j := by
  classical
  have hs := congrArg (fun M : Matrix ι ι ℝ => M i j) hA.isHermitian.spectral_theorem
  simp [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply] at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro k _
  simp only [factor, hA, ↓reduceDIte]
  simp only [Matrix.IsHermitian.eigenvectorUnitary_apply]
  have hsq := Real.sq_sqrt (hA.eigenvalues_nonneg k)
  linear_combination -(hA.isHermitian.eigenvectorBasis k) i *
    (hA.isHermitian.eigenvectorBasis k) j * hsq

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def directions (A : Matrix ι ι ℝ) (V : ι → E) (k : ι) : E :=
  ∑ i, factor A k i • V i

theorem Ζjo (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (V : ι → E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (∑ k, B (directions A V k) (directions A V k)) =
      ∑ i, ∑ j, A i j * B (V i) (V j) := by
  have hexp (k : ι) : B (directions A V k) (directions A V k) =
      ∑ i, ∑ j, factor A k i * (factor A k j * B (V i) (V j)) := by
    unfold directions
    rw [map_sum B]
    simp only [_root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hexp]
  calc
    (∑ k, ∑ i, ∑ j, factor A k i * (factor A k j * B (V i) (V j))) =
        ∑ i, ∑ j, ∑ k, factor A k i * (factor A k j * B (V i) (V j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, ← factor_identity A hA]

noncomputable def op (A : E → Matrix ι ι ℝ) (V : ι → E → E)
    (b : E → E) (u : E → ℝ) (x : E) : ℝ :=
  (∑ i, ∑ j, A x i j * (fderiv ℝ (fderiv ℝ u) x (V i x)) (V j x)) +
    fderiv ℝ u x (b x)

theorem op_eq_frameOp (A : E → Matrix ι ι ℝ) (V : ι → E → E)
    (b : E → E) (u : E → ℝ) (x : E) (hA : (A x).PosSemidef)
    (hu : ContDiffAt ℝ 2 u x) :
    op A V b u x = Elliptic.Ζas
      (fun k y => directions (A y) (fun i => V i y) k) b u x := by
  unfold op Elliptic.Ζas
  simp_rw [Curves.Ζcx u x _ hu,
    Curves.Ζaa u x _ (hu.differentiableAt (by norm_num))]
  rw [Ζjo (A x) hA]

end Normed

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem directions_symbol (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (V : ι → E) (v : E) :
    (∑ k, (inner ℝ v (directions A V k)) ^ 2) =
      (fun i => inner ℝ v (V i)) ⬝ᵥ (A *ᵥ (fun i => inner ℝ v (V i))) := by
  have h := Ζjo A hA V ((innerSL ℝ v).smulRight (innerSL ℝ v))
  change (∑ k, inner ℝ v (directions A V k) * inner ℝ v (directions A V k)) =
    ∑ i, ∑ j, A i j * (inner ℝ v (V i) * inner ℝ v (V j)) at h
  simpa only [← pow_two, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_left_comm] using h

theorem directions_trace (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (V : ι → E) :
    (∑ k, ‖directions A V k‖ ^ 2) = ∑ i, ∑ j, A i j * inner ℝ (V i) (V j) := by
  have h := Ζjo A hA V (innerSL ℝ)
  change (∑ k, inner ℝ (directions A V k) (directions A V k)) =
    ∑ i, ∑ j, A i j * inner ℝ (V i) (V j) at h
  simpa only [real_inner_self_eq_norm_sq] using h


end Inner
end ShadowVerification.WeightedFrame

end

section

open Matrix Set Filter
open scoped BigOperators Topology
namespace ShadowVerification.WeightedEllipticity

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def symbol (A : E → Matrix ι ι ℝ) (V : ι → E → E) (x v : E) : ℝ :=
  (fun i => inner ℝ v (V i x)) ⬝ᵥ (A x *ᵥ (fun i => inner ℝ v (V i x)))

theorem symbol_smul (A : E → Matrix ι ι ℝ) (V : ι → E → E) (x v : E) (t : ℝ) :
    symbol A V x (t • v) = t ^ 2 * symbol A V x v := by
  simp only [symbol, dotProduct, Matrix.mulVec, real_inner_smul_left, Finset.mul_sum]
  simp_rw [show ∀ i j, (t * inner ℝ v (V i x)) * (A x i j * (t * inner ℝ v (V j x))) =
    t ^ 2 * (inner ℝ v (V i x) * (A x i j * inner ℝ v (V j x))) by intro i j; ring]

theorem symbol_continuousAt (A : E → Matrix ι ι ℝ) (V : ι → E → E) (x v : E)
    (hA : ∀ i j, ContinuousAt (fun y => A y i j) x)
    (hV : ∀ i, ContinuousAt (V i) x) :
    ContinuousAt (fun z : E × E => symbol A V z.1 z.2) (x, v) := by
  unfold symbol dotProduct Matrix.mulVec
  fun_prop

theorem symbol_pos_of_spanning (A : E → Matrix ι ι ℝ) (V : ι → E → E) (x : E)
    (hA : (A x).PosDef)
    (hspan : ∀ v : E, (∀ i, inner ℝ v (V i x) = 0) → v = 0)
    (v : E) (hv : v ≠ 0) : 0 < symbol A V x v := by
  have hc : (fun i => inner ℝ v (V i x)) ≠ 0 := by
    intro heq
    exact hv (hspan v (fun i => congrFun heq i))
  simpa only [symbol, star_trivial] using hA.dotProduct_mulVec_pos hc

theorem symbol_lower_of_unit (A : E → Matrix ι ι ℝ) (V : ι → E → E) (x : E)
    (lam : ℝ) (hunit : ∀ v : E, ‖v‖ = 1 → lam ≤ symbol A V x v) (v : E) :
    lam * ‖v‖ ^ 2 ≤ symbol A V x v := by
  by_cases hv : v = 0
  · simp [hv, symbol, dotProduct, Matrix.mulVec]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w : E := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hn]
  have hvw : ‖v‖ • w = v := by simp [w, smul_smul, hn]
  calc
    lam * ‖v‖ ^ 2 ≤ symbol A V x w * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hunit w hw) (sq_nonneg _)
    _ = symbol A V x v := by rw [mul_comm, ← symbol_smul, hvw]

theorem Ζls [ProperSpace E] [Nontrivial E]
    (A : E → Matrix ι ι ℝ) (V : ι → E → E) (x₀ : E)
    (hA : ∀ i j, ContinuousAt (fun y => A y i j) x₀)
    (hV : ∀ i, ContinuousAt (V i) x₀)
    (hpos : ∀ v : E, v ≠ 0 → 0 < symbol A V x₀ v) :
    ∃ lam > 0, ∀ᶠ x in 𝓝 x₀, ∀ v : E, lam * ‖v‖ ^ 2 ≤ symbol A V x v := by
  let S : Set E := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere 0 1
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.mpr (by norm_num)
  have hc : Continuous (fun v => symbol A V x₀ v) := by
    unfold symbol dotProduct Matrix.mulVec
    fun_prop
  obtain ⟨w, hw, hmin⟩ := hS.exists_isMinOn hSne hc.continuousOn
  have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have hwp : 0 < symbol A V x₀ w := hpos w (by intro hz; simp [hz] at hwn)
  let lam := symbol A V x₀ w / 2
  have hlam : 0 < lam := by dsimp [lam]; positivity
  refine ⟨lam, hlam, ?_⟩
  have hnear : ∀ᶠ x in 𝓝 x₀, ∀ v ∈ S, lam < symbol A V x v := by
    apply hS.eventually_forall_of_forall_eventually
    intro v hv
    have hlt : lam < symbol A V x₀ v := by
      have hm : symbol A V x₀ w ≤ symbol A V x₀ v := hmin hv
      dsimp [lam]
      linarith
    exact (symbol_continuousAt A V x₀ v hA hV).eventually (eventually_gt_nhds hlt)
  filter_upwards [hnear] with x hx
  intro v
  exact symbol_lower_of_unit A V x lam
    (fun w hw => (hx w (mem_sphere_zero_iff_norm.mpr hw)).le) v

theorem Ζfp [ProperSpace E] [Nontrivial E]
    (A : E → Matrix ι ι ℝ) (V : ι → E → E) (x₀ : E)
    (hA : ∀ i j, ContinuousAt (fun y => A y i j) x₀)
    (hV : ∀ i, ContinuousAt (V i) x₀) (hpos : (A x₀).PosDef)
    (hspan : ∀ v : E, (∀ i, inner ℝ v (V i x₀) = 0) → v = 0) :
    ∃ lam > 0, ∀ᶠ x in 𝓝 x₀, ∀ v : E, lam * ‖v‖ ^ 2 ≤ symbol A V x v :=
  Ζls A V x₀ hA hV
    (fun v hv => symbol_pos_of_spanning A V x₀ hpos hspan v hv)

end ShadowVerification.WeightedEllipticity

end

section

open Matrix
open scoped BigOperators
namespace ShadowVerification.FullFrame
open _root_.ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev Ambient (n : Type*) := EuclideanSpace ℝ (n × n)
abbrev Ζgz (n : Type*) := (n × n) ⊕ Unit
abbrev Ζba (n : Type*) [Fintype n] := (Ζm n) ⊕ Ζgz n

noncomputable def Ζfm (i j : n) : Matrix n n ℝ :=
  Matrix.single i j 1 - Matrix.single j i 1

noncomputable def generator : Ζba n → Matrix n n ℝ :=
  Sum.elim (frame (Ζe (n := n)))
    (Sum.elim (fun p => Ζfm p.1 p.2) (fun _ => 1))

noncomputable def Ζh (H : Matrix n n ℝ) : Ambient n →L[ℝ] Ambient n :=
  ((flatten : Matrix n n ℝ ≃ₗ[ℝ] Ambient n).toLinearMap.comp
    ((LinearMap.mulLeft ℝ H).comp
      (flatten : Matrix n n ℝ ≃ₗ[ℝ] Ambient n).symm.toLinearMap)).toContinuousLinearMap

noncomputable def base : Ambient n := flatten (1 : Matrix n n ℝ)

theorem Ζlt (H : Matrix n n ℝ) (x : Ambient n) :
    Ζh H x = flatten (H * flatten.symm x) := rfl

theorem continuous_field (i : Ζba n) : Continuous (Ζh (generator i)) :=
  (Ζh (generator i)).continuous

theorem field_at_base (H : Matrix n n ℝ) : Ζh H (base (n := n)) = flatten H := by
  rw [Ζlt, base, LinearEquiv.symm_apply_apply, Matrix.mul_one]

theorem pairing_skew (X : Matrix n n ℝ) (i j : n) :
    pairing X (Ζfm i j) = X i j - X j i := by
  unfold Ζfm
  rw [pairing_sub_right]
  simp [pairing, Matrix.single_apply, ite_and]

theorem matrix_separation [Nonempty n] (X : Matrix n n ℝ)
    (h : ∀ i : Ζba n, pairing X (generator i) = 0) : X = 0 := by
  have ht : X.trace = 0 := by
    simpa only [generator, Sum.elim_inr, pairing_one] using h (.inr (.inr ()))
  have hsym : X.IsSymm := by
    ext i j
    have hp : X i j - X j i = 0 := by
      simpa only [generator, Sum.elim_inr, Sum.elim_inl, pairing_skew] using
        h (.inr (.inl (i, j)))
    exact (sub_eq_zero.mp hp).symm
  have hp : projection X = 0 := by
    rw [← Ζgx (Ζe (n := n)) Ζbf X]
    apply Finset.sum_eq_zero
    intro i _
    have hi : pairing (frame (Ζe (n := n)) i) X = 0 := by
      rw [pairing_comm]
      exact h (.inl i)
    rw [hi, zero_smul]
  have heq : projection X = X := by
    simp only [projection, hsym.eq, ht, zero_div, zero_smul, sub_zero]
    module
  rwa [heq] at hp

theorem Ζfj [Nonempty n] (v : Ambient n)
    (h : ∀ i : Ζba n, inner ℝ v (Ζh (generator i) base) = 0) : v = 0 := by
  have hz : (flatten : Matrix n n ℝ ≃ₗ[ℝ] Ambient n).symm v = 0 := by
    apply matrix_separation
    intro i
    have hi := h i
    rw [field_at_base] at hi
    have heq : v = flatten (flatten.symm v) := (LinearEquiv.apply_symm_apply _ v).symm
    rw [heq, flatten_pairing] at hi
    exact hi
  apply (flatten : Matrix n n ℝ ≃ₗ[ℝ] Ambient n).symm.injective
  simpa only [map_zero] using hz

end ShadowVerification.FullFrame

end

section

open Set MeasureTheory
open scoped Topology BigOperators

namespace ShadowVerification.AreaCoordinates
open Spherical Projective Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def operatorPath (H L : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  NormedSpace.exp (t • H) * L



theorem trans_flow_to_operator (H : E →L[ℝ] E) (T : E ≃L[ℝ] E) (t : ℝ) :
    ((T.trans (Ζj H t)) : E →L[ℝ] E) = operatorPath H (T : E →L[ℝ] E) t := by
  ext x
  change Ζj H t (T x) = NormedSpace.exp (t • H) (T x)
  exact Ζbx H t (T x)

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (mu : Measure E) [mu.IsAddHaarMeasure]





end ShadowVerification.AreaCoordinates

namespace ShadowVerification.AreaCoordinates
open Spherical Regularity Coordinates Integrated
open _root_.ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]


end ShadowVerification.AreaCoordinates

end

section

open Set Matrix MeasureTheory
open scoped BigOperators Topology
namespace ShadowVerification.AmbientArea
open FullFrame Coordinates Spherical Projective Regularity AreaCoordinates
open _root_.ShadowVerification.Frame _root_.ShadowVerification.Dual

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def matrixOperator : Matrix n n ℝ ≃ₗ[ℝ]
    (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :=
  Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap

noncomputable def Ζk : Ambient n ≃L[ℝ]
    (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :=
  (flatten.symm.trans matrixOperator).toContinuousLinearEquiv


theorem Ζlb (x : Ambient n) : Ζk x = operator (flatten.symm x) := rfl

theorem operator_mul (H K : Matrix n n ℝ) : operator (H * K) = operator H * operator K := by
  ext x i
  change ((H * K) *ᵥ ⇑x) i = (H *ᵥ (K *ᵥ ⇑x)) i
  rw [Matrix.mulVec_mulVec]

theorem operator_one : operator (1 : Matrix n n ℝ) = 1 := by
  ext x i
  change ((1 : Matrix n n ℝ) *ᵥ ⇑x) i = x i
  simp

theorem coordinate_leftField (H : Matrix n n ℝ) (x : Ambient n) :
    Ζk (Ζh H x) = operator H * Ζk x := by
  rw [Ζlb, Ζlt, LinearEquiv.symm_apply_apply, operator_mul]
  rfl

theorem coordinate_power (H : Matrix n n ℝ) (t : ℝ) (x : Ambient n) (k : ℕ) :
    Ζk (((t • Ζh H) ^ k) x) = (t • operator H) ^ k * Ζk x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, _root_.smul_apply, map_smul,
      coordinate_leftField, ih, pow_succ']
    simp only [mul_assoc]
    rfl

theorem coordinate_flow (H : Matrix n n ℝ) (t : ℝ) (x : Ambient n) :
    Ζk (flow (Ζh H) x t) =
      NormedSpace.exp (t • operator H) * Ζk x := by
  have h1 := (Ζk (n := n)).toContinuousLinearMap.hasSum
    ((ContinuousLinearMap.apply ℝ (Ambient n) x).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Ζh H)))
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • operator H)).mul_right
    (Ζk x)
  simp only [ContinuousLinearMap.apply_apply, map_smul,
    ContinuousLinearEquiv.coe_coe, coordinate_power, smul_mul_assoc] at h1 h2
  exact h1.unique h2

theorem coordinate_base : Ζk (base (n := n)) = 1 := by
  rw [Ζlb, base, LinearEquiv.symm_apply_apply, operator_one]

noncomputable def point (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) : Ambient n :=
  Ζk.symm (T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)

theorem Ζbc (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    Ζk (point T) = (T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

theorem Ζiv (H : Matrix n n ℝ) (t : ℝ)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    flow (Ζh H) (point T) t = point (T.trans (Ζj (operator H) t)) := by
  apply Ζk.injective
  rw [coordinate_flow, Ζbc, Ζbc, trans_flow_to_operator]
  rfl

variable [Nonempty n] [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

noncomputable def primal (A : Set (Sphere (EuclideanSpace ℝ n))) (x : Ambient n) : ℝ :=
  Ζcg mu A (Ζk x)

noncomputable def dual (B : Set (Sphere (EuclideanSpace ℝ n))) (x : Ambient n) : ℝ :=
  Ζee mu B (Ζk x)

theorem Ζcy (A : Set (Sphere (EuclideanSpace ℝ n))) (hA : MeasurableSet A)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    primal mu A (point T) = Ζd mu A T := by
  rw [primal, Ζbc, Ζbu mu A hA]

theorem Ζfq (B : Set (Sphere (EuclideanSpace ℝ n))) (hB : MeasurableSet B)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    dual mu B (point T) = Ζd mu B (dualEquiv T) := by
  rw [dual, Ζbc, Ζkk mu B hB]

theorem Ζak (A : Set (Sphere (EuclideanSpace ℝ n)))
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    ContDiffAt ℝ 2 (primal mu A) (point T) := by
  have h : ContDiffAt ℝ 2 (Ζcg mu A) (Ζk (point T)) := by
    rw [Ζbc]
    exact Ζij mu A T
  exact h.comp (point T) (Ζk (n := n)).contDiff.contDiffAt

theorem Ζlu (B : Set (Sphere (EuclideanSpace ℝ n)))
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    ContDiffAt ℝ 2 (dual mu B) (point T) := by
  have h : ContDiffAt ℝ 2 (Ζee mu B) (Ζk (point T)) := by
    rw [Ζbc]
    exact Ζng mu B T
  exact h.comp (point T) (Ζk (n := n)).contDiff.contDiffAt

end ShadowVerification.AmbientArea

end

section

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Matrix MeasureTheory Set
namespace ShadowVerification.Paired
open Spherical Integrated AreaContraction
open _root_.ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

noncomputable def Ζce (A : Set (Ζa n)) :
    Matrix (Ζm n) (Ζm n) ℝ :=
  Ζez mu A (frame (Ζe (n := n)))

noncomputable def Ζad (A : Set (Ζa n)) : Ζm n → ℝ :=
  fun i => Ζaw mu A (frame (Ζe (n := n)) i)

noncomputable def Ζf (A : Set (Ζa n)) : Matrix n n ℝ :=
  Ζbh ((probability mu).restrict A)

theorem Ζoj (A : Set (Ζa n)) (hA : MeasurableSet A) :
    Ζb (frame (Ζe (n := n))) (Ζce mu A) =
      (-((Fintype.card n : ℝ) - 2) / 2) • Ζf mu A :=
  area_contraction mu A hA Ζe Ζbf


theorem Ζaf (A : Set (Ζa n)) (hA : MeasurableSet A) :
    (∑ i, Ζad mu A i • frame (Ζe (n := n)) i) = Ζf mu A :=
  firstArea_reconstruction mu A hA Ζe Ζbf

noncomputable def Ζdu (A B : Set (Ζa n)) (k : ℝ) :
    Matrix (Ζm n) (Ζm n) ℝ :=
  Ζce mu B + k • Ζce mu A

theorem Ζok (A B : Set (Ζa n)) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (k : ℝ) :
    Ζb (frame (Ζe (n := n))) (Ζdu mu A B k) =
      (-((Fintype.card n : ℝ) - 2) * k) • Ζf mu A +
      (((Fintype.card n : ℝ) - 2) / 2) • (k • Ζf mu A - Ζf mu B) := by
  have hadd : Ζb (frame (Ζe (n := n)))
      (Ζce mu B + k • Ζce mu A) =
      Ζb (frame (Ζe (n := n))) (Ζce mu B) +
        Ζb (frame (Ζe (n := n))) (k • Ζce mu A) :=
    (MatrixIntegral.contractionLinear (frame (Ζe (n := n)))).map_add
      (Ζce mu B) (k • Ζce mu A)
  change Ζb _ (_ + _) = _
  rw [hadd, Ζau, Ζoj mu A hA, Ζoj mu B hB]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem stationary_moments (A B : Set (Ζa n)) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (k : ℝ)
    (hstationary : ∀ i, Ζad mu B i = k * Ζad mu A i) :
    Ζf mu B = k • Ζf mu A := by
  rw [← Ζaf mu B hB, ← Ζaf mu A hA,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hstationary, smul_smul]

theorem Ζmp (A B : Set (Ζa n)) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (k : ℝ)
    (hstationary : ∀ i, Ζad mu B i = k * Ζad mu A i) :
    Ζb (frame (Ζe (n := n))) (Ζdu mu A B k) =
      (-((Fintype.card n : ℝ) - 2) * k) • Ζf mu A := by
  rw [Ζok mu A B hA hB k, stationary_moments mu A B hA hB k hstationary,
    sub_self, smul_zero, add_zero]

theorem actual_variation_bound (A B : Set (Ζa n)) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (k rho : ℝ)
    (hstationary : ∀ i, Ζad mu B i = k * Ζad mu A i)
    (hvariation : (rho • rankOne (Ζad mu A) - Ζdu mu A B k).PosSemidef) :
    (rho • (Ζf mu A * Ζf mu A) +
      (((Fintype.card n : ℝ) - 2) * k) • Ζf mu A).PosSemidef := by
  apply Ζpj (frame (Ζe (n := n))) (Ζdu mu A B k)
    (Ζad mu A) (Ζf mu A) rho (((Fintype.card n : ℝ) - 2) * k)
  · exact fun i => (Ζe i).property.1
  · exact Ζaf mu A hA
  · exact hvariation
  · simpa only [neg_mul] using Ζmp mu A B hA hB k hstationary

end ShadowVerification.Paired

end

section

open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace ShadowVerification.Weighted

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem Ζlv (A : Matrix n n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem abs_trace_mul_le (A B : Matrix n n ℝ) :
    |(A * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
    (fun ij => A ij.1 ij.2) (fun ij => B ij.2 ij.1)
  simp only [Fintype.sum_prod_type] at hcs
  have hB : (∑ i, ∑ j, B j i ^ 2) = ‖B‖ ^ 2 := by
    rw [Ζlv, Finset.sum_comm]
  rw [hB, ← Ζlv A] at hcs
  have htr : (A * B).trace = ∑ i, ∑ j, A i j * B j i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← htr] at hcs
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    (by simpa only [sq_abs, mul_pow] using hcs)

theorem trace_sq_of_symm (G : Matrix n n ℝ) (hG : G.IsSymm) :
    (G ^ 2).trace = ‖G‖ ^ 2 := by
  rw [Ζlv, pow_two]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hG.apply j i]
  ring

theorem abs_trace_cube_le (G : Matrix n n ℝ) :
    |(G ^ 3).trace| ≤ ‖G‖ ^ 3 := by
  calc
    |(G ^ 3).trace| = |(G ^ 2 * G).trace| := by rw [pow_succ]
    _ ≤ ‖G ^ 2‖ * ‖G‖ := abs_trace_mul_le _ _
    _ ≤ (‖G‖ * ‖G‖) * ‖G‖ :=
      mul_le_mul_of_nonneg_right (by simpa only [pow_two] using Matrix.frobenius_norm_mul G G)
        (norm_nonneg _)
    _ = ‖G‖ ^ 3 := by ring

theorem Ζlw (G H : Matrix n n ℝ) (L : ℝ)
    (hH : H.IsSymm) (hL : 0 ≤ L) (hsmall : L * ‖G‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) * ‖H‖ ^ 2 ≤ ((H ^ 2) * (1 - L • G)).trace := by
  have habs : |((H ^ 2) * G).trace| ≤ ‖H‖ ^ 2 * ‖G‖ := by
    exact (abs_trace_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right
        (by simpa only [pow_two] using Matrix.frobenius_norm_mul H H) (norm_nonneg _))
  have ht : L * ((H ^ 2) * G).trace ≤ ‖H‖ ^ 2 / 2 := by
    have ht' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs) hL
    have hs := mul_le_mul_of_nonneg_left hsmall (sq_nonneg ‖H‖)
    nlinarith
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, trace_sq_of_symm H hH]
  change _ ≤ ‖H‖ ^ 2 - L * ((H ^ 2) * G).trace
  linarith

theorem weighted_trace_identity (G : Matrix n n ℝ) (hG : G.IsSymm)
    (htrace : G.trace = 0) (d k rho L : ℝ) :
    (((-d * k) • G - rho • (G ^ 2)) * (1 - L • G)).trace =
      (d * L * k - rho) * ‖G‖ ^ 2 + rho * L * (G ^ 3).trace := by
  have hGG : G * G = G ^ 2 := (pow_two G).symm
  have hGGG : G ^ 2 * G = G ^ 3 := (pow_succ G 2).symm
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, htrace, hGG, hGGG,
    trace_sq_of_symm G hG, smul_eq_mul]
  ring

theorem Ζol (G : Matrix n n ℝ) (hG : G.IsSymm)
    (htrace : G.trace = 0) (d k rho L : ℝ) (hrho : 0 ≤ rho) (hL : 0 ≤ L)
    (hcoefficient : 2 * rho ≤ d * L * k) (hsmall : L * ‖G‖ ≤ 1 / 2) :
    rho / 2 * ‖G‖ ^ 2 ≤
      (((-d * k) • G - rho • (G ^ 2)) * (1 - L • G)).trace := by
  rw [weighted_trace_identity G hG htrace]
  apply weighted_coercivity rho (d * L * k) L (‖G‖ ^ 2) ((G ^ 3).trace)
    hrho (sq_nonneg _) hcoefficient
  rw [abs_mul, abs_of_nonneg hL]
  have hc := mul_le_mul_of_nonneg_left (abs_trace_cube_le G) hL
  have hs := mul_le_mul_of_nonneg_left hsmall (sq_nonneg ‖G‖)
  nlinarith

section Coefficients
variable {ι : Type*} [Fintype ι]

noncomputable def Ζy
    (H : ι → Matrix n n ℝ) (Z : Matrix n n ℝ) : Matrix ι ι ℝ :=
  fun i j => (1 / 2 : ℝ) * ((H i * H j + H j * H i) * Z).trace

omit [DecidableEq n] [Fintype ι] in
theorem Ζjb (H : ι → Matrix n n ℝ) (Z : Matrix n n ℝ) :
    (Ζy H Z).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Ζy, add_comm]

omit [DecidableEq n] in

theorem Ζgu (H : ι → Matrix n n ℝ)
    (Z : Matrix n n ℝ) (Q : Matrix ι ι ℝ) :
    (∑ i, ∑ j, Q i j * Ζy H Z i j) =
      (Ζb H Q * Z).trace := by
  simp only [Ζb, Finset.sum_mul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Ζy]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Ζnn (H : ι → Matrix n n ℝ)
    (Z : Matrix n n ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (Ζy H Z *ᵥ v) =
      (((∑ i, v i • H i) ^ 2) * Z).trace := by
  have h := Ζgu H Z (rankOne v)
  rw [Ζaz] at h
  rw [pow_two]
  rw [← h]
  simp only [dotProduct, Matrix.mulVec, rankOne, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Ζlx (H : ι → Matrix n n ℝ)
    (hH : ∀ i, (H i).IsSymm) (G : Matrix n n ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hsmall : L * ‖G‖ ≤ 1 / 2) (v : ι → ℝ) :
    (1 / 2 : ℝ) * ‖∑ i, v i • H i‖ ^ 2 ≤
      v ⬝ᵥ (Ζy H (1 - L • G) *ᵥ v) := by
  rw [Ζnn]
  apply Ζlw G _ L _ hL hsmall
  change (∑ i, v i • H i)ᵀ = ∑ i, v i • H i
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, (hH _).eq]


theorem Ζmq (H : ι → Matrix n n ℝ)
    (Q : Matrix ι ι ℝ) (D G : Matrix n n ℝ) (c d k rho L : ℝ)
    (hG : G.IsSymm) (htrace : G.trace = 0) (hrho : 0 ≤ rho) (hL : 0 ≤ L)
    (hcoefficient : 2 * rho ≤ d * L * k) (hsmall : L * ‖G‖ ≤ 1 / 2)
    (hidentity : Ζb H Q = c • D + (-d * k) • G - rho • G ^ 2) :
    rho / 2 * ‖G‖ ^ 2 ≤
      (∑ i, ∑ j, Q i j * Ζy H (1 - L • G) i j) -
        c * (D * (1 - L • G)).trace := by
  rw [Ζgu, hidentity]
  have heq : ((c • D + (-d * k) • G - rho • G ^ 2) * (1 - L • G)).trace -
      c * (D * (1 - L • G)).trace =
      (((-d * k) • G - rho • G ^ 2) * (1 - L • G)).trace := by
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [heq]
  exact Ζol G hG htrace d k rho L hrho hL hcoefficient hsmall

end Coefficients

end ShadowVerification.Weighted

end

section

open Matrix Set MeasureTheory
open scoped BigOperators Matrix.Norms.Frobenius
namespace ShadowVerification.WeightedSource
open _root_.ShadowVerification.Frame
open Paired Integrated Weighted Spherical

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

noncomputable def Ζci (A B : Set (Ζa n)) (k rho : ℝ) :
    Matrix (Ζm n) (Ζm n) ℝ :=
  Ζdu mu A B k - rho • rankOne (Ζad mu A)

noncomputable def Ζdz (A B : Set (Ζa n)) (k : ℝ) : Matrix n n ℝ :=
  k • Ζf mu A - Ζf mu B

theorem contact_contraction (A B : Set (Ζa n))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (k rho : ℝ) :
    Ζb (frame (Ζe (n := n))) (Ζci mu A B k rho) =
      (((Fintype.card n : ℝ) - 2) / 2) • Ζdz mu A B k +
      (-((Fintype.card n : ℝ) - 2) * k) • Ζf mu A -
      rho • (Ζf mu A ^ 2) := by
  rw [Ζci, Ζeg, Ζau,
    Ζaz, Ζaf mu A hA,
    Ζok mu A B hA hB]
  simp only [Ζdz, pow_two]
  abel

theorem actual_source_lower_bound (A B : Set (Ζa n))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (k rho L : ℝ)
    (hrho : 0 ≤ rho) (hL : 0 ≤ L)
    (hcoefficient : 2 * rho ≤ ((Fintype.card n : ℝ) - 2) * L * k)
    (hsmall : L * ‖Ζf mu A‖ ≤ 1 / 2) :
    rho / 2 * ‖Ζf mu A‖ ^ 2 ≤
      (∑ i, ∑ j, Ζci mu A B k rho i j *
        Ζy (frame (Ζe (n := n)))
          (1 - L • Ζf mu A) i j) -
      (((Fintype.card n : ℝ) - 2) / 2) *
        (Ζdz mu A B k * (1 - L • Ζf mu A)).trace := by
  apply Ζmq
    (frame (Ζe (n := n))) (Ζci mu A B k rho)
    (Ζdz mu A B k) (Ζf mu A)
    (((Fintype.card n : ℝ) - 2) / 2) ((Fintype.card n : ℝ) - 2) k rho L
  · exact Ζoe _
  · exact Ζmw _
  · exact hrho
  · exact hL
  · exact hcoefficient
  · exact hsmall
  · exact contact_contraction mu A B hA hB k rho

omit [Nonempty n] [MeasurableSpace (EuclideanSpace ℝ n)]
    [BorelSpace (EuclideanSpace ℝ n)] in

theorem frame_sum_norm_sq (v : Ζm n → ℝ) :
    ‖∑ i, v i • frame (Ζe (n := n)) i‖ ^ 2 = ∑ i, v i ^ 2 := by
  let H := frame (Ζe (n := n))
  have hnorm (M : Matrix n n ℝ) : ‖M‖ ^ 2 = pairing M M := by
    rw [Ζlv]
    simp only [pairing, pow_two]
  have horth : ∀ i j, pairing (H i) (H j) = if i = j then 1 else 0 :=
    by
      intro i j
      have h := Ζbf (n := n)
      unfold Frame.Ζaj at h
      by_cases hij : i = j
      · simpa only [if_pos hij, H] using h i j
      · simpa only [if_neg hij, H] using h i j
  have hp (i : Ζm n) : pairing (∑ j, v j • H j) (H i) = v i := by
    rw [pairing_comm, Ζgd]
    simp [Ζck, horth]
  change ‖∑ i, v i • H i‖ ^ 2 = _
  rw [hnorm, Ζgd]
  simp only [Ζck, hp, pow_two]





end ShadowVerification.WeightedSource

end

section

open Matrix
open scoped BigOperators Topology
namespace ShadowVerification.WeightedFlow
open WeightedFrame Curves

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def Ζbi (u : E → ℝ) (H : ι → E →L[ℝ] E) (x : E) :
    Matrix ι ι ℝ := fun i j =>
  (deriv (deriv (fun t => u (Projective.flow (H i + H j) x t))) 0 -
    deriv (deriv (fun t => u (Projective.flow (H i) x t))) 0 -
    deriv (deriv (fun t => u (Projective.flow (H j) x t))) 0) / 2

noncomputable def acceleration (A : E → Matrix ι ι ℝ)
    (H : ι → E →L[ℝ] E) (x : E) : E :=
  ∑ i, ∑ j, A x i j • ((1 / 2 : ℝ) • (H i (H j x) + H j (H i x)))

omit [DecidableEq ι] in

theorem Ζom (A Q : Matrix ι ι ℝ) (hA : A.IsSymm) :
    (∑ i, ∑ j, A i j * ((Q i j + Q j i) / 2)) = ∑ i, ∑ j, A i j * Q i j := by
  have hswap : (∑ i, ∑ j, A i j * Q j i) = ∑ i, ∑ j, A i j * Q i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA.apply j i]
  have ht (i j : ι) : A i j * ((Q i j + Q j i) / 2) =
      (A i j * Q i j + A i j * Q j i) / 2 := by ring
  simp_rw [ht, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hswap]
  ring

omit [Fintype ι] [DecidableEq ι] in

theorem Ζfk (u : E → ℝ) (H : ι → E →L[ℝ] E)
    (x : E) (hu : ContDiffAt ℝ 2 u x) (i j : ι) :
    Ζbi u H x i j =
      ((fderiv ℝ (fderiv ℝ u) x (H i x)) (H j x) +
        (fderiv ℝ (fderiv ℝ u) x (H j x)) (H i x)) / 2 +
      fderiv ℝ u x ((1 / 2 : ℝ) • (H i (H j x) + H j (H i x))) :=
  Ζoi u (H i) (H j) x hu

omit [DecidableEq ι] in

theorem weighted_flow_eq_op (A : E → Matrix ι ι ℝ)
    (H : ι → E →L[ℝ] E) (d : E → E) (u : E → ℝ) (x : E)
    (hA : (A x).IsSymm) (hu : ContDiffAt ℝ 2 u x) :
    (∑ i, ∑ j, A x i j * Ζbi u H x i j) +
        Elliptic.firstLine u x (d x) =
      op A (fun i y => H i y) (fun y => acceleration A H y + d y) u x := by
  simp_rw [Ζfk u H x hu, mul_add, Finset.sum_add_distrib]
  rw [Ζom (A x) (fun i j => fderiv ℝ (fderiv ℝ u) x (H i x) (H j x)) hA,
    Ζaa u x _ (hu.differentiableAt (by norm_num))]
  unfold op acceleration
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  ring


end ShadowVerification.WeightedFlow

end

section

open Matrix Set MeasureTheory
open scoped BigOperators Topology Matrix.Norms.Frobenius
namespace ShadowVerification.ActualContact
open FullFrame Coordinates Spherical Projective AmbientArea AreaContraction Integrated
open _root_.ShadowVerification.Frame _root_.ShadowVerification.Dual

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem operator_neg (H : Matrix n n ℝ) : operator (-H) = -operator H :=
  (matrixOperator (n := n)).map_neg H

theorem leftField_add (H K : Matrix n n ℝ) : Ζh (H + K) = Ζh H + Ζh K := by
  ext x
  simp only [Ζlt, Matrix.add_mul, map_add, _root_.add_apply]

variable [Nonempty n] [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

noncomputable def contact (A B : Set (Ζa n)) (q p k rho : ℝ) (x : Ambient n) : ℝ :=
  dual mu B x + Contact.support q p k rho (primal mu A x)

theorem primal_flow (A : Set (Ζa n)) (hA : MeasurableSet A)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (H : Matrix n n ℝ) (t : ℝ) :
    primal mu A (flow (Ζh H) (point T) t) =
      Ζd mu (action T '' A) (Ζj (operator H) t) := by
  rw [Ζiv, Ζcy mu A hA, Composition.Ζdw]

theorem Ζfa (B : Set (Ζa n)) (hB : MeasurableSet B)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (H : Matrix n n ℝ)
    (hH : H.IsSymm) (t : ℝ) :
    dual mu B (flow (Ζh H) (point T) t) =
      Ζd mu (action (dualEquiv T) '' B) (Ζj (operator (-H)) t) := by
  rw [Ζiv, Ζfq mu B hB,
    DualFlow.dual_area_flow_symmetric mu B T (operator H) (Ζil H hH), operator_neg]

theorem Ζgm (A : Set (Ζa n)) (hA : MeasurableSet A)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (H : Matrix n n ℝ) :
    deriv (fun t => primal mu A (flow (Ζh H) (point T) t)) 0 =
      Ζaw mu (action T '' A) H := by
  simp_rw [primal_flow mu A hA]
  rfl

theorem second_primal (A : Set (Ζa n)) (hA : MeasurableSet A)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (H : Matrix n n ℝ) :
    deriv (deriv (fun t => primal mu A (flow (Ζh H) (point T) t))) 0 =
      Ζal mu (action T '' A) H := by
  simp_rw [primal_flow mu A hA]
  rfl

theorem first_dual (B : Set (Ζa n)) (hB : MeasurableSet B)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (H : Matrix n n ℝ)
    (hH : H.IsSymm) (ht : H.trace = 0) :
    deriv (fun t => dual mu B (flow (Ζh H) (point T) t)) 0 =
      -Ζaw mu (action (dualEquiv T) '' B) H := by
  simp_rw [Ζfa mu B hB T H hH]
  exact firstArea_neg mu _ (Ζn (dualEquiv T) B hB) H hH ht

theorem second_dual (B : Set (Ζa n)) (hB : MeasurableSet B)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (H : Matrix n n ℝ)
    (hH : H.IsSymm) (ht : H.trace = 0) :
    deriv (deriv (fun t => dual mu B (flow (Ζh H) (point T) t))) 0 =
      Ζal mu (action (dualEquiv T) '' B) H := by
  simp_rw [Ζfa mu B hB T H hH]
  exact secondArea_neg mu _ (Ζn (dualEquiv T) B hB) H hH ht

theorem Ζbr (A B : Set (Ζa n)) (q p k rho : ℝ)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    ContDiffAt ℝ 2 (contact mu A B q p k rho) (point T) := by
  have ha := Ζak mu A T
  have hb := Ζlu mu B T
  unfold contact Contact.support
  fun_prop

theorem contact_first (A B : Set (Ζa n)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (q p k rho : ℝ) (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n)
    (H : Matrix n n ℝ) (hH : H.IsSymm) (ht : H.trace = 0) :
    deriv (fun t => contact mu A B q p k rho (flow (Ζh H) (point T) t)) 0 =
      Contact.slope p k rho (primal mu A (point T)) * Ζaw mu (action T '' A) H -
        Ζaw mu (action (dualEquiv T) '' B) H := by
  have ha := Contact.Ζdy _ (Ζh H) _ (Ζak mu A T)
  have hb := Contact.Ζdy _ (Ζh H) _ (Ζlu mu B T)
  have hd := (Contact.contact_hasDeriv q p k rho _ _ 0 _ _
    (ha.differentiableAt (by norm_num)).hasDerivAt
    (hb.differentiableAt (by norm_num)).hasDerivAt).deriv
  change deriv (fun t => dual mu B (flow (Ζh H) (point T) t) +
    Contact.support q p k rho (primal mu A (flow (Ζh H) (point T) t))) 0 = _
  rw [hd, Ζgm mu A hA, first_dual mu B hB T H hH ht, Ζdc]
  ring

theorem Ζno (A B : Set (Ζa n)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (q p k rho : ℝ) (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n)
    (H : Matrix n n ℝ) (hH : H.IsSymm) (ht : H.trace = 0) :
    deriv (deriv (fun t => contact mu A B q p k rho (flow (Ζh H) (point T) t))) 0 =
      Ζal mu (action (dualEquiv T) '' B) H +
        Contact.slope p k rho (primal mu A (point T)) * Ζal mu (action T '' A) H -
        rho * (Ζaw mu (action T '' A) H) ^ 2 := by
  have ha := Contact.Ζdy _ (Ζh H) _ (Ζak mu A T)
  have hb := Contact.Ζdy _ (Ζh H) _ (Ζlu mu B T)
  change deriv (deriv (fun t => dual mu B (flow (Ζh H) (point T) t) +
    Contact.support q p k rho (primal mu A (flow (Ζh H) (point T) t)))) 0 = _
  rw [Contact.contact_second_deriv q p k rho _ _ ha hb,
    Ζgm mu A hA, second_primal mu A hA, second_dual mu B hB T H hH ht, Ζdc]

theorem first_primal_add (A : Set (Ζa n)) (hA : MeasurableSet A)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (H K : Matrix n n ℝ) :
    Ζaw mu (action T '' A) (H + K) =
      Ζaw mu (action T '' A) H + Ζaw mu (action T '' A) K := by
  have ha := (Ζak mu A T).differentiableAt (by norm_num)
  rw [← Ζgm mu A hA T (H + K), ← Ζgm mu A hA T H,
    ← Ζgm mu A hA T K]
  simp_rw [Curves.Ζev _ _ _ ha, Curves.Ζaa _ _ _ ha]
  rw [leftField_add, _root_.add_apply, map_add]

noncomputable def Ζap : Ζm n → Ambient n →L[ℝ] Ambient n :=
  fun i => Ζh (frame (Ζe (n := n)) i)

theorem contact_hessian (A B : Set (Ζa n)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (q p k rho : ℝ) (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    WeightedFlow.Ζbi (contact mu A B q p k rho) Ζap (point T) =
      WeightedSource.Ζci mu (action T '' A) (action (dualEquiv T) '' B)
        (Contact.slope p k rho (primal mu A (point T))) rho := by
  ext i j
  let H := frame (Ζe (n := n))
  have hH (i : Ζm n) : (H i).IsSymm := (Ζe i).property.1
  have ht (i : Ζm n) : (H i).trace = 0 := (Ζe i).property.2
  change (deriv (deriv (fun t => contact mu A B q p k rho
      (flow (Ζh (H i) + Ζh (H j)) (point T) t))) 0 -
    deriv (deriv (fun t => contact mu A B q p k rho
      (flow (Ζh (H i)) (point T) t))) 0 -
    deriv (deriv (fun t => contact mu A B q p k rho
      (flow (Ζh (H j)) (point T) t))) 0) / 2 = _
  rw [← leftField_add, Ζno mu A B hA hB q p k rho T (H i + H j)
    ((hH i).add (hH j)) (by simp [Matrix.trace_add, ht]),
    Ζno mu A B hA hB q p k rho T (H i) (hH i) (ht i),
    Ζno mu A B hA hB q p k rho T (H j) (hH j) (ht j),
    first_primal_add mu A hA T]
  simp only [WeightedSource.Ζci, Paired.Ζdu, Paired.Ζce,
    Ζez, Paired.Ζad, rankOne, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  change _ = (Ζal mu (action (dualEquiv T) '' B) (H i + H j) -
    Ζal mu (action (dualEquiv T) '' B) (H i) -
    Ζal mu (action (dualEquiv T) '' B) (H j)) / 2 +
    Contact.slope p k rho (primal mu A (point T)) *
      ((Ζal mu (action T '' A) (H i + H j) -
        Ζal mu (action T '' A) (H i) - Ζal mu (action T '' A) (H j)) / 2) -
    rho * (Ζaw mu (action T '' A) (H i) * Ζaw mu (action T '' A) (H j))
  ring

theorem contact_gradient (A B : Set (Ζa n)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (q p k rho : ℝ) (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    (∑ i : Ζm n,
      deriv (fun t => contact mu A B q p k rho (flow (Ζap i) (point T) t)) 0 •
        frame (Ζe (n := n)) i) =
      WeightedSource.Ζdz mu (action T '' A) (action (dualEquiv T) '' B)
        (Contact.slope p k rho (primal mu A (point T))) := by
  simp only [Ζap]
  have hfirst (i : Ζm n) := contact_first mu A B hA hB q p k rho T
    (frame (Ζe (n := n)) i) (Ζe i).property.1 (Ζe i).property.2
  simp_rw [hfirst, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
  change _ = _ • Paired.Ζf mu (action T '' A) -
    Paired.Ζf mu (action (dualEquiv T) '' B)
  rw [← Paired.Ζaf mu (action T '' A) (Ζn T A hA),
    ← Paired.Ζaf mu (action (dualEquiv T) '' B)
      (Ζn (dualEquiv T) B hB)]
  rfl

end ShadowVerification.ActualContact

end

section

open Matrix Set MeasureTheory
open scoped BigOperators Topology
namespace ShadowVerification.ContactInvariance
open ActualContact FullFrame Coordinates Spherical Projective AmbientArea Integrated
open _root_.ShadowVerification.Frame _root_.ShadowVerification.Dual

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem operator_star (H : Matrix n n ℝ) : star (operator H) = operator H.transpose := by
  change H.toEuclideanLin.toContinuousLinearMap.adjoint = H.transpose.toEuclideanLin.toContinuousLinearMap
  rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp

theorem Ζlc (i j : n) : star (operator (Ζfm i j)) =
    -operator (Ζfm i j) := by
  rw [operator_star, ← operator_neg]
  congr 1
  simp [Ζfm, Matrix.transpose_sub, Matrix.transpose_single]

variable [Nonempty n] [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

theorem contact_skew_flow (A B : Set (Ζa n)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (q p k rho : ℝ) (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n)
    (H : Matrix n n ℝ) (hH : star (operator H) = -operator H) (t : ℝ) :
    contact mu A B q p k rho (flow (Ζh H) (point T) t) =
      contact mu A B q p k rho (point T) := by
  simp only [contact, Ζiv, Ζcy mu A hA, Ζfq mu B hB]
  rw [Invariance.Ζds mu A hA T (operator H) hH,
    Invariance.Ζko mu B hB T (operator H) hH]

theorem contact_scalar_flow (A B : Set (Ζa n)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (q p k rho : ℝ) (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (t : ℝ) :
    contact mu A B q p k rho (flow (Ζh 1) (point T) t) =
      contact mu A B q p k rho (point T) := by
  simp only [contact, Ζiv, Ζcy mu A hA, Ζfq mu B hB, operator_one]
  simpa only [one_smul] using congrArg₂ (fun b a => b + Contact.support q p k rho a)
    (Invariance.Ζjm mu B hB T 1 t)
    (Invariance.Ζdf mu A hA T 1 t)

theorem extra_contact_flow (A B : Set (Ζa n)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (q p k rho : ℝ) (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n)
    (i : Ζgz n) (t : ℝ) :
    contact mu A B q p k rho (flow (Ζh (generator (.inr i))) (point T) t) =
      contact mu A B q p k rho (point T) := by
  cases i with
  | inl ij => exact contact_skew_flow mu A B hA hB q p k rho T _ (Ζlc ij.1 ij.2) t
  | inr u => exact contact_scalar_flow mu A B hA hB q p k rho T t


theorem extra_contact_second_zero (A B : Set (Ζa n))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (q p k rho : ℝ)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (i : Ζgz n) :
    deriv (deriv (fun t => contact mu A B q p k rho
      (flow (Ζh (generator (.inr i))) (point T) t))) 0 = 0 := by
  simp only [extra_contact_flow mu A B hA hB]
  have he : deriv (fun _ : ℝ => contact mu A B q p k rho (point T)) = (fun _ : ℝ => 0) :=
    funext fun t => deriv_const t _
  rw [he]
  exact deriv_const 0 0

end ShadowVerification.ContactInvariance

end

section

open Matrix Filter
open scoped BigOperators Topology Matrix.Norms.Frobenius
namespace ShadowVerification.FullWeight
open FullFrame Weighted WeightedEllipticity
open _root_.ShadowVerification.Frame

section Blocks
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

noncomputable def Ζai (W : Matrix ι ι ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks W 0 0 1

theorem completeWeight_quadratic (W : Matrix ι ι ℝ) (v : (ι ⊕ κ) → ℝ) :
    v ⬝ᵥ (Ζai W *ᵥ v) =
      (fun i => v (.inl i)) ⬝ᵥ (W *ᵥ (fun i => v (.inl i))) +
        ∑ j, v (.inr j) ^ 2 := by
  simp [Ζai, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Matrix.one_apply, pow_two]

omit [Fintype ι] [Fintype κ] in
theorem Ζmx (W : Matrix ι ι ℝ) (hW : W.IsSymm) :
    (Ζai (κ := κ) W).IsSymm := by
  ext i j
  cases i <;> cases j <;> simp [Ζai, Matrix.transpose_apply, hW.apply, Matrix.one_apply, eq_comm]

theorem completeWeight_lower (W : Matrix ι ι ℝ)
    (hW : ∀ v : ι → ℝ, (1 / 2 : ℝ) * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (W *ᵥ v))
    (v : (ι ⊕ κ) → ℝ) :
    (1 / 2 : ℝ) * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (Ζai W *ᵥ v) := by
  rw [completeWeight_quadratic, Fintype.sum_sum_type]
  have hh := hW (fun i => v (.inl i))
  have hn : 0 ≤ ∑ j : κ, v (.inr j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

theorem completeWeight_posDef (W : Matrix ι ι ℝ) (hsym : W.IsSymm)
    (hW : ∀ v : ι → ℝ, (1 / 2 : ℝ) * (∑ i, v i ^ 2) ≤ v ⬝ᵥ (W *ᵥ v)) :
    (Ζai (κ := κ) W).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨by simpa using Ζmx (κ := κ) W hsym, ?_⟩
  intro v hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hp : 0 < ∑ j, v j ^ 2 := Finset.sum_pos'
    (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hh := completeWeight_lower W hW v
  simpa only [star_trivial] using
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hp).trans_le hh
end Blocks

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def Ζbz (G : Ambient n → Matrix n n ℝ) (L : ℝ)
    (x : Ambient n) : Matrix (Ζba n) (Ζba n) ℝ :=
  Ζai (Ζy (frame (Ζe (n := n))) (1 - L • G x))

theorem Ζdl (G : Ambient n → Matrix n n ℝ) (L : ℝ) (x : Ambient n)
    (hL : 0 ≤ L) (hsmall : L * ‖G x‖ ≤ 1 / 2) : (Ζbz G L x).PosDef := by
  apply completeWeight_posDef
  · exact Ζjb _ _
  · intro v
    have hh := Ζlx (frame (Ζe (n := n)))
      (fun i => (Ζe i).property.1) (G x) L hL hsmall v
    rwa [WeightedSource.frame_sum_norm_sq] at hh

omit [DecidableEq n] in

theorem Ζjc (i j : n) :
    Continuous (fun M : Matrix n n ℝ => M i j) := by
  let e : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact e.continuous_of_finiteDimensional

theorem Ζgn (G : Ambient n → Matrix n n ℝ) (L : ℝ)
    (x : Ambient n) (hG : ContinuousAt G x) (i j : Ζba n) :
    ContinuousAt (fun y => Ζbz G L y i j) x := by
  have hentry (r s : n) : ContinuousAt (fun y => G y r s) x :=
    (Ζjc r s).continuousAt.comp hG
  cases i <;> cases j
  · unfold Ζbz Ζai Ζy
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  · simpa only [Ζbz, Ζai, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply] using (continuousAt_const : ContinuousAt (fun _ : Ambient n => (0 : ℝ)) x)
  · simpa only [Ζbz, Ζai, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply] using (continuousAt_const : ContinuousAt (fun _ : Ambient n => (0 : ℝ)) x)
  · exact continuousAt_const

theorem Ζmr [Nonempty n]
    (G : Ambient n → Matrix n n ℝ) (L : ℝ)
    (hG : ContinuousAt G (base (n := n))) (hL : 0 ≤ L)
    (hsmall : L * ‖G base‖ ≤ 1 / 2) :
    ∃ lam > 0, ∀ᶠ x in 𝓝 (base (n := n)), ∀ v : Ambient n,
      lam * ‖v‖ ^ 2 ≤ symbol (Ζbz G L)
        (fun i y => Ζh (generator i) y) x v := by
  apply Ζfp
  · exact Ζgn G L base hG
  · intro i
    exact (continuous_field i).continuousAt
  · exact Ζdl G L base hL hsmall
  · exact Ζfj

end ShadowVerification.FullWeight

end

section

open Matrix Set MeasureTheory
open scoped BigOperators Topology Matrix.Norms.Frobenius
namespace ShadowVerification.ContactOperator
open ActualContact ContactInvariance FullFrame Coordinates Spherical Projective AmbientArea Integrated
open WeightedFlow WeightedFrame FullWeight Weighted
open _root_.ShadowVerification.Frame _root_.ShadowVerification.Dual

section Calculus
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem flowHessian_diagonal (u : E → ℝ) (H : ι → E →L[ℝ] E) (x : E)
    (hu : ContDiffAt ℝ 2 u x) (i : ι) :
    Ζbi u H x i i = deriv (deriv (fun t => u (flow (H i) x t))) 0 := by
  rw [Ζfk u H x hu, Curves.flow_second_deriv u (H i) x hu,
    Curves.Ζcx u x _ hu,
    Curves.Ζaa u x _ (hu.differentiableAt (by norm_num))]
  simp only [map_smul, map_add, smul_eq_mul]
  ring
end Calculus

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def Ζbb : Ζba n → Ambient n →L[ℝ] Ambient n :=
  fun i => Ζh (generator i)

noncomputable def Ζha (Z : Matrix n n ℝ) (c : ℝ) (x : Ambient n) : Ambient n :=
  (-c) • ∑ i : Ζm n,
    (frame (Ζe (n := n)) i * Z).trace • Ζap i x

variable [Nonempty n] [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

theorem traceDrift_contact (A B : Set (Ζa n))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (q p k rho : ℝ)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (Z : Matrix n n ℝ) (c : ℝ) :
    Elliptic.firstLine (contact mu A B q p k rho) (point T) (Ζha Z c (point T)) =
      -c * (WeightedSource.Ζdz mu (action T '' A) (action (dualEquiv T) '' B)
        (Contact.slope p k rho (primal mu A (point T))) * Z).trace := by
  have hu := (Ζbr mu A B q p k rho T).differentiableAt (by norm_num)
  rw [Curves.Ζaa _ _ _ hu, Ζha, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [← contact_gradient mu A B hA hB q p k rho T]
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  simp_rw [Curves.Ζev _ _ _ hu, Curves.Ζaa _ _ _ hu]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Ζnp (A B : Set (Ζa n))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (q p k rho : ℝ)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n)
    (W : Matrix (Ζm n) (Ζm n) ℝ) :
    (∑ i, ∑ j, Ζai (κ := Ζgz n) W i j *
      Ζbi (contact mu A B q p k rho) Ζbb (point T) i j) =
      ∑ i, ∑ j, W i j * WeightedSource.Ζci mu (action T '' A)
        (action (dualEquiv T) '' B) (Contact.slope p k rho (primal mu A (point T))) rho i j := by
  have hu := Ζbr mu A B q p k rho T
  have hd (i : Ζgz n) :
      Ζbi (contact mu A B q p k rho) Ζbb (point T) (.inr i) (.inr i) = 0 := by
    rw [flowHessian_diagonal _ _ _ hu]
    exact extra_contact_second_zero mu A B hA hB q p k rho T i
  have he (i j : Ζm n) :
      Ζbi (contact mu A B q p k rho) Ζbb (point T) (.inl i) (.inl j) =
        Ζbi (contact mu A B q p k rho) Ζap (point T) i j := rfl
  simp [Fintype.sum_sum_type, Ζai, Matrix.one_apply, he, hd,
    contact_hessian mu A B hA hB q p k rho T]

theorem actual_full_source (A B : Set (Ζa n))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (q p k rho L : ℝ)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n)
    (hrho : 0 ≤ rho) (hL : 0 ≤ L)
    (hcoefficient : 2 * rho ≤ ((Fintype.card n : ℝ) - 2) * L *
      Contact.slope p k rho (primal mu A (point T)))
    (hsmall : L * ‖Paired.Ζf mu (action T '' A)‖ ≤ 1 / 2) :
    let Z := 1 - L • Paired.Ζf mu (action T '' A)
    let W := Ζy (frame (Ζe (n := n))) Z
    let coeff : Ambient n → Matrix (Ζba n) (Ζba n) ℝ := fun _ => Ζai W
    let c := ((Fintype.card n : ℝ) - 2) / 2
    rho / 2 * ‖Paired.Ζf mu (action T '' A)‖ ^ 2 ≤
      op coeff (fun i x => Ζbb i x)
        (fun x => acceleration coeff Ζbb x + Ζha Z c x)
        (contact mu A B q p k rho) (point T) := by
  let Z := 1 - L • Paired.Ζf mu (action T '' A)
  let W := Ζy (frame (Ζe (n := n))) Z
  let coeff : Ambient n → Matrix (Ζba n) (Ζba n) ℝ := fun _ => Ζai W
  let c := ((Fintype.card n : ℝ) - 2) / 2
  change rho / 2 * ‖Paired.Ζf mu (action T '' A)‖ ^ 2 ≤
    op coeff (fun i x => Ζbb i x)
      (fun x => acceleration coeff Ζbb x + Ζha Z c x)
      (contact mu A B q p k rho) (point T)
  rw [← weighted_flow_eq_op coeff Ζbb (Ζha Z c)
    (contact mu A B q p k rho) (point T)
    (Ζmx W (Ζjb _ _))
    (Ζbr mu A B q p k rho T)]
  dsimp only [coeff]
  rw [Ζnp mu A B hA hB q p k rho T,
    traceDrift_contact mu A B hA hB q p k rho T]
  have hh := WeightedSource.actual_source_lower_bound mu (action T '' A)
    (action (dualEquiv T) '' B) (Ζn T A hA)
    (Ζn (dualEquiv T) B hB)
    (Contact.slope p k rho (primal mu A (point T))) rho L hrho hL hcoefficient hsmall
  simpa only [W, Z, c, mul_comm, sub_eq_add_neg, neg_mul] using hh

end ShadowVerification.ContactOperator

end

section

open Matrix Set MeasureTheory Filter
open scoped BigOperators Topology Matrix.Norms.Frobenius
namespace ShadowVerification.MomentField
open ActualContact ContactOperator FullFrame Coordinates Spherical Projective AmbientArea Integrated
open WeightedFlow WeightedFrame FullWeight
open _root_.ShadowVerification.Frame _root_.ShadowVerification.Dual

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

noncomputable def moment (A : Set (Ζa n)) (x : Ambient n) : Matrix n n ℝ :=
  ∑ i : Ζm n,
    fderiv ℝ (primal mu A) x (Ζap i x) • frame (Ζe (n := n)) i

theorem moment_point (A : Set (Ζa n)) (hA : MeasurableSet A)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    moment mu A (point T) = Paired.Ζf mu (action T '' A) := by
  have ha := (Ζak mu A T).differentiableAt (by norm_num)
  have he (i : Ζm n) :
      fderiv ℝ (primal mu A) (point T) (Ζap i (point T)) =
        Paired.Ζad mu (action T '' A) i := by
    rw [← Curves.Ζaa _ _ _ ha, ← Curves.Ζev _ _ _ ha]
    exact Ζgm mu A hA T _
  simp only [moment, he]
  exact Paired.Ζaf mu _ (Ζn T A hA)

theorem Ζhs (A : Set (Ζa n))
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    ContinuousAt (moment mu A) (point T) := by
  have hder : ContinuousAt (fderiv ℝ (primal mu A)) (point T) :=
    ((Ζak mu A T).fderiv_right (m := 1) (by norm_num)).continuousAt
  have hterm (i : Ζm n) : ContinuousAt
      (fun x => fderiv ℝ (primal mu A) x (Ζap i x) •
        frame (Ζe (n := n)) i) (point T) :=
    (hder.clm_apply (Ζap i).continuous.continuousAt).smul continuousAt_const
  unfold moment
  fun_prop

noncomputable def coefficients (A : Set (Ζa n)) (L : ℝ) :
    Ambient n → Matrix (Ζba n) (Ζba n) ℝ := Ζbz (moment mu A) L

noncomputable def drift (A : Set (Ζa n)) (L : ℝ) (x : Ambient n) : Ambient n :=
  acceleration (coefficients mu A L) Ζbb x +
    Ζha (1 - L • moment mu A x) (((Fintype.card n : ℝ) - 2) / 2) x

theorem Ζei (A : Set (Ζa n)) (L : ℝ)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (i j : Ζba n) :
    ContinuousAt (fun x => coefficients mu A L x i j) (point T) :=
  Ζgn (moment mu A) L _ (Ζhs mu A T) i j

theorem Ζon (A : Set (Ζa n)) (L : ℝ)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    ContinuousAt (drift mu A L) (point T) := by
  have hc := Ζei mu A L T
  have hm (i j : n) : ContinuousAt (fun x => moment mu A x i j) (point T) :=
    (Ζjc i j).continuousAt.comp (Ζhs mu A T)
  unfold drift acceleration Ζha Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem variable_source (A B : Set (Ζa n))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (q p k rho L : ℝ)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n)
    (hrho : 0 ≤ rho) (hL : 0 ≤ L)
    (hcoefficient : 2 * rho ≤ ((Fintype.card n : ℝ) - 2) * L *
      Contact.slope p k rho (primal mu A (point T)))
    (hsmall : L * ‖moment mu A (point T)‖ ≤ 1 / 2) :
    rho / 2 * ‖moment mu A (point T)‖ ^ 2 ≤
      op (coefficients mu A L) (fun i x => Ζbb i x) (drift mu A L)
        (contact mu A B q p k rho) (point T) := by
  have hh := actual_full_source mu A B hA hB q p k rho L T hrho hL hcoefficient
    (by simpa only [moment_point mu A hA T] using hsmall)
  simpa only [op, drift, acceleration, coefficients, Ζbz, moment_point mu A hA T] using hh

omit [Nonempty n] [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)] in

theorem Ζew (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    ∀ᶠ x in 𝓝 (point T), ∃ U : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n, point U = x := by
  have hT : Ζk (point T) ∈ Regularity.Ζep := by
    rw [Ζbc]
    exact Regularity.Ζhh T
  have hh := (Ζk (n := n)).continuous.continuousAt.preimage_mem_nhds
    (Regularity.Ζfh.mem_nhds hT)
  filter_upwards [hh] with x hx
  obtain ⟨u, hu⟩ := hx
  refine ⟨ContinuousLinearEquiv.ofUnit u, ?_⟩
  apply Ζk.injective
  rw [Ζbc]
  exact hu

theorem local_source_at_isotropic (A B : Set (Ζa n))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (q p k rho : ℝ)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n)
    (hn : (2 : ℝ) < Fintype.card n) (hrho : 0 < rho)
    (hslope : 0 < Contact.slope p k rho (primal mu A (point T)))
    (hiso : moment mu A (point T) = 0) :
    ∃ L > 0, ∀ᶠ x in 𝓝 (point T),
      (coefficients mu A L x).PosDef ∧ ContDiffAt ℝ 2 (contact mu A B q p k rho) x ∧
      rho / 2 * ‖moment mu A x‖ ^ 2 ≤
        op (coefficients mu A L) (fun i y => Ζbb i y) (drift mu A L)
          (contact mu A B q p k rho) x := by
  let d := (Fintype.card n : ℝ) - 2
  let s := Contact.slope p k rho (primal mu A (point T))
  have hd : 0 < d := sub_pos.mpr hn
  have hs : 0 < s := hslope
  let L := 4 * rho / (d * s)
  have hL : 0 < L := by dsimp [L]; positivity
  have hval : d * L * s = 4 * rho := by
    dsimp [L]
    field_simp
  have hgap : 2 * rho < d * L * s := by rw [hval]; linarith
  have ha := (Ζak mu A T).continuousAt
  have hc : ContinuousAt (fun x => d * L * Contact.slope p k rho (primal mu A x)) (point T) := by
    unfold Contact.slope
    fun_prop
  have hnearC : ∀ᶠ x in 𝓝 (point T), 2 * rho < d * L * Contact.slope p k rho (primal mu A x) :=
    hc.eventually (eventually_gt_nhds hgap)
  have hm : ContinuousAt (fun x => L * ‖moment mu A x‖) (point T) :=
    continuousAt_const.mul (Ζhs mu A T).norm
  have hsmall : L * ‖moment mu A (point T)‖ < 1 / 2 := by rw [hiso]; norm_num
  have hnearM := hm.eventually (eventually_lt_nhds hsmall)
  refine ⟨L, hL, ?_⟩
  filter_upwards [Ζew T, hnearC, hnearM] with x hx hcx hmx
  obtain ⟨U, rfl⟩ := hx
  refine ⟨Ζdl (moment mu A) L _ hL.le hmx.le,
    Ζbr mu A B q p k rho U, ?_⟩
  exact variable_source mu A B hA hB q p k rho L U hrho.le hL.le hcx.le hmx.le

end ShadowVerification.MomentField

end

section

open Set Filter
open scoped Topology

namespace ShadowVerification.Nonisotropy
open Elliptic

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ProperSpace E] [NormedAddCommGroup F] [Fintype ι]

theorem Ζex
    (V : ι → E → E) (b : E → E) (u : E → ℝ) (G : E → F) (x₀ : E)
    (R lam C B c : ℝ) (hR : 0 < R) (hlam : 0 < lam)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hcpos : 0 < c) (hu : Continuous u)
    (hmax : ∀ x, ‖x - x₀‖ < R → u x ≤ u x₀)
    (hsmooth : ∀ x, ‖x - x₀‖ < R → ∀ v : E,
      ContDiffAt ℝ 2 (fun t : ℝ => u (x + t • v)) 0)
    (hsource : ∀ x, ‖x - x₀‖ < R → c * ‖G x‖ ^ 2 ≤ Ζas V b u x)
    (hell : ∀ x, ‖x - x₀‖ < R → ∀ v : E,
      lam * ‖v‖ ^ 2 ≤ ∑ i, (inner ℝ v (V i x)) ^ 2)
    (htrace : ∀ x, ‖x - x₀‖ < R → (∑ i, ‖V i x‖ ^ 2) ≤ C)
    (hdrift : ∀ x, ‖x - x₀‖ < R → ‖b x‖ ≤ B) :
    ∀ x, ‖x - x₀‖ < R / 4 → u x = u x₀ ∧ G x = 0 := by
  have hsub : ∀ x, ‖x - x₀‖ < R → 0 ≤ Ζas V b u x :=
    fun x hx => (mul_nonneg hcpos.le (sq_nonneg _)).trans (hsource x hx)
  have hconst := local_strong_maximum V b u x₀ R lam C B hR hlam hC hB
    hu hmax hsmooth hsub hell htrace hdrift
  intro x hx
  refine ⟨hconst x hx, ?_⟩
  have hxR : ‖x - x₀‖ < R := by linarith
  have hm : IsLocalMax u x := by
    have hopen : IsOpen {y : E | ‖y - x₀‖ < R} :=
      isOpen_lt (show Continuous (fun y : E => ‖y - x₀‖) by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hxR] with y hy
    change u y ≤ u x
    rw [hconst x hx]
    exact hmax y hy
  have hnonpos := Ζla V b hu.continuousAt hm
  have hsq : ‖G x‖ ^ 2 ≤ 0 := by
    by_contra! hp
    have hp' := mul_pos hcpos hp
    have hn := (hsource x hxR).trans hnonpos
    linarith
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (G x)])

omit [ProperSpace E] in

theorem Ζiw
    (a : E → ℝ) (x₀ : E) (r : ℝ) (hr : 0 < r)
    (ha : DifferentiableOn ℝ a (Metric.ball x₀ r))
    (hd : ∀ x ∈ Metric.ball x₀ r, fderiv ℝ a x = 0) :
    a =ᶠ[𝓝 x₀] (fun _ => a x₀) := by
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
  exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball x₀ r).isPreconnected ha (fun y hy => hd y hy)
    hx (Metric.mem_ball_self hr)





end ShadowVerification.Nonisotropy

end

section

open Matrix Filter Set
open scoped BigOperators Topology
namespace ShadowVerification.WeightedLocal
open WeightedFrame WeightedEllipticity

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] [Nontrivial E]

omit [DecidableEq ι] in

theorem local_coefficient_bounds
    (A : E → Matrix ι ι ℝ) (V : ι → E → E) (b : E → E) (x₀ : E)
    (hA : ∀ i j, ContinuousAt (fun x => A x i j) x₀)
    (hV : ∀ i, ContinuousAt (V i) x₀) (hb : ContinuousAt b x₀)
    (hpos : (A x₀).PosDef)
    (hspan : ∀ v : E, (∀ i, inner ℝ v (V i x₀) = 0) → v = 0) :
    ∃ lam > 0, ∃ C ≥ 0, ∃ B ≥ 0, ∀ᶠ x in 𝓝 x₀,
      (∀ v : E, lam * ‖v‖ ^ 2 ≤ symbol A V x v) ∧
      (∑ i, ∑ j, A x i j * inner ℝ (V i x) (V j x)) ≤ C ∧ ‖b x‖ ≤ B := by
  obtain ⟨lam, hlam, hell⟩ := Ζfp A V x₀ hA hV hpos hspan
  let tr : E → ℝ := fun x => ∑ i, ∑ j, A x i j * inner ℝ (V i x) (V j x)
  have htr : ContinuousAt tr x₀ := by dsimp [tr]; fun_prop
  let C := |tr x₀| + 1
  let B := ‖b x₀‖ + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have htlt : tr x₀ < C := by dsimp [C]; linarith [le_abs_self (tr x₀)]
  have hblt : ‖b x₀‖ < B := by dsimp [B]; linarith
  refine ⟨lam, hlam, C, hC, B, hB, ?_⟩
  filter_upwards [hell, htr.eventually (eventually_lt_nhds htlt),
    hb.norm.eventually (eventually_lt_nhds hblt)] with x hx ht hb'
  exact ⟨hx, ht.le, hb'.le⟩

theorem Ζex {F : Type*} [NormedAddCommGroup F]
    (A : E → Matrix ι ι ℝ) (V : ι → E → E) (b : E → E)
    (u : E → ℝ) (G : E → F) (x₀ : E) (c : ℝ) (hc : 0 < c)
    (hA : ∀ i j, ContinuousAt (fun x => A x i j) x₀)
    (hV : ∀ i, ContinuousAt (V i) x₀) (hb : ContinuousAt b x₀)
    (hpos : (A x₀).PosDef)
    (hspan : ∀ v : E, (∀ i, inner ℝ v (V i x₀) = 0) → v = 0)
    (hu : Continuous u) (hmax : IsLocalMax u x₀)
    (hnear : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 u x ∧ (A x).PosSemidef ∧
      c * ‖G x‖ ^ 2 ≤ op A V b u x) :
    ∃ r > 0, ∀ x, ‖x - x₀‖ < r → u x = u x₀ ∧ G x = 0 := by
  obtain ⟨lam, hlam, C, hC, B, hB, hbounds⟩ :=
    local_coefficient_bounds A V b x₀ hA hV hb hpos hspan
  have hall := hnear.and (hmax.and hbounds)
  obtain ⟨R, hR, hr⟩ := Metric.eventually_nhds_iff.mp hall
  have hdata (x : E) (hx : ‖x - x₀‖ < R) := hr (by simpa only [dist_eq_norm] using hx)
  have hconst := Nonisotropy.Ζex
    (fun k x => directions (A x) (fun i => V i x) k) b u G x₀
    R lam C B c hR hlam hC hB hc hu
    (fun x hx => (hdata x hx).2.1) ?_ ?_ ?_ ?_ ?_
  · exact ⟨R / 4, by positivity, hconst⟩
  · intro x hx v
    have hl : ContDiff ℝ 2 (fun t : ℝ => x + t • v) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hc2 : ContDiffAt ℝ 2 u (x + (0 : ℝ) • v) := by
      simpa using (hdata x hx).1.1
    exact hc2.comp 0 hl.contDiffAt
  · intro x hx
    rw [← op_eq_frameOp A V b u x (hdata x hx).1.2.1 (hdata x hx).1.1]
    exact (hdata x hx).1.2.2
  · intro x hx v
    rw [directions_symbol (A x) (hdata x hx).1.2.1]
    exact (hdata x hx).2.2.1 v
  · intro x hx
    rw [directions_trace (A x) (hdata x hx).1.2.1]
    exact (hdata x hx).2.2.2.1
  · intro x hx
    exact (hdata x hx).2.2.2.2

end ShadowVerification.WeightedLocal

end

section

open Matrix Filter Set
open scoped BigOperators Topology
namespace ShadowVerification.WeightedOpen
open WeightedFrame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem continuous_extension_near (u : E → ℝ) (x₀ : E)
    (hu : ∀ᶠ x in 𝓝 x₀, ContinuousAt u x) :
    ∃ v : E → ℝ, Continuous v ∧ v =ᶠ[𝓝 x₀] u := by
  obtain ⟨R, hR, hr⟩ := Metric.eventually_nhds_iff.mp hu
  let s := Metric.closedBall x₀ (R / 2)
  have hc : ContinuousOn u s := by
    intro x hx
    have hxR : dist x x₀ < R := by
      have hh : dist x x₀ ≤ R / 2 := hx
      linarith
    exact (hr hxR).continuousWithinAt
  let f : C(s, ℝ) := ⟨fun x => u x, hc.domRestrict⟩
  obtain ⟨v, hv⟩ := f.exists_restrict_eq Metric.isClosed_closedBall
  refine ⟨v, v.continuous, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x₀ (half_pos hR)] with x hx
  have hxs : x ∈ s := Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx).le
  exact congrArg (fun g : C(s, ℝ) => g ⟨x, hxs⟩) hv

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [ProperSpace E] [Nontrivial E]

theorem Ζfr {F : Type*} [NormedAddCommGroup F]
    (A : E → Matrix ι ι ℝ) (V : ι → E → E) (b : E → E)
    (u : E → ℝ) (G : E → F) (x₀ : E) (c : ℝ) (hc : 0 < c)
    (hA : ∀ i j, ContinuousAt (fun x => A x i j) x₀)
    (hV : ∀ i, ContinuousAt (V i) x₀) (hb : ContinuousAt b x₀)
    (hpos : (A x₀).PosDef)
    (hspan : ∀ v : E, (∀ i, inner ℝ v (V i x₀) = 0) → v = 0)
    (hmax : IsLocalMax u x₀)
    (hnear : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 u x ∧ (A x).PosSemidef ∧
      c * ‖G x‖ ^ 2 ≤ op A V b u x) :
    ∀ᶠ x in 𝓝 x₀, u x = u x₀ ∧ G x = 0 := by
  obtain ⟨v, hv, heq⟩ := continuous_extension_near u x₀
    (hnear.mono fun x hx => hx.1.continuousAt)
  have hnearV : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 2 v x ∧ (A x).PosSemidef ∧
      c * ‖G x‖ ^ 2 ≤ op A V b v x := by
    filter_upwards [hnear, heq.eventuallyEq_nhds] with x hx he
    refine ⟨hx.1.congr_of_eventuallyEq he, hx.2.1, ?_⟩
    have hop : op A V b v x = op A V b u x := by
      unfold op
      rw [he.fderiv_eq, he.fderiv.fderiv_eq]
    rw [hop]
    exact hx.2.2
  obtain ⟨r, hr, hrv⟩ := WeightedLocal.Ζex
    A V b v G x₀ c hc hA hV hb hpos hspan hv (hmax.congr heq.symm) hnearV
  filter_upwards [heq, Metric.ball_mem_nhds x₀ hr] with x hx hball
  have hh := hrv x (by simpa only [Metric.mem_ball, dist_eq_norm] using hball)
  exact ⟨by simpa only [hx, heq.self_of_nhds] using hh.1, hh.2⟩

end ShadowVerification.WeightedOpen

end

section

open Matrix Set MeasureTheory Filter
open scoped BigOperators Topology Matrix.Norms.Frobenius
namespace ShadowVerification.ActualLocal
open ActualContact ContactOperator FullFrame Coordinates Spherical Projective AmbientArea Integrated
open MomentField WeightedFrame
open _root_.ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem Ζam : point (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n)) =
    base (n := n) := by
  apply Ζk.injective
  rw [Ζbc, coordinate_base]
  rfl

omit [DecidableEq n] in
theorem Ζfs (x : Ζa n) :
    action (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n)) x = x := by
  apply Subtype.ext
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)

variable [Nonempty n] [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

theorem moment_base (A : Set (Ζa n)) (hA : MeasurableSet A) :
    moment mu A (base (n := n)) = Paired.Ζf mu A := by
  rw [← Ζam, moment_point mu A hA]
  have he : action (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n)) = id :=
    funext Ζfs
  rw [he, image_id]

theorem isotropic_contact_maximum (A B : Set (Ζa n))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (q p k rho : ℝ)
    (hn : (2 : ℝ) < Fintype.card n) (hrho : 0 < rho)
    (hslope : 0 < Contact.slope p k rho (primal mu A (base (n := n))))
    (hiso : Paired.Ζf mu A = 0)
    (hmax : IsLocalMax (contact mu A B q p k rho) (base (n := n))) :
    ∀ᶠ x in 𝓝 (base (n := n)),
      contact mu A B q p k rho x = contact mu A B q p k rho base ∧ moment mu A x = 0 := by
  let T := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n)
  have hp : point T = base := Ζam
  obtain ⟨L, hL, hnear⟩ := local_source_at_isotropic mu A B hA hB q p k rho T hn hrho
    (by simpa only [hp] using hslope) (by rw [hp, moment_base mu A hA, hiso])
  rw [hp] at hnear
  apply WeightedOpen.Ζfr
    (coefficients mu A L) (fun i x => Ζbb i x) (drift mu A L)
    (contact mu A B q p k rho) (moment mu A) base (rho / 2) (half_pos hrho)
  · intro i j
    simpa only [hp] using Ζei mu A L T i j
  · intro i
    exact (Ζbb i).continuous.continuousAt
  · simpa only [hp] using Ζon mu A L T
  · exact hnear.self_of_nhds.1
  · exact Ζfj
  · exact hmax
  · filter_upwards [hnear] with x hx
    exact ⟨hx.2.1, hx.1.posSemidef, hx.2.2⟩

end ShadowVerification.ActualLocal

end

section

open Matrix Set MeasureTheory Filter
open scoped Topology BigOperators Matrix.Norms.Frobenius
namespace ShadowVerification.ProfileContact
open Spherical Profile ProfileSupport ActualContact ActualLocal AmbientArea FullFrame Integrated
open _root_.ShadowVerification.Dual

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem dual_identity : dualEquiv (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n)) =
    ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n) := by
  symm
  apply DualFlow.Ζnz
  intro x y
  rfl

variable [Nonempty n] [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

theorem Ζdm (A : Set (Ζa n)) (hA : MeasurableSet A) :
    primal mu A (base (n := n)) = area mu A := by
  rw [← Ζam, Ζcy mu A hA]
  have he : action (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n)) = id :=
    funext Ζfs
  simp only [Ζd, he, image_id]

theorem dual_base (B : Set (Ζa n)) (hB : MeasurableSet B) :
    dual mu B (base (n := n)) = area mu B := by
  rw [← Ζam, Ζfq mu B hB, dual_identity]
  have he : action (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n)) = id :=
    funext Ζfs
  simp only [Ζd, he, image_id]

theorem optimal_contact_value (p : ℝ) (A B : Set (Ζa n))
    (h : Ζx mu p A B) (k rho : ℝ) :
    contact mu A B (profile mu p) p k rho (base (n := n)) = 1 := by
  rw [contact, Ζdm mu A h.measurable_left, dual_base mu B h.measurable_right,
    h.mass_left, support_at_center, h.mass_right]
  ring

theorem Ζks (p : ℝ) (A B : Set (Ζa n))
    (h : Ζx mu p A B) (k rho : ℝ)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n)
    (hlower : Contact.support (profile mu p) p k rho (primal mu A (point T)) ≤
      profile mu (primal mu A (point T))) :
    contact mu A B (profile mu p) p k rho (point T) ≤ 1 := by
  have hf := Ζpm mu A B h.measurable_left h.measurable_right
    h.antipodal_left h.avoids T
  rw [Ζcy mu A h.measurable_left] at hlower
  rw [contact, Ζcy mu A h.measurable_left, Ζfq mu B h.measurable_right]
  linarith

theorem Ζey (p : ℝ) (A B : Set (Ζa n))
    (h : Ζx mu p A B) (k rho : ℝ)
    (hlower : ∀ᶠ s in 𝓝 p, Contact.support (profile mu p) p k rho s ≤ profile mu s) :
    IsLocalMax (contact mu A B (profile mu p) p k rho) (base (n := n)) := by
  have ha : ContinuousAt (primal mu A) (base (n := n)) := by
    simpa only [Ζam] using
      (Ζak mu A (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n))).continuousAt
  have ht : Tendsto (primal mu A) (𝓝 (base (n := n))) (𝓝 p) := by
    simpa only [Ζdm mu A h.measurable_left, h.mass_left] using ha.tendsto
  have hpoints : ∀ᶠ x in 𝓝 (base (n := n)),
      ∃ T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n, point T = x := by
    simpa only [Ζam] using
      MomentField.Ζew (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n))
  change ∀ᶠ x in 𝓝 (base (n := n)),
    contact mu A B (profile mu p) p k rho x ≤ contact mu A B (profile mu p) p k rho base
  rw [optimal_contact_value mu p A B h k rho]
  filter_upwards [hpoints, ht.eventually hlower] with x hx hsupport
  obtain ⟨T, rfl⟩ := hx
  exact Ζks mu p A B h k rho T hsupport

theorem Ζgo (p : ℝ) (A B : Set (Ζa n))
    (h : Ζx mu p A B) (k rho eps : ℝ)
    (hexp : Ζi (profile mu) p k rho) (heps : 0 < eps) :
    IsLocalMax (contact mu A B (profile mu p) p k (rho + eps)) (base (n := n)) :=
  Ζey mu p A B h k (rho + eps)
    (Ζhj (profile mu) p k rho hexp eps heps)


theorem Ζip (p : ℝ) (A : Set (Ζa n))
    (hA : Ζac mu p A) (k rho : ℝ)
    (hexp : Ζi (profile mu) p k rho)
    (hk : 0 < k) (hn : (2 : ℝ) < Fintype.card n)
    (hiso : Paired.Ζf mu A = 0) :
    ∀ᶠ x in 𝓝 (base (n := n)), MomentField.moment mu A x = 0 := by
  obtain ⟨rho₀, hrho₀, _, hlower⟩ := positive_lower_support (profile mu) p k rho hexp
  have hmax := Ζey mu p A (Ζao mu A)
    (Ζin mu p A hA) k rho₀ hlower
  have hslope : 0 < Contact.slope p k rho₀ (primal mu A (base (n := n))) := by
    rw [Ζdm mu A hA.measurable, hA.mass, Ζlr]
    exact hk
  have hh := isotropic_contact_maximum mu A (Ζao mu A) hA.measurable
    (Ζav mu A) (profile mu p) p k rho₀ hn
    hrho₀ hslope hiso hmax
  exact hh.mono fun _ hx => hx.2

end ShadowVerification.ProfileContact

end

section

open Matrix Set MeasureTheory Filter
open scoped BigOperators Topology Matrix.Norms.Frobenius
namespace ShadowVerification.LocalArea
open FullFrame Coordinates Spherical Projective AmbientArea Integrated ActualContact
open _root_.ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

omit [Nonempty n] [BorelSpace (EuclideanSpace ℝ n)] [mu.IsAddHaarMeasure] in

theorem Ζlg (A : Set (Ζa n)) (x : Ambient n)
    (i : Ζm n) :
    fderiv ℝ (primal mu A) x (Ζap i x) =
      pairing (frame (Ζe (n := n)) i) (MomentField.moment mu A x) := by
  classical
  rw [MomentField.moment, Ζgd]
  simp only [Ζck]
  have h := Ζbf (n := n)
  unfold Frame.Ζaj at h
  simp_rw [h]
  simp

omit [Nonempty n] [BorelSpace (EuclideanSpace ℝ n)] [mu.IsAddHaarMeasure] in
theorem symmetric_derivative_zero (A : Set (Ζa n)) (x : Ambient n)
    (hz : MomentField.moment mu A x = 0) (i : Ζm n) :
    fderiv ℝ (primal mu A) x (Ζap i x) = 0 := by
  rw [Ζlg, hz]
  simp [pairing]

theorem primal_skew_flow (A : Set (Ζa n)) (hA : MeasurableSet A)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n)
    (H : Matrix n n ℝ) (hH : star (operator H) = -operator H) (t : ℝ) :
    primal mu A (flow (Ζh H) (point T) t) = primal mu A (point T) := by
  simp only [Ζiv, Ζcy mu A hA]
  exact Invariance.Ζds mu A hA T (operator H) hH t

theorem primal_scalar_flow (A : Set (Ζa n)) (hA : MeasurableSet A)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (t : ℝ) :
    primal mu A (flow (Ζh 1) (point T) t) = primal mu A (point T) := by
  simp only [Ζiv, Ζcy mu A hA, operator_one]
  simpa only [one_smul] using Invariance.Ζdf mu A hA T 1 t

theorem extra_primal_flow (A : Set (Ζa n)) (hA : MeasurableSet A)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (i : Ζgz n) (t : ℝ) :
    primal mu A (flow (Ζh (generator (.inr i))) (point T) t) =
      primal mu A (point T) := by
  cases i with
  | inl ij =>
    exact primal_skew_flow mu A hA T _
      (ContactInvariance.Ζlc ij.1 ij.2) t
  | inr u => exact primal_scalar_flow mu A hA T t

theorem extra_derivative_zero (A : Set (Ζa n)) (hA : MeasurableSet A)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) (i : Ζgz n) :
    fderiv ℝ (primal mu A) (point T) (Ζh (generator (.inr i)) (point T)) = 0 := by
  have ha := (Ζak mu A T).differentiableAt (by norm_num)
  rw [← Curves.Ζaa _ _ _ ha, ← Curves.Ζev _ _ _ ha]
  simp_rw [extra_primal_flow mu A hA]
  exact deriv_const _ _

theorem Ζoo (A : Set (Ζa n)) (hA : MeasurableSet A)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n)
    (hz : MomentField.moment mu A (point T) = 0) (i : Ζba n) :
    fderiv ℝ (primal mu A) (point T) (Ζh (generator i) (point T)) = 0 := by
  cases i with
  | inl j => exact symmetric_derivative_zero mu A (point T) hz j
  | inr j => exact extra_derivative_zero mu A hA T j

omit [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)] in

theorem Ζly :
    ∀ᶠ x in 𝓝 (base (n := n)), ∀ d : Ambient n →L[ℝ] ℝ,
      (∀ i : Ζba n, d (Ζh (generator i) x) = 0) → d = 0 := by
  obtain ⟨lam, hlam, hnear⟩ := FullWeight.Ζmr
    (fun _ : Ambient n => (0 : Matrix n n ℝ)) 0 continuousAt_const (by norm_num) (by norm_num)
  filter_upwards [hnear] with x hx d hd
  let v := (InnerProductSpace.toDual ℝ (Ambient n)).symm d
  have hv (i : Ζba n) : inner ℝ v (Ζh (generator i) x) = 0 := by
    rw [InnerProductSpace.toDual_symm_apply]
    exact hd i
  have hb := hx v
  simp only [WeightedEllipticity.symbol, hv, dotProduct, zero_mul, Finset.sum_const_zero] at hb
  have hn : v = 0 := by
    have : ‖v‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])
  apply (InnerProductSpace.toDual ℝ (Ambient n)).symm.injective
  simpa only [map_zero] using hn

theorem Ζif (A : Set (Ζa n))
    (hA : MeasurableSet A)
    (hz : ∀ᶠ x in 𝓝 (base (n := n)), MomentField.moment mu A x = 0) :
    ∀ᶠ x in 𝓝 (base (n := n)),
      DifferentiableAt ℝ (primal mu A) x ∧ fderiv ℝ (primal mu A) x = 0 := by
  have hp : ∀ᶠ x in 𝓝 (base (n := n)),
      ∃ T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n, point T = x := by
    simpa only [ActualLocal.Ζam] using
      MomentField.Ζew (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n))
  filter_upwards [hp, hz, Ζly (n := n)] with x hx hxz hsep
  obtain ⟨T, rfl⟩ := hx
  exact ⟨(Ζak mu A T).differentiableAt (by norm_num),
    hsep _ (Ζoo mu A hA T hxz)⟩

theorem Ζlh (A : Set (Ζa n)) (hA : MeasurableSet A)
    (hz : ∀ᶠ x in 𝓝 (base (n := n)), MomentField.moment mu A x = 0) :
    primal mu A =ᶠ[𝓝 (base (n := n))] (fun _ => area mu A) := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    (Ζif mu A hA hz)
  have hc := Nonisotropy.Ζiw (primal mu A) base r hr
    (fun x hx => (hb hx).1.differentiableWithinAt) (fun x hx => (hb hx).2)
  simpa only [ProfileContact.Ζdm mu A hA] using hc

theorem Ζht (p : ℝ) (A : Set (Ζa n))
    (hA : Profile.Ζac mu p A) (k rho : ℝ)
    (hexp : ProfileSupport.Ζi (Profile.profile mu) p k rho)
    (hk : 0 < k) (hn : (2 : ℝ) < Fintype.card n) (hiso : Paired.Ζf mu A = 0) :
    primal mu A =ᶠ[𝓝 (base (n := n))] (fun _ => p) := by
  have hc := Ζlh mu A hA.measurable
    (ProfileContact.Ζip mu p A hA k rho hexp hk hn hiso)
  simpa only [hA.mass] using hc

end ShadowVerification.LocalArea

end

section

open Set Filter MeasureTheory Metric
open scoped Topology
namespace ShadowVerification.CompressionAnalytic

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

theorem Ζop (nu : Measure X) [IsFiniteMeasure nu]
    (U : Set ℂ) (hU : IsOpen U) (F D : ℂ → X → ℂ)
    (hF : ContinuousOn (fun z : ℂ × X => F z.1 z.2) (U ×ˢ univ))
    (hD : ContinuousOn (fun z : ℂ × X => D z.1 z.2) (U ×ˢ univ))
    (hd : ∀ z ∈ U, ∀ x, HasDerivAt (fun w => F w x) (D z x) z)
    (z : ℂ) (hz : z ∈ U) :
    HasDerivAt (fun w => ∫ x, F w x ∂nu) (∫ x, D z x ∂nu) z := by
  obtain ⟨r, hr, hsub, C, hC⟩ := Parametric.Ζhp U hU D hD z hz
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := ball z r) (bound := fun _ => C) (ball_mem_nhds z hr) ?_ ?_ ?_ ?_
    (integrable_const C) ?_).2
  · filter_upwards [hU.mem_nhds hz] with w hw
    exact (Parametric.Ζcj U F hF w hw).aestronglyMeasurable
  · exact (Parametric.Ζcj U F hF z hz).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (Parametric.Ζcj U D hD z hz).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun x w hw => hC w hw x)
  · exact Filter.Eventually.of_forall (fun x w hw => hd w (hsub hw) x)

def Ζdi : Set ℂ := {z | 0 < z.re}

theorem Ζld : IsOpen Ζdi :=
  isOpen_lt continuous_const Complex.continuous_re

theorem Ζft (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (z : ℂ) (hz : z ∈ Ζdi) :
    (a : ℂ) + z * (b : ℂ) ∈ Complex.slitPlane := by
  apply Or.inl
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  change 0 < z.re at hz
  by_cases ha0 : a = 0
  · rw [ha0]
    exact add_pos_of_nonneg_of_pos (by norm_num) (mul_pos hz (by linarith))
  · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne ha (Ne.symm ha0)) (mul_nonneg hz.le hb)

theorem Ζlz (nu : Measure X) [IsFiniteMeasure nu]
    (a b : X → ℝ) (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) (hab : ∀ x, 0 < a x + b x)
    (c : ℂ) :
    AnalyticOnNhd ℂ (fun z => ∫ x, ((a x : ℂ) + z * (b x : ℂ)) ^ c ∂nu)
      Ζdi := by
  let F := fun z : ℂ => fun x : X => ((a x : ℂ) + z * (b x : ℂ)) ^ c
  let D := fun z : ℂ => fun x : X => c * ((a x : ℂ) + z * (b x : ℂ)) ^ (c - 1) * (b x : ℂ)
  have hbase : Continuous (fun z : ℂ × X => (a z.2 : ℂ) + z.1 * (b z.2 : ℂ)) := by
    fun_prop
  have hcut : ∀ z ∈ Ζdi ×ˢ (univ : Set X),
      (a z.2 : ℂ) + z.1 * (b z.2 : ℂ) ∈ Complex.slitPlane :=
    fun z hz => Ζft (a z.2) (b z.2)
      (ha0 _) (hb0 _) (hab _) z.1 hz.1
  have hF : ContinuousOn (fun z : ℂ × X => F z.1 z.2) (Ζdi ×ˢ univ) :=
    hbase.continuousOn.cpow_const hcut
  have hD : ContinuousOn (fun z : ℂ × X => D z.1 z.2) (Ζdi ×ˢ univ) :=
    (continuousOn_const.mul (hbase.continuousOn.cpow_const hcut)).mul
      (Complex.continuous_ofReal.comp (hb.comp continuous_snd)).continuousOn
  apply DifferentiableOn.analyticOnNhd _ Ζld
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply (Ζop nu Ζdi Ζld F D hF hD ?_ z hz).differentiableAt
  intro w hw x
  simpa only [F, D, mul_one, one_mul, zero_add, Pi.add_apply, id_eq] using
    ((hasDerivAt_const w (a x : ℂ)).add
      ((hasDerivAt_id w).mul_const (b x : ℂ))).cpow_const
        (Ζft (a x) (b x) (ha0 x) (hb0 x) (hab x) w hw)

theorem Ζoq (nu : Measure X) [IsFiniteMeasure nu]
    (a b : X → ℝ) (ha : Continuous a) (hb : Continuous b)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x) (hab : ∀ x, 0 < a x + b x)
    (c : ℝ) :
    AnalyticOnNhd ℝ (fun t => ∫ x, (a x + t * b x) ^ c ∂nu) (Ioi 0) := by
  intro t ht
  have hc := Ζlz nu a b ha hb ha0 hb0 hab (c : ℂ)
    (t : ℂ) ht
  have hre := (Complex.reCLM.analyticAt _).comp
    ((hc.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t))
  apply hre.congr
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  have hp (x : X) : 0 ≤ a x + s * b x := add_nonneg (ha0 x) (mul_nonneg hs.le (hb0 x))
  change (∫ x, ((a x : ℂ) + (s : ℂ) * (b x : ℂ)) ^ (c : ℂ) ∂nu).re =
    ∫ x, (a x + s * b x) ^ c ∂nu
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_cpow (hp _)]
  rw [integral_complex_ofReal, Complex.ofReal_re]

end ShadowVerification.CompressionAnalytic

end

section

open Set MeasureTheory Filter
open scoped Topology
namespace ShadowVerification.Compression
open Spherical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def Ζc (e : Sphere E) : E →L[ℝ] E :=
  (innerSL ℝ (e : E)).smulRight (e : E)

theorem Ζcz (e : Sphere E) (x : E) :
    Ζc e x = inner ℝ (e : E) x • (e : E) := rfl

theorem Ζma (e : Sphere E) : inner ℝ (e : E) (e : E) = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp e.property, one_pow]

theorem Ζej (e : Sphere E) (x : E) :
    Ζc e (Ζc e x) = Ζc e x := by
  simp only [Ζcz, real_inner_smul_right, Ζma, mul_one]

theorem Ζic (e : Sphere E) (x : E) :
    inner ℝ (Ζc e x) (x - Ζc e x) = 0 := by
  simp only [Ζcz, real_inner_smul_left, inner_sub_right,
    real_inner_smul_right, Ζma, mul_one, sub_self]

noncomputable def dilation (e : Sphere E) (s : ℝ) : E →L[ℝ] E :=
  Ζc e + s • (1 - Ζc e)

theorem Ζbv (e : Sphere E) (s : ℝ) (x : E) :
    dilation e s x = Ζc e x + s • (x - Ζc e x) := rfl

theorem projection_dilation (e : Sphere E) (s : ℝ) (x : E) :
    Ζc e (dilation e s x) = Ζc e x := by
  rw [Ζbv, map_add, map_smul, map_sub, Ζej]
  simp

theorem dilation_comp (e : Sphere E) (s r : ℝ) (x : E) :
    dilation e s (dilation e r x) = dilation e (s * r) x := by
  rw [Ζbv, projection_dilation, Ζbv, Ζbv]
  module

theorem Ζmb (e : Sphere E) : dilation e 1 = 1 := by
  ext x
  simp [Ζbv]

noncomputable def Ζdd (e : Sphere E) (s : ℝ) (hs : s ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (dilation e s) (dilation e s⁻¹)
    (fun x => by rw [dilation_comp, inv_mul_cancel₀ hs, Ζmb]; rfl)
    (fun x => by rw [dilation_comp, mul_inv_cancel₀ hs, Ζmb]; rfl)

theorem dilationEquiv_coe (e : Sphere E) (s : ℝ) (hs : s ≠ 0) :
    (Ζdd e s hs : E →L[ℝ] E) = dilation e s := rfl

noncomputable def Ζw (e : Sphere E) (t : ℝ) : E →L[ℝ] E :=
  dilation e (Real.sqrt t)

noncomputable def Ζbd (e : Sphere E) (t : ℝ) (ht : 0 < t) : E ≃L[ℝ] E :=
  Ζdd e (Real.sqrt t) (Real.sqrt_pos.mpr ht).ne'


theorem Ζjd (e : Sphere E) : Ζw e 1 = 1 := by
  simp only [Ζw, Real.sqrt_one, Ζmb]

theorem Ζmc (e : Sphere E) : Continuous (Ζw e) := by
  unfold Ζw dilation
  fun_prop

theorem Ζmy (e : Sphere E) (x : E) (t : ℝ) (ht : 0 ≤ t) :
    ‖Ζw e t x‖ ^ 2 =
      ‖Ζc e x‖ ^ 2 + t * ‖x - Ζc e x‖ ^ 2 := by
  rw [Ζw, Ζbv, norm_add_sq_real,
    real_inner_smul_right, Ζic, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht]
  ring

theorem projection_sq_sum (e x : Sphere E) :
    ‖Ζc e (x : E)‖ ^ 2 + ‖(x : E) - Ζc e (x : E)‖ ^ 2 = 1 := by
  have h := Ζmy e (x : E) 1 zero_le_one
  rw [Ζjd, one_apply_eq_self,
    mem_sphere_zero_iff_norm.mp x.property, one_pow, one_mul] at h
  exact h.symm

theorem compression_density (e x : Sphere E) (N : ℕ) (t : ℝ) (ht : 0 < t) :
    ‖Ζw e t (x : E)‖⁻¹ ^ N =
      (‖Ζc e (x : E)‖ ^ 2 + t * ‖(x : E) - Ζc e (x : E)‖ ^ 2)
        ^ (-(N : ℝ) / 2) := by
  rw [← Ζmy e (x : E) t ht.le]
  calc
    _ = ‖Ζw e t (x : E)‖ ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
    _ = (‖Ζw e t (x : E)‖ ^ 2) ^ (-(N : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      push_cast
      ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Ζgb (nu : Measure (Sphere E)) [IsFiniteMeasure nu]
    (e : Sphere E) (N : ℕ) :
    AnalyticOnNhd ℝ
      (fun t => Regularity.Ζr nu N (Ζw e t)) (Ioi 0) := by
  let : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have ha : Continuous (fun x : Sphere E => ‖Ζc e (x : E)‖ ^ 2) := by fun_prop
  have hb : Continuous (fun x : Sphere E => ‖(x : E) - Ζc e (x : E)‖ ^ 2) := by fun_prop
  have h := CompressionAnalytic.Ζoq nu _ _ ha hb
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun x => by rw [projection_sq_sum]; exact zero_lt_one) (-(N : ℝ) / 2)
  intro t ht
  apply (h t ht).congr
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => (compression_density e x N s hs).symm)

variable [Nontrivial E] (mu : Measure E) [mu.IsAddHaarMeasure]

noncomputable def Ζl (A : Set (Sphere E)) (e : Sphere E) (t : ℝ) : ℝ :=
  Regularity.Ζcg mu A (Ζw e t)

theorem Ζef (A : Set (Sphere E)) (hA : MeasurableSet A)
    (e : Sphere E) (t : ℝ) (ht : 0 < t) :
    Ζl mu A e t = Ζd mu A (Ζbd e t ht) := by
  exact (Regularity.Ζbu mu A hA (Ζbd e t ht)).symm

theorem Ζda (A : Set (Sphere E)) (e : Sphere E) :
    AnalyticOnNhd ℝ (Ζl mu A e) (Ioi 0) := by
  intro t ht
  exact (Ζgb ((probability mu).restrict A) e (Module.finrank ℝ E) t ht).div
    (Ζgb (probability mu) e (Module.finrank ℝ E) t ht)
    (Regularity.Ζcp mu (Ζbd e t ht))

end ShadowVerification.Compression

end

section

open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace ShadowVerification.AntipodalDensity
open Spherical Antipodal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem antipode_dist (x y : Sphere E) : dist (antipode x) (antipode y) = dist x y :=
  dist_neg_neg (x : E) (y : E)

omit [InnerProductSpace ℝ E] in
theorem Ζid (e : Sphere E) (r : ℝ) :
    antipode '' closedBall e r = closedBall (antipode e) r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [mem_closedBall, antipode_dist] using hy
  · intro hx
    refine ⟨antipode x, ?_, Ζu x⟩
    have h := antipode_dist x (antipode e)
    rw [Ζu] at h
    simpa only [mem_closedBall, h] using hx

theorem Ζje (e : Sphere E) (r : ℝ) (hr : r < 1) :
    Disjoint (closedBall e r) (closedBall (antipode e) r) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hdist : dist e (antipode e) = 2 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    change ‖(e : E) - -(e : E)‖ = 2
    rw [sub_neg_eq_add, ← two_smul ℝ (e : E), norm_smul,
      mem_sphere_zero_iff_norm.mp e.property]
    norm_num
  have h := dist_triangle e x (antipode e)
  rw [hdist, dist_comm e x] at h
  have hx' := mem_closedBall.mp hx
  have hy' := mem_closedBall.mp hy
  linarith

def Ζs (e : Sphere E) (r : ℝ) : Set (Sphere E) :=
  closedBall e r ∪ closedBall (antipode e) r


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem Ζga (A : Set (Sphere E)) (hA : MeasurableSet A) :
    probability mu (antipode '' A) = probability mu A := by
  have hact : action (ContinuousLinearEquiv.neg ℝ (M := E)) = antipode := by
    funext x
    apply Subtype.ext
    change NormedSpace.normalize (-(x : E)) = -(x : E)
    rw [NormedSpace.normalize_neg,
      NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)]
  have ha := Invariance.Ζch mu A hA
    (ContinuousLinearEquiv.neg ℝ (M := E)) 1 zero_lt_one
    (fun x => by simpa only [ContinuousLinearEquiv.neg_apply, norm_neg] using
      mem_sphere_zero_iff_norm.mp x.property)
  rw [Ζd, hact] at ha
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ha

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Nontrivial E] in
theorem antipode_image_inter (A : Set (Sphere E)) (hanti : Ζg A) (D : Set (Sphere E)) :
    antipode '' (A ∩ D) = A ∩ (antipode '' D) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hyA, hyD⟩, rfl⟩
    exact ⟨hanti y hyA, ⟨y, hyD, rfl⟩⟩
  · rintro ⟨hx, y, hy, rfl⟩
    exact ⟨y, ⟨by simpa only [Ζu] using hanti _ hx, hy⟩, rfl⟩

theorem measure_doubleBall (e : Sphere E) (r : ℝ) (hr : r < 1) :
    probability mu (Ζs e r) = 2 * probability mu (closedBall e r) := by
  rw [Ζs, measure_union (Ζje e r hr) isClosed_closedBall.measurableSet,
    ← Ζid, Ζga mu _ isClosed_closedBall.measurableSet,
    two_mul]

theorem measure_inter_doubleBall (A : Set (Sphere E)) (hA : MeasurableSet A)
    (hanti : Ζg A) (e : Sphere E) (r : ℝ) (hr : r < 1) :
    probability mu (A ∩ Ζs e r) = 2 * probability mu (A ∩ closedBall e r) := by
  rw [Ζs, inter_union_distrib_left,
    measure_union ((Ζje e r hr).mono inter_subset_right inter_subset_right)
      (hA.inter isClosed_closedBall.measurableSet),
    ← Ζid, ← antipode_image_inter A hanti,
    Ζga mu _ (hA.inter isClosed_closedBall.measurableSet), two_mul]

theorem doubleBall_density_ratio (A : Set (Sphere E)) (hA : MeasurableSet A)
    (hanti : Ζg A) (e : Sphere E) (r : ℝ) (hr : r < 1) :
    probability mu (A ∩ Ζs e r) / probability mu (Ζs e r) =
      probability mu (A ∩ closedBall e r) / probability mu (closedBall e r) := by
  rw [measure_inter_doubleBall mu A hA hanti e r hr, measure_doubleBall mu e r hr]
  exact ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)

theorem Ζmd (A : Set (Sphere E)) (hA : MeasurableSet A)
    (hanti : Ζg A) (hp : area mu A < 1) :
    ∃ e : Sphere E, e ∉ A ∧
      Tendsto (fun r => probability mu (A ∩ Ζs e r) / probability mu (Ζs e r))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨e, he, hd⟩ := SphericalDensity.Ζpl mu A hA hp
  refine ⟨e, he, hd.congr' ?_⟩
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with r hr
  exact (doubleBall_density_ratio mu A hA hanti e r hr).symm

end ShadowVerification.AntipodalDensity

end

section

noncomputable section
open Set MeasureTheory Real
open scoped Topology ENNReal
namespace ShadowVerification.SphericalCaps
open Spherical Antipodal AngularNormalization CapFunctions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cap (a : Sphere E) (r : ℝ) : Set (Sphere E) :=
  {x | Real.cos r < |inner ℝ (a : E) (x : E)|}

theorem cap_antipodal (a : Sphere E) (r : ℝ) : Ζg (cap a r) := by
  intro x hx
  simpa only [cap,mem_ofPred_eq,Ζim,inner_neg_right,abs_neg] using hx

theorem cap_slice_union (a : Sphere E) (r : ℝ) :
    cap a r = slice a r ∪ antipode '' slice a r := by
  ext x
  simp only [cap,slice,mem_ofPred_eq,lt_abs,mem_union,mem_image]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · right
      refine ⟨antipode x, ?_, Ζu x⟩
      simpa only [Ζim,inner_neg_right] using h
  · rintro (h|⟨y,hy,rfl⟩)
    · exact Or.inl h
    · right
      simpa only [Ζim,inner_neg_right,neg_neg] using hy

theorem cap_slices_disjoint (a : Sphere E) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (Real.pi/2)) :
    Disjoint (slice a r) (antipode '' slice a r) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨y,hy,rfl⟩
  have hc : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,hr.1],hr.2⟩
  change Real.cos r < inner ℝ (a : E) (antipode y : E) at hx
  rw [Ζim,inner_neg_right] at hx
  change Real.cos r < inner ℝ (a : E) (y : E) at hy
  linarith

variable [MeasurableSpace E] [BorelSpace E]

theorem Ζnq (a : Sphere E) (r : ℝ) : MeasurableSet (cap a r) :=
  measurableSet_lt measurable_const (by fun_prop)

variable [FiniteDimensional ℝ E] [Nontrivial E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem Ζhk :
    MeasurePreserving (antipode (E := E)) (probability mu) (probability mu) := by
  refine ⟨Ζcb.measurable,?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply Ζcb.measurable hA]
  have he : antipode ⁻¹' A = antipode '' A := by
    ext x
    constructor
    · intro hx
      exact ⟨antipode x,hx,Ζu x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,Ζu] using hy
  rw [he,AntipodalDensity.Ζga mu A hA]

theorem Ζor (hd : 1 < Module.finrank ℝ E) (a : Sphere E)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (Real.pi/2))
    (h : ℝ → ℝ≥0∞) (hh : Measurable h) (heven : ∀ t, h (-t) = h t) :
    (∫⁻ x in cap a r, h (inner ℝ (a : E) (x : E)) ∂probability mu) =
      ENNReal.ofReal (normalizer (Module.finrank ℝ E - 2)) *
        ∫⁻ t in Ioo (0 : ℝ) r,
          ENNReal.ofReal (Real.sin t ^ (Module.finrank ℝ E - 2)) * h (Real.cos t) := by
  have ha : (∫⁻ x in antipode '' slice a r, h (inner ℝ (a : E) (x : E)) ∂probability mu) =
      ∫⁻ x in slice a r, h (inner ℝ (a : E) (x : E)) ∂probability mu := by
    have hi := (Ζhk mu).setLIntegral_comp_emb
      (Ζdt (E := E)).measurableEmbedding
      (fun x : Sphere E => h (inner ℝ (a : E) (x : E))) (slice a r)
    simpa only [Ζim,inner_neg_right,heven] using hi.symm
  have hneg : MeasurableSet (antipode '' slice a r) :=
    (Ζdt (E := E)).measurableEmbedding.measurableSet_image.mpr (slice_measurable a r)
  rw [cap_slice_union,lintegral_union hneg
    (cap_slices_disjoint a r hr),ha,← two_mul,
    lintegral_slice mu hd a r ⟨hr.1,by linarith [hr.2,Real.pi_pos]⟩ h hh,
    ← mul_assoc, sinPrimitive_pi]
  congr 1
  have hp := Ζkp (Module.finrank ℝ E - 2) (Real.pi/2)
    (by positivity) (by linarith [Real.pi_pos])
  rw [normalizer,ENNReal.ofReal_inv_of_pos hp,ENNReal.ofReal_mul (by norm_num)]
  simp only [ENNReal.ofReal_ofNat]
  rw [ENNReal.mul_inv (by simp) (by simp),← mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]

theorem cap_area (hd : 1 < Module.finrank ℝ E) (a : Sphere E)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (Real.pi/2)) :
    area mu (cap a r) = Ζar (Module.finrank ℝ E - 2) r := by
  have h := Ζor mu hd a r hr (fun _ => 1) measurable_const (fun _ => rfl)
  simp only [lintegral_one,Measure.restrict_apply_univ,mul_one] at h
  rw [Ζfi _ r hr.1 (by fun_prop)
    (fun t ht => pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
      (by linarith [ht.2,hr.2,Real.pi_pos])) _)] at h
  change (probability mu (cap a r)).toReal = _
  rw [h,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Ζcm _).le,
    ENNReal.toReal_ofReal]
  · rfl
  · apply intervalIntegral.integral_nonneg hr.1
    intro t ht
    exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1
      (by linarith [ht.2,hr.2,Real.pi_pos])) _

theorem cap_axial_moment (hd : 1 < Module.finrank ℝ E) (a : Sphere E)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (Real.pi/2)) :
    (∫ x in cap a r, (inner ℝ (a : E) (x : E)) ^ 2 ∂probability mu) =
      Ζof (Module.finrank ℝ E - 2) r := by
  have h := Ζor mu hd a r hr (fun t => ENNReal.ofReal (t^2))
    (by fun_prop) (fun t => by simp)
  have hint : Integrable (fun x : Sphere E => (inner ℝ (a : E) (x : E)) ^ 2) (probability mu) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
    (Filter.Eventually.of_forall fun x => sq_nonneg (inner ℝ (a : E) (x : E)))] at h
  have heq : (∫⁻ t in Ioo (0 : ℝ) r,
      ENNReal.ofReal (Real.sin t ^ (Module.finrank ℝ E - 2)) * ENNReal.ofReal (Real.cos t ^ 2)) =
      ENNReal.ofReal (∫ t in 0..r, Real.cos t ^ 2 * Real.sin t ^ (Module.finrank ℝ E - 2)) := by
    rw [← Ζfi _ r hr.1 (by fun_prop)
      (fun t ht => mul_nonneg (sq_nonneg _) (pow_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2,hr.2,Real.pi_pos])) _))]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
  rw [heq,← ENNReal.ofReal_mul (Ζcm _).le] at h
  have hn : 0 ≤ normalizer (Module.finrank ℝ E - 2) *
      (∫ t in 0..r, Real.cos t ^ 2 * Real.sin t ^ (Module.finrank ℝ E - 2)) := by
    apply mul_nonneg (Ζcm _).le
    apply intervalIntegral.integral_nonneg hr.1
    intro t ht
    exact mul_nonneg (sq_nonneg (Real.cos t)) (pow_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, hr.2, Real.pi_pos])) _)
  have ht := congrArg ENNReal.toReal h
  simpa only [Ζof, ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _)),
    ENNReal.toReal_ofReal hn] using ht

end ShadowVerification.SphericalCaps

end

end

section

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.LatitudeClass
open Spherical AxisCoordinates

theorem product_event_null_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace F] [BorelSpace F]
    (nu : Measure F) [nu.IsAddHaarMeasure] (N : Set ℝ) (hN : MeasurableSet N) :
    (volume.prod nu) {z : ℝ × F | z.1 / Real.sqrt (z.1 ^ 2 + ‖z.2‖ ^ 2) ∈ N} = 0 ↔
      volume (N ∩ Ioo (-1) 1) = 0 := by
  let S : Set (ℝ × F) := {z | z.1 / Real.sqrt (z.1 ^ 2 + ‖z.2‖ ^ 2) ∈ N}
  have hS : MeasurableSet S := hN.preimage (by fun_prop)
  have he : (volume.prod nu) S = 0 ↔
      ∀ᵐ v ∂nu, volume ((fun t : ℝ => t / Real.sqrt (t ^ 2 + ‖v‖ ^ 2)) ⁻¹' N) = 0 := by
    rw [Measure.prod_apply_symm hS, lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)]
    rfl
  have hn : ∀ᵐ v ∂nu, v ≠ (0 : F) := by simp [ae_iff]
  change (volume.prod nu) S = 0 ↔ _
  rw [he]
  constructor
  · intro h
    obtain ⟨v, hv, hv0⟩ := (h.and hn).exists
    exact (LatitudeCoordinate.Ζmu ‖v‖ (norm_pos_iff.mpr hv0) N).mp hv
  · intro h
    filter_upwards [hn] with v hv
    exact (LatitudeCoordinate.Ζmu ‖v‖ (norm_pos_iff.mpr hv) N).mpr h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem Ζfb (hd : 1 < Module.finrank ℝ E) (a : Sphere E)
    (N : Set ℝ) (hN : MeasurableSet N) :
    probability mu {x : Sphere E | inner ℝ (a : E) (x : E) ∈ N} = 0 ↔
      volume (N ∩ Ioo (-1) 1) = 0 := by
  let : Nontrivial (perpendicular a) := Ζbp a hd
  rw [DirectionNull.latitude_null_iff mu a N hN,
    ambient_null_iff mu a _ (hN.preimage (DirectionNull.ratio_measurable a))]
  have he : equivalence a ⁻¹' (DirectionNull.ratio a ⁻¹' N) =
      {z : ℝ × perpendicular a | z.1 / Real.sqrt (z.1 ^ 2 + ‖z.2‖ ^ 2) ∈ N} := by
    ext ⟨t,v⟩
    simp only [mem_preimage, mem_ofPred_eq, ratio_equivalence]
  rw [he]
  exact product_event_null_iff (Measure.addHaar : Measure (perpendicular a)) N hN

end ShadowVerification.LatitudeClass

end

end

section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.Trimming

variable {X : Type*} [MeasurableSpace X] (nu : Measure X) [IsFiniteMeasure nu]
  (c : X → ℝ) (hc : Measurable c)

noncomputable def Ζfn (t : ℝ) : ℝ := nu.real {x | c x ≤ t}

include hc

omit [IsFiniteMeasure nu] in
theorem Ζkt (t : ℝ) :
    Ζfn nu c t = ∫ x, (if c x ≤ t then 1 else 0 : ℝ) ∂nu := by
  classical
  symm
  exact integral_indicator_one (measurableSet_le hc measurable_const)

theorem Ζos (hnull : ∀ t, nu {x | c x = t} = 0) :
    Continuous (Ζfn nu c) := by
  classical
  rw [continuous_iff_continuousAt]
  intro t
  change ContinuousAt (fun s => Ζfn nu c s) t
  simp_rw [Ζkt nu c hc]
  apply continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
  · exact Filter.Eventually.of_forall fun s =>
      ((measurable_const.ite (measurableSet_le hc measurable_const)
        measurable_const) : Measurable (fun x => if c x ≤ s then (1 : ℝ) else 0)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by
      split_ifs <;> norm_num
  · exact integrable_const 1
  · have he : ∀ᵐ x ∂nu, c x ≠ t := by
      simpa only [ae_iff, not_not] using hnull t
    filter_upwards [he] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · apply (continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hlt] with s hs
      simp [hs.le]
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [eventually_lt_nhds hgt] with s hs
      simp [not_le.mpr hs]

theorem cutMass_tendsto_atBot : Tendsto (Ζfn nu c) atBot (𝓝 0) := by
  classical
  change Tendsto (fun s => Ζfn nu c s) _ _
  simp_rw [Ζkt nu c hc]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := nu) (l := atBot)
    (F := fun t x => if c x ≤ t then (1 : ℝ) else 0) (f := fun _ => (0 : ℝ))
    (fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun _ =>
      (measurable_const.ite (measurableSet_le hc measurable_const)
        measurable_const).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by
      split_ifs <;> norm_num)
    (integrable_const 1) ?_
  · simpa using h
  · exact Filter.Eventually.of_forall fun x => tendsto_const_nhds.congr'
      (by filter_upwards [eventually_lt_atBot (c x)] with t ht; simp [not_le.mpr ht])

theorem cutMass_tendsto_atTop :
    Tendsto (Ζfn nu c) atTop (𝓝 (nu.real univ)) := by
  classical
  change Tendsto (fun s => Ζfn nu c s) _ _
  simp_rw [Ζkt nu c hc]
  have h := tendsto_integral_filter_of_dominated_convergence (μ := nu) (l := atTop)
    (F := fun t x => if c x ≤ t then (1 : ℝ) else 0) (f := fun _ => (1 : ℝ))
    (fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun _ =>
      (measurable_const.ite (measurableSet_le hc measurable_const)
        measurable_const).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => Filter.Eventually.of_forall fun _ => by
      split_ifs <;> norm_num)
    (integrable_const 1) ?_
  · simpa using h
  · exact Filter.Eventually.of_forall fun x => tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop (c x)] with t ht; simp [ht])

theorem exists_cutMass_eq (hnull : ∀ t, nu {x | c x = t} = 0)
    (p : ℝ) (hp : 0 < p) (hp1 : p < nu.real univ) :
    ∃ t, Ζfn nu c t = p := by
  have h := isPreconnected_univ.intermediate_value_Ioo
    (l₁ := atBot) (l₂ := atTop) (by simp) (by simp)
    (Ζos nu c hc hnull).continuousOn
    (cutMass_tendsto_atBot nu c hc) (cutMass_tendsto_atTop nu c hc) ⟨hp, hp1⟩
  obtain ⟨t, _, ht⟩ := h
  exact ⟨t, ht⟩

end ShadowVerification.Trimming

end

section

open Set MeasureTheory
open scoped ENNReal
namespace ShadowVerification.AntipodalTrimming
open Spherical Antipodal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

noncomputable def Ζgv (x : Sphere E) : ℝ :=
  min (embeddingReal (Sphere E) x) (embeddingReal (Sphere E) (antipode x))

omit [Nontrivial E] in
theorem Ζme : Measurable (Ζgv (E := E)) := by
  exact (measurable_embeddingReal _).min
    ((measurable_embeddingReal _).comp Ζdt.continuous.measurable)

omit [Nontrivial E] in
theorem orbitCode_antipode (x : Sphere E) : Ζgv (antipode x) = Ζgv x := by
  simp only [Ζgv, Ζu, min_comm]

omit [Nontrivial E] in
theorem orbitCode_fiber_finite (t : ℝ) : {x : Sphere E | Ζgv x = t}.Finite := by
  let e := embeddingReal (Sphere E)
  have he : Function.Injective e := (measurableEmbedding_embeddingReal _).injective
  have h1 : {x | e x = t}.Subsingleton := by
    intro x hx y hy
    exact he (hx.trans hy.symm)
  have h2 : {x : Sphere E | e (antipode x) = t}.Subsingleton := by
    intro x hx y hy
    have h := congrArg antipode (he (hx.trans hy.symm))
    simpa only [Ζu] using h
  apply (h1.finite.union h2.finite).subset
  intro x hx
  change min (e x) (e (antipode x)) = t at hx
  rcases le_total (e x) (e (antipode x)) with h | h
  · exact Or.inl (by simpa only [mem_ofPred_eq, min_eq_left h] using hx)
  · exact Or.inr (by simpa only [mem_ofPred_eq, min_eq_right h] using hx)

variable (mu : Measure E) [mu.IsAddHaarMeasure]

theorem Ζbs (hd : 1 < Module.finrank ℝ E)
    (D : Set (Sphere E)) (hD : MeasurableSet D) (hanti : Ζg D)
    (p : ℝ) (hp : 0 ≤ p) (hpD : p ≤ area mu D) :
    ∃ A ⊆ D, MeasurableSet A ∧ Ζg A ∧ area mu A = p := by
  by_cases hp0 : p = 0
  · exact ⟨∅, empty_subset D, MeasurableSet.empty, by intro x hx; exact hx.elim,
      by simp [area, hp0]⟩
  by_cases hpEq : p = area mu D
  · exact ⟨D, Subset.rfl, hD, hanti, hpEq.symm⟩
  let : NullSingletonClass (probability mu) := SphericalNull.nullSingletonClass mu hd
  let nu := (probability mu).restrict D
  have hnull (t : ℝ) : nu {x | Ζgv (E := E) x = t} = 0 :=
    (orbitCode_fiber_finite t).measure_zero nu
  have htotal : nu.real univ = area mu D := by simp [nu, area, measureReal_def]
  obtain ⟨t, ht⟩ := Trimming.exists_cutMass_eq nu Ζgv Ζme hnull p
    (lt_of_le_of_ne hp (Ne.symm hp0)) (htotal ▸ lt_of_le_of_ne hpD hpEq)
  let C : Set (Sphere E) := {x | Ζgv x ≤ t}
  have hC : MeasurableSet C := measurableSet_le Ζme measurable_const
  refine ⟨D ∩ C, inter_subset_left, hD.inter hC, ?_, ?_⟩
  · intro x hx
    exact ⟨hanti x hx.1, by simpa only [C, mem_ofPred_eq, orbitCode_antipode] using hx.2⟩
  · change ((probability mu) (D ∩ C)).toReal = p
    change ((probability mu).restrict D C).toReal = p at ht
    rw [Measure.restrict_apply hC, inter_comm C D] at ht
    exact ht

theorem exists_set_area (hd : 1 < Module.finrank ℝ E)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ A : Set (Sphere E), MeasurableSet A ∧ Ζg A ∧ area mu A = p := by
  have ht : area mu (univ : Set (Sphere E)) = 1 := by simp [area]
  obtain ⟨A, _, hA, hanti, hm⟩ := Ζbs mu hd univ MeasurableSet.univ
    (fun _ _ => mem_univ _) p hp (ht ▸ hp1)
  exact ⟨A, hA, hanti, hm⟩

end ShadowVerification.AntipodalTrimming

end

section

open Set Filter MeasureTheory
open scoped Topology
namespace ShadowVerification.ProfileSequence
open Spherical Antipodal Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem Ζgp (hd : 1 < Module.finrank ℝ E)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) : (Ζlp mu p).Nonempty := by
  obtain ⟨A, hA, hanti, hm⟩ := AntipodalTrimming.exists_set_area mu hd p hp hp1
  exact ⟨area mu (shadow A), A, hA, hanti, hm, rfl⟩

theorem profile_bounds (hd : 1 < Module.finrank ℝ E)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ profile mu p ∧ profile mu p ≤ 1 := by
  obtain ⟨A, hA, hanti, hm⟩ := AntipodalTrimming.exists_set_area mu hd p hp hp1
  rw [← hm]
  exact ⟨Ζgj mu A hA hanti,
    Ζnm mu A hA hanti⟩

theorem exists_minimizing_sequence (hd : 1 < Module.finrank ℝ E)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ A : ℕ → Set (Sphere E),
      (∀ j, MeasurableSet (A j) ∧ Ζg (A j) ∧ area mu (A j) = p) ∧
      Antitone (fun j => area mu (shadow (A j))) ∧
      Tendsto (fun j => area mu (shadow (A j))) atTop (𝓝 (profile mu p)) := by
  obtain ⟨q, hqanti, hq, hmem⟩ := exists_seq_tendsto_sInf
    (Ζgp mu hd p hp hp1) (Ζkz mu p)
  choose A hA ha hm hs using hmem
  refine ⟨A, fun j => ⟨hA j, ha j, hm j⟩, ?_, ?_⟩
  · simpa only [hs] using hqanti
  · simpa only [hs, profile] using hq

theorem exists_minimizing_pairs (hd : 1 < Module.finrank ℝ E)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ A B : ℕ → Set (Sphere E),
      (∀ j, MeasurableSet (A j) ∧ MeasurableSet (B j) ∧
        Ζg (A j) ∧ Ζg (B j) ∧ Avoids (A j) (B j) ∧
        area mu (A j) = p ∧ area mu (B j) = 1 - area mu (shadow (A j))) ∧
      Tendsto (fun j => area mu (shadow (A j))) atTop (𝓝 (profile mu p)) ∧
      Tendsto (fun j => area mu (B j)) atTop (𝓝 (1 - profile mu p)) := by
  obtain ⟨A, hA, _, ht⟩ := exists_minimizing_sequence mu hd p hp hp1
  refine ⟨A, fun j => Ζao mu (A j), ?_, ht, ?_⟩
  · intro j
    exact ⟨(hA j).1, Ζav mu (A j), (hA j).2.1,
      Ζeh mu (A j), Ζcd mu (A j),
      (hA j).2.2, Ζcw mu (A j)⟩
  · simpa only [Ζcw] using tendsto_const_nhds.sub ht

theorem Ζku (hd : 1 < Module.finrank ℝ E)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (D C : Set (Sphere E)) (hD : MeasurableSet D) (hC : MeasurableSet C)
    (hDa : Ζg D) (hCa : Ζg C) (havoid : Avoids D C)
    (hmD : p ≤ area mu D) (hmC : 1 - profile mu p ≤ area mu C) :
    ∃ A B : Set (Sphere E), Ζx mu p A B ∧ Ζac mu p A := by
  obtain ⟨A, hAD, hA, hAa, hmA⟩ :=
    AntipodalTrimming.Ζbs mu hd D hD hDa p hp hmD
  obtain ⟨B, hBC, hB, hBa, hmB⟩ :=
    AntipodalTrimming.Ζbs mu hd C hC hCa (1 - profile mu p)
      (sub_nonneg.mpr (profile_bounds mu hd p hp hp1).2) hmC
  have hpair : Ζx mu p A B :=
    ⟨hA, hB, hAa, hBa, hmA, fun x hx y hy => havoid x (hAD hx) y (hBC hy), hmB⟩
  exact ⟨A, B, hpair, optimizer_of_optimalPair mu p A B hpair⟩

end ShadowVerification.ProfileSequence

end

section

open Set Filter Metric
open scoped Topology
namespace ShadowVerification.HilbertWeak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Converges (u : ℕ → H) (v : H) : Prop :=
  ∀ z : H, Tendsto (fun j => inner ℝ (u j) z) atTop (𝓝 (inner ℝ v z))

theorem subsequence {u : ℕ → H} {v : H} (hu : Converges u v)
    (s : ℕ → ℕ) (hs : StrictMono s) : Converges (u ∘ s) v :=
  fun z => (hu z).comp hs.tendsto_atTop

variable [CompleteSpace H]

theorem test_clm {u : ℕ → H} {v : H} (hu : Converges u v) (l : H →L[ℝ] ℝ) :
    Tendsto (fun j => l (u j)) atTop (𝓝 (l v)) := by
  have h := hu ((InnerProductSpace.toDual ℝ H).symm l)
  have he (x : H) : inner ℝ x ((InnerProductSpace.toDual ℝ H).symm l) = l x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  simpa only [he] using h

theorem Ζdg [TopologicalSpace.SeparableSpace H]
    (u : ℕ → H) (R : ℝ) (hR : ∀ j, ‖u j‖ ≤ R) :
    ∃ v : H, ∃ s : ℕ → ℕ, StrictMono s ∧ Converges (u ∘ s) v := by
  let d : ℕ → WeakDual ℝ H := fun j =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u j))
  have hd (j : ℕ) : d j ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) R := by
    simpa only [mem_preimage, mem_closedBall, dist_zero_right, d,
      StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map] using hR j
  obtain ⟨l, _, s, hs, ht⟩ := (WeakDual.isSeqCompact_closedBall ℝ H 0 R) hd
  refine ⟨(InnerProductSpace.toDual ℝ H).symm l.toStrongDual, s, hs, ?_⟩
  intro z
  have hz := ((WeakDual.eval_continuous z).tendsto l).comp ht
  change Tendsto (fun j => inner ℝ (u (s j)) z) atTop (𝓝 (l z)) at hz
  simpa only [Function.comp_apply, InnerProductSpace.toDual_symm_apply,
    WeakDual.toStrongDual_apply] using hz

theorem Ζnr [TopologicalSpace.SeparableSpace H]
    (u v : ℕ → H) (R S : ℝ) (hu : ∀ j, ‖u j‖ ≤ R) (hv : ∀ j, ‖v j‖ ≤ S) :
    ∃ a b : H, ∃ s : ℕ → ℕ, StrictMono s ∧
      Converges (u ∘ s) a ∧ Converges (v ∘ s) b := by
  obtain ⟨a, s, hs, hsa⟩ := Ζdg u R hu
  obtain ⟨b, t, ht, htb⟩ := Ζdg (v ∘ s) S (fun j => hv (s j))
  exact ⟨a, b, s ∘ t, hs.comp ht, subsequence hsa t ht, htb⟩

theorem Ζfe (T : H →L[ℝ] H) (hT : IsCompactOperator T)
    (u : ℕ → H) (v : H) (hu : Converges u v) (R : ℝ) (hR : ∀ j, ‖u j‖ ≤ R) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (fun j => T (u (s j))) atTop (𝓝 (T v)) := by
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (f := T.toLinearMap) R
  have hmem (j : ℕ) : T (u j) ∈ K :=
    hTK ⟨u j, by simpa only [mem_closedBall, dist_zero_right] using hR j, rfl⟩
  obtain ⟨w, _, s, hs, hw⟩ := hK.tendsto_subseq hmem
  have heq : w = T v := by
    apply ext_inner_right ℝ
    intro z
    have hweak := test_clm (subsequence hu s hs) ((innerSL ℝ z).comp T)
    have hstrong := ((innerSL ℝ z).continuous.tendsto w).comp hw
    have he := tendsto_nhds_unique hstrong hweak
    change inner ℝ z w = inner ℝ z (T v) at he
    calc
      inner ℝ w z = inner ℝ z w := real_inner_comm _ _
      _ = inner ℝ z (T v) := he
      _ = inner ℝ (T v) z := real_inner_comm _ _
  exact ⟨s, hs, heq ▸ hw⟩

omit [CompleteSpace H] in

theorem inner_tendsto {u v : ℕ → H} {a b : H}
    (hu : Converges u a) (hv : Tendsto v atTop (𝓝 b))
    (R : ℝ) (hR : ∀ j, ‖u j‖ ≤ R) :
    Tendsto (fun j => inner ℝ (u j) (v j)) atTop (𝓝 (inner ℝ a b)) := by
  have hzero : Tendsto (fun j => R * ‖v j - b‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := R)).mul ((hv.sub_const b).norm)
  have hdiff : Tendsto (fun j => inner ℝ (u j) (v j - b)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => (norm_inner_le_norm (u j) (v j - b)).trans
      (mul_le_mul_of_nonneg_right (hR j) (norm_nonneg _))) hzero
  have h := hdiff.add (hu b)
  simpa only [inner_sub_right, sub_add_cancel, zero_add] using h

theorem Ζmz (T : H →L[ℝ] H) (hT : IsCompactOperator T)
    (u v : ℕ → H) (a b : H) (hu : Converges u a) (hv : Converges v b)
    (R S : ℝ) (hR : ∀ j, ‖u j‖ ≤ R) (hS : ∀ j, ‖v j‖ ≤ S)
    (hzero : ∀ j, inner ℝ (u j) (T (v j)) = 0) : inner ℝ a (T b) = 0 := by
  obtain ⟨s, hs, ht⟩ := Ζfe T hT v b hv S hS
  have h := inner_tendsto (subsequence hu s hs) ht R (fun j => hR (s j))
  have hz : Tendsto (fun j => inner ℝ (u (s j)) (T (v (s j)))) atTop (𝓝 0) := by
    simp only [hzero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h hz

end ShadowVerification.HilbertWeak

end

section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.WeakIndicators

variable {X : Type*} [MeasurableSpace X] (nu : Measure X) [IsFiniteMeasure nu]

noncomputable def indicator (A : Set X) (hA : MeasurableSet A) : Lp ℝ 2 nu :=
  indicatorConstLp 2 hA (measure_ne_top _ _) 1

theorem indicator_ae (A : Set X) (hA : MeasurableSet A) :
    (indicator nu A hA : X → ℝ) =ᵐ[nu] A.indicator (fun _ => 1) :=
  indicatorConstLp_coeFn

theorem indicator_inner (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    inner ℝ (indicator nu A hA) (indicator nu B hB) = nu.real (A ∩ B) :=
  L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hA hB

theorem integral_eq_inner (u : Lp ℝ 2 nu) (S : Set X) (hS : MeasurableSet S) :
    (∫ x in S, u x ∂nu) = inner ℝ u (indicator nu S hS) := by
  rw [real_inner_comm]
  exact (L2.inner_indicatorConstLp_one hS (measure_ne_top _ _) u).symm

theorem integrable (u : Lp ℝ 2 nu) : Integrable u nu := by
  have h := integrableOn_Lp_of_measure_ne_top (s := univ) u (by norm_num) (measure_ne_top nu univ)
  simpa only [integrableOn_univ] using h

theorem Ζhu (A : ℕ → Set X) (hA : ∀ j, MeasurableSet (A j))
    (u : Lp ℝ 2 nu) (hu : HilbertWeak.Converges (fun j => indicator nu (A j) (hA j)) u)
    (S : Set X) (hS : MeasurableSet S) :
    Tendsto (fun j => nu.real (A j ∩ S)) atTop (𝓝 (∫ x in S, u x ∂nu)) := by
  simpa only [indicator_inner, integral_eq_inner nu u S hS] using hu (indicator nu S hS)

theorem nonneg_ae (A : ℕ → Set X) (hA : ∀ j, MeasurableSet (A j))
    (u : Lp ℝ 2 nu) (hu : HilbertWeak.Converges (fun j => indicator nu (A j) (hA j)) u) :
    ∀ᵐ x ∂nu, 0 ≤ u x := by
  apply ae_nonneg_of_forall_setIntegral_nonneg (integrable nu u)
  intro S hS _
  exact ge_of_tendsto (Ζhu nu A hA u hu S hS)
    (Filter.Eventually.of_forall fun _ => measureReal_nonneg)

theorem le_one_ae (A : ℕ → Set X) (hA : ∀ j, MeasurableSet (A j))
    (u : Lp ℝ 2 nu) (hu : HilbertWeak.Converges (fun j => indicator nu (A j) (hA j)) u) :
    ∀ᵐ x ∂nu, u x ≤ 1 := by
  apply ae_le_of_forall_setIntegral_le (integrable nu u) (integrable_const (1 : ℝ))
  intro S hS _
  have h := le_of_tendsto (Ζhu nu A hA u hu S hS)
    (Filter.Eventually.of_forall fun j => measureReal_mono (inter_subset_right : A j ∩ S ⊆ S))
  simpa using h

theorem Ζhb (A : ℕ → Set X) (hA : ∀ j, MeasurableSet (A j))
    (u : Lp ℝ 2 nu) (hu : HilbertWeak.Converges (fun j => indicator nu (A j) (hA j)) u)
    (p : ℝ) (hp : Tendsto (fun j => nu.real (A j)) atTop (𝓝 p)) :
    (∫ x, u x ∂nu) = p := by
  have h := Ζhu nu A hA u hu univ MeasurableSet.univ
  simp only [inter_univ, setIntegral_univ] at h
  exact tendsto_nhds_unique h hp

omit [IsFiniteMeasure nu] in

theorem Ζbg (u : Lp ℝ 2 nu) : MeasurableSet {x | 0 < u x} :=
  measurableSet_lt measurable_const (Lp.stronglyMeasurable u).measurable

theorem Ζca (u : Lp ℝ 2 nu)
    (hu0 : ∀ᵐ x ∂nu, 0 ≤ u x) (hu1 : ∀ᵐ x ∂nu, u x ≤ 1) :
    (∫ x, u x ∂nu) ≤ nu.real {x | 0 < u x} := by
  classical
  let S := {x | 0 < u x}
  have hS : MeasurableSet S := Ζbg nu u
  rw [← integral_indicator_one hS]
  apply integral_mono_ae (integrable nu u) ((integrable_const (1 : ℝ)).indicator hS)
  filter_upwards [hu0, hu1] with x hx0 hx1
  by_cases hx : x ∈ S
  · simpa only [Set.indicator_of_mem hx] using hx1
  · rw [Set.indicator_of_notMem hx]
    exact le_of_not_gt hx

theorem Ζbo [IsProbabilityMeasure nu] (A : Set X) (hA : MeasurableSet A) :
    ‖indicator nu A hA‖ ≤ 1 := by
  have hsq : ‖indicator nu A hA‖ ^ 2 = nu.real A := by
    rw [← real_inner_self_eq_norm_sq, indicator_inner, inter_self]
  have harea : nu.real A ≤ 1 := by
    apply (measureReal_mono (subset_univ A)).trans_eq
    simp
  nlinarith [norm_nonneg (indicator nu A hA)]

set_option maxHeartbeats 800000 in

theorem Ζjf [IsProbabilityMeasure nu] [IsSeparable nu]
    (A B : ℕ → Set X) (hA : ∀ j, MeasurableSet (A j)) (hB : ∀ j, MeasurableSet (B j)) :
    ∃ u v : Lp ℝ 2 nu, ∃ s : ℕ → ℕ, StrictMono s ∧
      HilbertWeak.Converges (fun j => indicator nu (A (s j)) (hA (s j))) u ∧
      HilbertWeak.Converges (fun j => indicator nu (B (s j)) (hB (s j))) v :=
    by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact HilbertWeak.Ζnr _ _ 1 1
    (fun j => Ζbo nu (A j) (hA j))
    (fun j => Ζbo nu (B j) (hB j))

end ShadowVerification.WeakIndicators

end

section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.IncidenceRounding

variable {X : Type*} [MeasurableSpace X] (nu : Measure X) [IsFiniteMeasure nu]
  (rho : Measure (X × X))
  (hfst : MeasurePreserving Prod.fst rho nu)
  (hsnd : MeasurePreserving Prod.snd rho nu)

include hfst hsnd

omit [IsFiniteMeasure nu] in
theorem Ζag (u v : Lp ℝ 2 nu) :
    Integrable (fun z : X × X => u z.1 * v z.2) rho :=
  ((Lp.memLp u).comp_measurePreserving hfst).integrable_mul
    ((Lp.memLp v).comp_measurePreserving hsnd)

omit [IsFiniteMeasure nu] in
theorem product_nonneg (u v : Lp ℝ 2 nu)
    (hu : ∀ᵐ x ∂nu, 0 ≤ u x) (hv : ∀ᵐ y ∂nu, 0 ≤ v y) :
    ∀ᵐ z ∂rho, 0 ≤ u z.1 * v z.2 := by
  filter_upwards [hfst.quasiMeasurePreserving.ae hu, hsnd.quasiMeasurePreserving.ae hv] with z hz hw
  exact mul_nonneg hz hw

omit [IsFiniteMeasure nu] in

theorem Ζff (u v : Lp ℝ 2 nu)
    (hu : ∀ᵐ x ∂nu, 0 ≤ u x) (hv : ∀ᵐ y ∂nu, 0 ≤ v y)
    (hz : (∫ z, u z.1 * v z.2 ∂rho) = 0) :
    rho ({x | 0 < u x} ×ˢ {y | 0 < v y}) = 0 := by
  have he := (integral_eq_zero_iff_of_nonneg_ae (product_nonneg nu rho hfst hsnd u v hu hv)
    (Ζag nu rho hfst hsnd u v)).mp hz
  have hn : ∀ᵐ z ∂rho, z ∉ ({x | 0 < u x} ×ˢ {y | 0 < v y}) := by
    filter_upwards [he] with z hz hmem
    have hp : 0 < u z.1 * v z.2 := mul_pos hmem.1 hmem.2
    exact (ne_of_gt hp) hz
  simpa only [not_not, ofPred_mem_eq] using (ae_iff.mp hn)

theorem indicator_product_integral (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ z : X × X, WeakIndicators.indicator nu A hA z.1 *
      WeakIndicators.indicator nu B hB z.2 ∂rho) = rho.real (A ×ˢ B) := by
  classical
  rw [← integral_indicator_one (hA.prod hB)]
  apply integral_congr_ae
  filter_upwards [hfst.quasiMeasurePreserving.ae (WeakIndicators.indicator_ae nu A hA),
    hsnd.quasiMeasurePreserving.ae (WeakIndicators.indicator_ae nu B hB)] with z hz hw
  rw [hz, hw]
  by_cases hx : z.1 ∈ A <;> by_cases hy : z.2 ∈ B <;> simp [hx, hy]

omit hfst hsnd in

theorem Ζiq (R : X → X → Prop)
    (hR : ∀ᵐ z ∂rho, R z.1 z.2) (A B : Set X)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, ¬R x y) : rho (A ×ˢ B) = 0 := by
  have hn : ∀ᵐ z ∂rho, z ∉ A ×ˢ B := by
    filter_upwards [hR] with z hz hmem
    exact hAB z.1 hmem.1 z.2 hmem.2 hz
  simpa only [not_not, ofPred_mem_eq] using (ae_iff.mp hn)

end ShadowVerification.IncidenceRounding

end

section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.CouplingOperator

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {nu : Measure X} {rho : Measure Y}

noncomputable def pullback (f : Y → X) (hf : MeasurePreserving f rho nu) :
    Lp ℝ 2 nu →L[ℝ] Lp ℝ 2 rho :=
  (Lp.compMeasurePreservingₗᵢ ℝ f hf).toContinuousLinearMap

theorem pullback_ae (f : Y → X) (hf : MeasurePreserving f rho nu) (u : Lp ℝ 2 nu) :
    (pullback f hf u : Y → ℝ) =ᵐ[rho] (fun y => u (f y)) :=
  Lp.coeFn_compMeasurePreserving u hf

theorem pullback_norm (f : Y → X) (hf : MeasurePreserving f rho nu) (u : Lp ℝ 2 nu) :
    ‖pullback f hf u‖ = ‖u‖ :=
  (Lp.compMeasurePreservingₗᵢ ℝ f hf).norm_map u

variable (nu : Measure X) (rho : Measure (X × X))
  (hfst : MeasurePreserving Prod.fst rho nu) (hsnd : MeasurePreserving Prod.snd rho nu)

noncomputable def operator : Lp ℝ 2 nu →L[ℝ] Lp ℝ 2 nu :=
  (pullback Prod.fst hfst).adjoint.comp (pullback Prod.snd hsnd)

theorem pairing (u v : Lp ℝ 2 nu) :
    inner ℝ u (operator nu rho hfst hsnd v) = ∫ z, u z.1 * v z.2 ∂rho := by
  rw [operator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pullback_ae Prod.fst hfst u, pullback_ae Prod.snd hsnd v] with z hz hw
  simp [hz, hw, mul_comm]

set_option maxHeartbeats 800000 in

theorem norm_apply_le (u : Lp ℝ 2 nu) : ‖operator nu rho hfst hsnd u‖ ≤ ‖u‖ := by
  let T := operator nu rho hfst hsnd
  have h := real_inner_le_norm (pullback Prod.fst hfst (T u)) (pullback Prod.snd hsnd u)
  have he : inner ℝ (T u) (T u) =
      inner ℝ (pullback Prod.fst hfst (T u)) (pullback Prod.snd hsnd u) :=
    ContinuousLinearMap.adjoint_inner_right (pullback Prod.fst hfst) (T u)
      (pullback Prod.snd hsnd u)
  rw [← he, real_inner_self_eq_norm_sq, pullback_norm, pullback_norm] at h
  change ‖T u‖ ≤ ‖u‖
  nlinarith [norm_nonneg (T u), norm_nonneg u]

theorem symmetric (hswap : MeasurePreserving Prod.swap rho rho) :
    (operator nu rho hfst hsnd).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℝ (operator nu rho hfst hsnd u) v = inner ℝ u (operator nu rho hfst hsnd v)
  rw [real_inner_comm v (operator nu rho hfst hsnd u), pairing, pairing]
  have h := hswap.integral_comp (MeasurableEquiv.prodComm.measurableEmbedding)
    (fun z : X × X => u z.1 * v z.2)
  simpa only [Prod.fst_swap, Prod.snd_swap, mul_comm] using h

end ShadowVerification.CouplingOperator

end

section

open Set Filter Metric
open scoped Topology
namespace ShadowVerification.CompactSquare

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem Ζot (u : ℕ → H) (v : H) (hu : HilbertWeak.Converges u v)
    (R : ℝ) (hR : ∀ j, ‖u j‖ ≤ R) : ‖v‖ ≤ R := by
  have hp : 0 ≤ R := (norm_nonneg (u 0)).trans (hR 0)
  have h := le_of_tendsto (hu v) (Filter.Eventually.of_forall fun j =>
    (real_inner_le_norm (u j) v).trans (mul_le_mul_of_nonneg_right (hR j) (norm_nonneg v)))
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg v]

variable [CompleteSpace H]

omit [CompleteSpace H] in

theorem image_tendsto_of_square (T : H →L[ℝ] H) (hT : T.toLinearMap.IsSymmetric)
    (u : ℕ → H) (v : H) (hu : HilbertWeak.Converges u v)
    (R : ℝ) (hR : ∀ j, ‖u j‖ ≤ R)
    (ht : Tendsto (fun j => T (T (u j))) atTop (𝓝 (T (T v)))) :
    Tendsto (fun j => T (u j)) atTop (𝓝 (T v)) := by
  have hweak : HilbertWeak.Converges (fun j => u j - v) 0 := by
    intro z
    simpa only [inner_sub_left, sub_self, inner_zero_left] using (hu z).sub_const (inner ℝ v z)
  have hbound (j : ℕ) : ‖u j - v‖ ≤ R + ‖v‖ := by
    have h := norm_sub_le (u j) v
    linarith [hR j]
  have hstrong : Tendsto (fun j => T (T (u j - v))) atTop (𝓝 0) := by
    simpa only [map_sub, sub_self] using ht.sub_const (T (T v))
  have hp := HilbertWeak.inner_tendsto hweak hstrong (R + ‖v‖) hbound
  have heq (j : ℕ) : inner ℝ (u j - v) (T (T (u j - v))) = ‖T (u j) - T v‖ ^ 2 := by
    rw [← hT.apply_clm (u j - v) (T (u j - v)), real_inner_self_eq_norm_sq, map_sub]
  have hsq : Tendsto (fun j => ‖T (u j) - T v‖ ^ 2) atTop (𝓝 0) := by
    simpa only [heq, inner_zero_left] using hp
  have hn := (Real.continuous_sqrt.tendsto 0).comp hsq
  change Tendsto (fun j => Real.sqrt (‖T (u j) - T v‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hn
  have hn' : Tendsto (fun j => ‖T (u j) - T v‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hn
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn'

theorem compact_of_comp_self [TopologicalSpace.SeparableSpace H]
    (T : H →L[ℝ] H) (hT : T.toLinearMap.IsSymmetric)
    (hcompact : IsCompactOperator (T.comp T)) : IsCompactOperator T := by
  have hseq : IsSeqCompact (T '' closedBall (0 : H) 1) := by
    intro a ha
    choose u hu hTu using ha
    have hub (j : ℕ) : ‖u j‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu j
    obtain ⟨v, s, hs, hv⟩ := HilbertWeak.Ζdg u 1 hub
    obtain ⟨t, ht, hsq⟩ := HilbertWeak.Ζfe (T.comp T) hcompact
      (u ∘ s) v hv 1 (fun j => hub (s j))
    have hvb := Ζot (u ∘ s) v hv 1 (fun j => hub (s j))
    refine ⟨T v, ⟨v, by simpa only [mem_closedBall, dist_zero_right] using hvb, rfl⟩,
      s ∘ t, hs.comp ht, ?_⟩
    have himg := image_tendsto_of_square T hT (u ∘ (s ∘ t)) v
      (HilbertWeak.subsequence hv t ht) 1 (fun j => hub (s (t j))) hsq
    change Tendsto (fun j => a (s (t j))) atTop (𝓝 (T v))
    simpa only [Function.comp_apply, hTu] using himg
  apply (isCompactOperator_iff_image_closedBall_subset_compact T.toLinearMap
    (show (0 : ℝ) < 1 by norm_num)).mpr
  exact ⟨T '' closedBall 0 1, hseq.isCompact, Subset.rfl⟩

end ShadowVerification.CompactSquare

end

section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.Attainment
open Spherical Antipodal Profile WeakIndicators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

structure Ζbw where
  measure : Measure (Sphere E × Sphere E)
  firstMarginal : MeasurePreserving Prod.fst measure (probability mu)
  secondMarginal : MeasurePreserving Prod.snd measure (probability mu)
  orthogonal : ∀ᵐ z ∂measure, inner ℝ (z.1 : E) (z.2 : E) = 0

noncomputable def operator (I : Ζbw mu) :
    Lp ℝ 2 (probability mu) →L[ℝ] Lp ℝ 2 (probability mu) :=
  CouplingOperator.operator (probability mu) I.measure I.firstMarginal I.secondMarginal

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [mu.IsAddHaarMeasure] in
theorem pairing (I : Ζbw mu) (u v : Lp ℝ 2 (probability mu)) :
    inner ℝ u (operator mu I v) = ∫ z, u z.1 * v z.2 ∂I.measure :=
  CouplingOperator.pairing (probability mu) I.measure I.firstMarginal I.secondMarginal u v

def Ζjp (rho : Measure (Sphere E × Sphere E)) : Prop :=
  ∀ D C : Set (Sphere E), MeasurableSet D → MeasurableSet C → rho (D ×ˢ C) = 0 →
    ∃ A B : Set (Sphere E), MeasurableSet A ∧ MeasurableSet B ∧
      area mu A = area mu D ∧ area mu B = area mu C ∧ Avoids A B

theorem Ζjx (I : Ζbw mu)
    (A B : Set (Sphere E)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Avoids A B) :
    inner ℝ (indicator (probability mu) A hA) ((operator mu I) (indicator (probability mu) B hB)) = 0 := by
  rw [pairing mu I, IncidenceRounding.indicator_product_integral (probability mu)
    I.measure I.firstMarginal I.secondMarginal A B hA hB]
  have hz := IncidenceRounding.Ζiq I.measure
    (fun x y : Sphere E => inner ℝ (x : E) (y : E) = 0) I.orthogonal A B hAB
  simp only [measureReal_def, hz, ENNReal.toReal_zero]

set_option maxHeartbeats 800000 in

theorem exists_fractional_pair (I : Ζbw mu)
    (hcompact : IsCompactOperator (operator mu I))
    (hd : 1 < Module.finrank ℝ E) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ u v : Lp ℝ 2 (probability mu),
      (∀ᵐ x ∂probability mu, 0 ≤ u x ∧ u x ≤ 1) ∧
      (∀ᵐ x ∂probability mu, 0 ≤ v x ∧ v x ≤ 1) ∧
      (∫ x, u x ∂probability mu) = p ∧
      (∫ x, v x ∂probability mu) = 1 - profile mu p ∧
      (∫ z, u z.1 * v z.2 ∂I.measure) = 0 := by
  obtain ⟨A, B, hpair, _, hBt⟩ := ProfileSequence.exists_minimizing_pairs mu hd p hp hp1
  let hA := fun j => (hpair j).1
  let hB := fun j => (hpair j).2.1
  obtain ⟨u, v, s, hs, hu, hv⟩ := Ζjf (probability mu) A B hA hB
  have hu0 := nonneg_ae (probability mu) (A ∘ s) (fun j => hA (s j)) u hu
  have hu1 := le_one_ae (probability mu) (A ∘ s) (fun j => hA (s j)) u hu
  have hv0 := nonneg_ae (probability mu) (B ∘ s) (fun j => hB (s j)) v hv
  have hv1 := le_one_ae (probability mu) (B ∘ s) (fun j => hB (s j)) v hv
  refine ⟨u, v, hu0.and hu1, hv0.and hv1, ?_, ?_, ?_⟩
  · apply Ζhb (probability mu) (A ∘ s) (fun j => hA (s j)) u hu p
    have hm (j : ℕ) : (probability mu).real (A (s j)) = p := (hpair (s j)).2.2.2.2.2.1
    simp only [Function.comp_apply, hm]
    exact tendsto_const_nhds
  · exact Ζhb (probability mu) (B ∘ s) (fun j => hB (s j)) v hv _ (hBt.comp hs.tendsto_atTop)
  · rw [← pairing mu I]
    exact HilbertWeak.Ζmz (operator mu I) hcompact _ _ u v hu hv 1 1
      (fun j => Ζbo (probability mu) (A (s j)) (hA (s j)))
      (fun j => Ζbo (probability mu) (B (s j)) (hB (s j)))
      (fun j => Ζjx mu I (A (s j)) (B (s j)) (hA (s j)) (hB (s j))
        (hpair (s j)).2.2.2.2.1)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in

theorem Ζou (A B : Set (Sphere E)) (hAB : Avoids A B) :
    Avoids (symmetrize A) (symmetrize B) := by
  apply Ζja
  rw [Ζhg, Ζjn]
  exact (Ζhg A B).mp hAB

theorem Ζhl (I : Ζbw mu)
    (hcompact : IsCompactOperator (operator mu I)) (hrecover : Ζjp mu I.measure)
    (hd : 1 < Module.finrank ℝ E) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ A B : Set (Sphere E), Ζx mu p A B ∧ Ζac mu p A := by
  obtain ⟨u, v, hu, hv, hmu, hmv, hz⟩ := exists_fractional_pair mu I hcompact hd p hp hp1
  let D := {x | 0 < u x}
  let C := {x | 0 < v x}
  have hD : MeasurableSet D := Ζbg (probability mu) u
  have hC : MeasurableSet C := Ζbg (probability mu) v
  have hzero : I.measure (D ×ˢ C) = 0 :=
    IncidenceRounding.Ζff (probability mu) I.measure
      I.firstMarginal I.secondMarginal u v (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1) hz
  obtain ⟨A, B, hA, hB, hAD, hBC, hAB⟩ := hrecover D C hD hC hzero
  apply ProfileSequence.Ζku mu hd p hp hp1
    (symmetrize A) (symmetrize B) (Ζbn A hA) (Ζbn B hB)
    (Ζax A) (Ζax B) (Ζou A B hAB)
  · have h := Ζca (probability mu) u
      (hu.mono fun _ h => h.1) (hu.mono fun _ h => h.2)
    rw [hmu] at h
    calc
      p ≤ area mu D := h
      _ = area mu A := hAD.symm
      _ ≤ area mu (symmetrize A) := measureReal_mono (subset_symmetrize A)
  · have h := Ζca (probability mu) v
      (hv.mono fun _ h => h.1) (hv.mono fun _ h => h.2)
    rw [hmv] at h
    calc
      1 - profile mu p ≤ area mu C := h
      _ = area mu B := hBC.symm
      _ ≤ area mu (symmetrize B) := measureReal_mono (subset_symmetrize B)



omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] [mu.IsAddHaarMeasure] in

theorem empty_optimizer : Ζac mu 0 (∅ : Set (Sphere E)) := by
  have hanti : Ζg (∅ : Set (Sphere E)) := by intro x hx; exact hx.elim
  have ha : area mu (∅ : Set (Sphere E)) = 0 := by simp [area]
  have hs : shadow (∅ : Set (Sphere E)) = ∅ := by ext y; simp [shadow]
  have hlo := Ζgj mu ∅ MeasurableSet.empty hanti
  have hhi := Ζbk mu ∅ MeasurableSet.empty hanti
  rw [ha] at hlo hhi
  rw [hs, ha] at hhi
  exact ⟨MeasurableSet.empty, hanti, ha, by rw [hs, ha]; exact (le_antisymm hhi hlo).symm⟩

end ShadowVerification.Attainment

end

section

noncomputable section
open Set MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.OrthogonalIncidence
open Spherical OrthogonalHaar SphericalRotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

def frame (x y : Sphere E) (R : OrthogonalHaar.Group E) : Sphere E × Sphere E :=
  (rotate R x, rotate R y)

omit [Nontrivial E] in
theorem Ζbe (x y : Sphere E) : Continuous (frame x y) :=
  (Ζo.comp (continuous_id.prodMk continuous_const)).prodMk
    (Ζo.comp (continuous_id.prodMk continuous_const))

variable [MeasurableSpace E] [BorelSpace E]

def measure (x y : Sphere E) : Measure (Sphere E × Sphere E) :=
  (haar E).map (frame x y)

instance incidenceProbability (x y : Sphere E) : IsProbabilityMeasure (measure x y) :=
  Measure.isProbabilityMeasure_map (Ζbe x y).measurable.aemeasurable

theorem orthogonal_ae (x y : Sphere E) (hxy : inner ℝ (x : E) (y : E) = 0) :
    ∀ᵐ z ∂measure x y, inner ℝ (z.1 : E) (z.2 : E) = 0 := by
  apply (ae_map_iff (Ζbe x y).measurable.aemeasurable
    (isClosed_eq (by fun_prop) continuous_const).measurableSet).mpr
  exact Filter.Eventually.of_forall (fun R => (Ζet R x y).trans hxy)

theorem measurePreserving_swap (x y : Sphere E) :
    MeasurePreserving Prod.swap (measure x y) (measure x y) := by
  refine ⟨measurable_swap, ?_⟩
  obtain ⟨S, hx, hy⟩ := Ζcv x y
  unfold measure
  rw [Measure.map_map measurable_swap (Ζbe x y).measurable]
  have heq : Prod.swap ∘ frame x y = frame x y ∘ (fun R => R * S) := by
    funext R
    simp only [Function.comp_apply, frame, Prod.swap, rotate_mul, hx, hy]
  rw [heq, ← Measure.map_map (Ζbe x y).measurable
    (continuous_mul_const S).measurable, Ζcl]


variable (mu : Measure E) [mu.IsAddHaarMeasure]

theorem firstMarginal (x y : Sphere E) :
    MeasurePreserving Prod.fst (measure x y) (probability mu) := by
  refine ⟨measurable_fst, ?_⟩
  rw [measure, Measure.map_map measurable_fst (Ζbe x y).measurable]
  exact Ζaq mu x

theorem secondMarginal (x y : Sphere E) :
    MeasurePreserving Prod.snd (measure x y) (probability mu) := by
  refine ⟨measurable_snd, ?_⟩
  rw [measure, Measure.map_map measurable_snd (Ζbe x y).measurable]
  exact Ζaq mu y

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in

theorem Ζay (hd : 1 < Module.finrank ℝ E) :
    ∃ x y : Sphere E, inner ℝ (x : E) (y : E) = 0 := by
  let b := stdOrthonormalBasis ℝ E
  let i : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let j : Fin (Module.finrank ℝ E) := ⟨1, hd⟩
  refine ⟨⟨b i, mem_sphere_zero_iff_norm.mpr (b.norm_eq_one i)⟩,
    ⟨b j, mem_sphere_zero_iff_norm.mpr (b.norm_eq_one j)⟩, ?_⟩
  exact b.inner_eq_zero (by simp [i, j])

def firstPoint (hd : 1 < Module.finrank ℝ E) : Sphere E :=
  (Ζay hd).choose

def secondPoint (hd : 1 < Module.finrank ℝ E) : Sphere E :=
  (Ζay hd).choose_spec.choose

def realization (hd : 1 < Module.finrank ℝ E) : Attainment.Ζbw mu where
  measure := measure (firstPoint hd) (secondPoint hd)
  firstMarginal := firstMarginal mu _ _
  secondMarginal := secondMarginal mu _ _
  orthogonal := orthogonal_ae _ _ (Ζay hd).choose_spec.choose_spec

theorem realization_swap (hd : 1 < Module.finrank ℝ E) :
    MeasurePreserving Prod.swap (realization mu hd).measure (realization mu hd).measure :=
  measurePreserving_swap _ _

end ShadowVerification.OrthogonalIncidence

end

end

section

noncomputable section
open Set MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.OrthogonalFrame
open Spherical OrthogonalHaar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem dist_mul_right (R S U : OrthogonalHaar.Group E) : dist (R * U) (S * U) = dist R S := by
  simp only [Subtype.dist_eq, dist_eq_norm]
  change ‖(R : E →L[ℝ] E) * U - (S : E →L[ℝ] E) * U‖ =
    ‖(R : E →L[ℝ] E) - (S : E →L[ℝ] E)‖
  rw [← sub_mul, CStarRing.norm_mul_coe_unitary]

theorem exists_exchange_fix (x y z : Sphere E)
    (hxy : inner ℝ (x : E) (y : E) = 0)
    (hxz : inner ℝ (x : E) (z : E) = 0) :
    ∃ R : OrthogonalHaar.Group E, rotate R x = x ∧ rotate R y = z := by
  let L := (ℝ ∙ ((y : E) - (z : E)))ᗮ.reflection
  let R : OrthogonalHaar.Group E := Unitary.linearIsometryEquiv.symm L
  have hn : ‖(y : E)‖ = ‖(z : E)‖ := by
    rw [mem_sphere_zero_iff_norm.mp y.property, mem_sphere_zero_iff_norm.mp z.property]
  refine ⟨R, Subtype.ext ?_, Subtype.ext (Submodule.reflection_sub hn)⟩
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [inner_sub_right, hxy, hxz]

theorem exists_pair (a b x y : Sphere E)
    (hab : inner ℝ (a : E) (b : E) = 0)
    (hxy : inner ℝ (x : E) (y : E) = 0) :
    ∃ R : OrthogonalHaar.Group E, rotate R a = x ∧ rotate R b = y := by
  obtain ⟨S, hS, _⟩ := Ζcv a x
  have hxb : inner ℝ (x : E) (rotate S b : E) = 0 := by
    rw [← hS, Ζet, hab]
  obtain ⟨U, hUx, hUb⟩ := exists_exchange_fix x (rotate S b) y hxb hxy
  exact ⟨U * S, by rw [rotate_mul, hS, hUx], by rw [rotate_mul, hUb]⟩

theorem Ζir (x y z : Sphere E)
    (h : inner ℝ (x : E) (y : E) = inner ℝ (x : E) (z : E)) :
    ∃ R : OrthogonalHaar.Group E, rotate R x = x ∧ rotate R y = z := by
  let L := (ℝ ∙ ((y : E) - (z : E)))ᗮ.reflection
  let R : OrthogonalHaar.Group E := Unitary.linearIsometryEquiv.symm L
  have hn : ‖(y : E)‖ = ‖(z : E)‖ := by
    rw [mem_sphere_zero_iff_norm.mp y.property, mem_sphere_zero_iff_norm.mp z.property]
  refine ⟨R, Subtype.ext ?_, Subtype.ext (Submodule.reflection_sub hn)⟩
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, h, sub_self]

theorem Ζjg (a b x y : Sphere E)
    (h : inner ℝ (a : E) (b : E) = inner ℝ (x : E) (y : E)) :
    ∃ R : OrthogonalHaar.Group E, rotate R a = x ∧ rotate R b = y := by
  obtain ⟨S, hS, _⟩ := Ζcv a x
  have hi : inner ℝ (x : E) (rotate S b : E) = inner ℝ (x : E) (y : E) := by
    rw [← hS, Ζet, h, hS]
  obtain ⟨U, hUx, hUb⟩ := Ζir x (rotate S b) y hi
  exact ⟨U * S, by rw [rotate_mul, hS, hUx], by rw [rotate_mul, hUb]⟩

end ShadowVerification.OrthogonalFrame

end

end

section

noncomputable section
open Set MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.AxisStabilizer
open Spherical OrthogonalHaar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

omit [Nontrivial E] in
theorem rotate_one (x : Sphere E) : rotate (1 : OrthogonalHaar.Group E) x = x := by
  apply Subtype.ext
  rfl

def subgroup (x : Sphere E) : Subgroup (OrthogonalHaar.Group E) where
  carrier := {R | rotate R x = x}
  one_mem' := rotate_one x
  mul_mem' := by
    intro R S hR hS
    change rotate (R * S) x = x
    rw [rotate_mul, hS, hR]
  inv_mem' := by
    intro R hR
    change rotate R⁻¹ x = x
    rw [← hR, ← rotate_mul, inv_mul_cancel, rotate_one]
    exact hR.symm

omit [Nontrivial E] in
theorem subgroup_closed (x : Sphere E) : IsClosed (subgroup x : Set (OrthogonalHaar.Group E)) :=
  isClosed_eq (Ζo.comp (continuous_id.prodMk continuous_const)) continuous_const

instance stabilizerCompact (x : Sphere E) : CompactSpace (subgroup x) :=
  isCompact_iff_compactSpace.mp (subgroup_closed x).isCompact

instance stabilizerMeasurable (x : Sphere E) : MeasurableSpace (subgroup x) := borel (subgroup x)
instance stabilizerBorel (x : Sphere E) : BorelSpace (subgroup x) := ⟨rfl⟩

def haar (x : Sphere E) : Measure (subgroup x) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (subgroup x))

instance haarProbability (x : Sphere E) : IsProbabilityMeasure (haar x) :=
  ⟨Measure.haarMeasure_self⟩

instance haarLeftInvariant (x : Sphere E) : (haar x).IsMulLeftInvariant := by
  unfold haar
  infer_instance

instance haarIsHaar (x : Sphere E) : (haar x).IsHaarMeasure := by
  unfold haar
  infer_instance

theorem Ζcl (x : Sphere E) (S : subgroup x) : (haar x).map (· * S) = haar x := by
  have hm : Measurable (fun R : subgroup x => R * S) := (continuous_mul_const S).measurable
  let : IsProbabilityMeasure ((haar x).map (· * S)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

instance haarRightInvariant (x : Sphere E) : (haar x).IsMulRightInvariant := ⟨Ζcl x⟩

omit [Nontrivial E] in
theorem fixed (x : Sphere E) (R : subgroup x) : rotate R.1 x = x := R.2

omit [Nontrivial E] in
theorem exists_latitude (x y z : Sphere E)
    (h : inner ℝ (x : E) (y : E) = inner ℝ (x : E) (z : E)) :
    ∃ R : subgroup x, rotate R.1 y = z := by
  obtain ⟨R, hR, hz⟩ := OrthogonalFrame.Ζir x y z h
  exact ⟨⟨R, hR⟩, hz⟩

omit [Nontrivial E] in

theorem same_axis (x : Sphere E) (R S : OrthogonalHaar.Group E)
    (h : rotate R x = rotate S x) : ∃ U : subgroup x, R = S * U.1 := by
  have hu : rotate (S⁻¹ * R) x = x := by
    rw [rotate_mul, h, ← rotate_mul, inv_mul_cancel, rotate_one]
  refine ⟨⟨S⁻¹ * R, hu⟩, ?_⟩
  simp

end ShadowVerification.AxisStabilizer

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.SphericalIncidenceOperator
open Spherical Profile OrthogonalIncidence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure] (hd : 1 < Module.finrank ℝ E)

def operator : Lp ℝ 2 (probability mu) →L[ℝ] Lp ℝ 2 (probability mu) :=
  Attainment.operator mu (realization mu hd)

theorem pairing (u v : Lp ℝ 2 (probability mu)) :
    inner ℝ u (operator mu hd v) =
      ∫ z, u z.1 * v z.2 ∂(realization mu hd).measure :=
  Attainment.pairing mu _ u v



theorem symmetric : (operator mu hd).toLinearMap.IsSymmetric :=
  CouplingOperator.symmetric _ _ (realization mu hd).firstMarginal
    (realization mu hd).secondMarginal (realization_swap mu hd)






theorem Ζdv
    (hc : IsCompactOperator (operator mu hd))
    (hr : Attainment.Ζjp mu (realization mu hd).measure)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ A B : Set (Sphere E), Ζx mu p A B ∧ Ζac mu p A :=
  Attainment.Ζhl mu (realization mu hd) hc hr hd p hp hp1


end ShadowVerification.SphericalIncidenceOperator

end

end

section

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.ConditionalAverage
open Spherical OrthogonalHaar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

def translated (a : Sphere E) (f : C(OrthogonalHaar.Group E, ℝ)) :
    C(AxisStabilizer.subgroup a, C(OrthogonalHaar.Group E, ℝ)) :=
  (f.comp ⟨fun z : AxisStabilizer.subgroup a × OrthogonalHaar.Group E => z.2 * z.1.1,
    continuous_snd.mul (continuous_subtype_val.comp continuous_fst)⟩).curry

def average (a : Sphere E) (f : C(OrthogonalHaar.Group E, ℝ)) : C(OrthogonalHaar.Group E, ℝ) :=
  ∫ U, translated a f U ∂AxisStabilizer.haar a

theorem Ζde (a : Sphere E) (f : C(OrthogonalHaar.Group E, ℝ))
    (R : OrthogonalHaar.Group E) :
    average a f R = ∫ U : AxisStabilizer.subgroup a, f (R * U.1) ∂AxisStabilizer.haar a :=
  ContinuousMap.integral_apply
    (memLp_one_iff_integrable.mp
      ((translated a f).memLp ℝ (p := 1) (μ := AxisStabilizer.haar a))) R

theorem average_right (a : Sphere E) (f : C(OrthogonalHaar.Group E, ℝ))
    (R : OrthogonalHaar.Group E) (S : AxisStabilizer.subgroup a) :
    average a f (R * S.1) = average a f R := by
  rw [Ζde, Ζde]
  simpa only [mul_assoc, Subgroup.coe_mul] using
    integral_mul_left_eq_self (μ := AxisStabilizer.haar a)
      (fun U : AxisStabilizer.subgroup a => f (R * U.1)) S

theorem pairing (a : Sphere E) (f w : C(OrthogonalHaar.Group E, ℝ))
    (hw : ∀ R (U : AxisStabilizer.subgroup a), w (R * U.1) = w R) :
    (∫ R, w R * average a f R ∂haar E) = ∫ R, w R * f R ∂haar E := by
  simp_rw [Ζde, ← integral_const_mul]
  let k : C(OrthogonalHaar.Group E × AxisStabilizer.subgroup a, ℝ) :=
    ⟨fun z => w z.1 * f (z.1 * z.2.1), by fun_prop⟩
  have hi : Integrable (fun z : OrthogonalHaar.Group E × AxisStabilizer.subgroup a =>
      w z.1 * f (z.1 * z.2.1)) ((haar E).prod (AxisStabilizer.haar a)) :=
    memLp_one_iff_integrable.mp
      (k.memLp ℝ (p := 1) (μ := (haar E).prod (AxisStabilizer.haar a)))
  rw [integral_integral_swap hi]
  have he (U : AxisStabilizer.subgroup a) :
      (∫ R, w R * f (R * U.1) ∂haar E) = ∫ R, w R * f R ∂haar E := by
    calc
      _ = ∫ R, w (R * U.1) * f (R * U.1) ∂haar E := by
        apply integral_congr_ae
        exact Eventually.of_forall fun R => by
          change w R * f (R * U.1) = w (R * U.1) * f (R * U.1)
          rw [hw]
      _ = _ := integral_mul_right_eq_self (fun R : OrthogonalHaar.Group E => w R * f R) U.1
  simp_rw [he]
  simp

def orbit (a : Sphere E) : C(OrthogonalHaar.Group E, Sphere E) :=
  ⟨fun R => rotate R a, Ζo.comp (continuous_id.prodMk continuous_const)⟩

theorem orbit_quotient (a : Sphere E) : Topology.IsQuotientMap (orbit a) :=
  Topology.IsQuotientMap.of_surjective_continuous
    (fun x => by obtain ⟨R, h, _⟩ := Ζcv a x; exact ⟨R, h⟩) (orbit a).continuous

theorem Ζfu (a : Sphere E) (f : C(OrthogonalHaar.Group E, ℝ)) :
    Function.FactorsThrough (average a f) (orbit a) := by
  intro R S h
  obtain ⟨U, rfl⟩ := AxisStabilizer.same_axis a R S h
  exact average_right a f S U

def descend (a : Sphere E) (f : C(OrthogonalHaar.Group E, ℝ)) : C(Sphere E, ℝ) :=
  (orbit_quotient a).lift (average a f) (Ζfu a f)

theorem descend_orbit (a : Sphere E) (f : C(OrthogonalHaar.Group E, ℝ))
    (R : OrthogonalHaar.Group E) : descend a f (rotate R a) = average a f R := by
  exact congrArg (fun g : C(OrthogonalHaar.Group E, ℝ) => g R)
    ((orbit_quotient a).lift_comp (average a f) (Ζfu a f))

def spherical (a b : Sphere E) (v : C(Sphere E, ℝ)) : C(Sphere E, ℝ) :=
  descend a (v.comp (orbit b))

theorem spherical_orbit (a b : Sphere E) (v : C(Sphere E, ℝ))
    (R : OrthogonalHaar.Group E) :
    spherical a b v (rotate R a) =
      ∫ U : AxisStabilizer.subgroup a, v (rotate (R * U.1) b) ∂AxisStabilizer.haar a := by
  rw [spherical, descend_orbit, Ζde]
  rfl

variable [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem spherical_pairing (a b : Sphere E) (u v : C(Sphere E, ℝ)) :
    (∫ x, u x * spherical a b v x ∂probability mu) =
      ∫ R : OrthogonalHaar.Group E, u (rotate R a) * v (rotate R b) ∂haar E := by
  rw [← SphericalRotation.Ζaq mu a]
  change (∫ x, u x * spherical a b v x ∂(haar E).map (orbit a)) = _
  rw [integral_map (orbit a).continuous.measurable.aemeasurable
      (show Continuous (fun x => u x * spherical a b v x) by fun_prop).aestronglyMeasurable]
  change (∫ R, u (rotate R a) * descend a (v.comp (orbit b)) (rotate R a) ∂haar E) = _
  simp_rw [descend_orbit]
  apply pairing a (v.comp (orbit b)) (u.comp (orbit a))
  intro R U
  change u (rotate (R * U.1) a) = u (rotate R a)
  rw [rotate_mul, AxisStabilizer.fixed]

end ShadowVerification.ConditionalAverage

end

end

section

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.PairLaw
open Spherical OrthogonalHaar OrthogonalIncidence ConditionalAverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]

theorem measure_eq_of_inner_eq (a b x y : Sphere E)
    (h : inner ℝ (a : E) (b : E) = inner ℝ (x : E) (y : E)) :
    OrthogonalIncidence.measure a b = OrthogonalIncidence.measure x y := by
  obtain ⟨S, ha, hb⟩ := OrthogonalFrame.Ζjg a b x y h
  have hm : Measurable (fun R : OrthogonalHaar.Group E => R * S) :=
    (continuous_mul_const S).measurable
  calc
    _ = ((haar E).map (· * S)).map (frame a b) := by rw [Ζcl]; rfl
    _ = _ := by
      rw [Measure.map_map (Ζbe a b).measurable hm]
      congr 1
      funext R
      simp only [Function.comp_apply, frame, rotate_mul, ha, hb]

variable (mu : Measure E) [mu.IsAddHaarMeasure]

theorem continuous_inner (u v : C(Sphere E, ℝ)) :
    inner ℝ (ContinuousMap.toLp 2 (probability mu) ℝ u)
      (ContinuousMap.toLp 2 (probability mu) ℝ v) =
      ∫ x, u x * v x ∂probability mu := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (probability mu) u,
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (probability mu) v] with x hx hy
  simp only [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]

theorem Ζfv (hd : 1 < Module.finrank ℝ E)
    (a b : Sphere E) (hab : inner ℝ (a : E) (b : E) = 0)
    (u v : C(Sphere E, ℝ)) :
    inner ℝ (ContinuousMap.toLp 2 (probability mu) ℝ u)
      (SphericalIncidenceOperator.operator mu hd (ContinuousMap.toLp 2 (probability mu) ℝ v)) =
      ∫ R : OrthogonalHaar.Group E, u (rotate R a) * v (rotate R b) ∂haar E := by
  rw [SphericalIncidenceOperator.pairing]
  have he : (realization mu hd).measure = OrthogonalIncidence.measure a b :=
    measure_eq_of_inner_eq (firstPoint hd) (secondPoint hd) a b
      ((Ζay hd).choose_spec.choose_spec.trans hab.symm)
  rw [he]
  have hi : (∫ z : Sphere E × Sphere E,
      (ContinuousMap.toLp 2 (probability mu) ℝ u) z.1 *
      (ContinuousMap.toLp 2 (probability mu) ℝ v) z.2 ∂OrthogonalIncidence.measure a b) =
      ∫ z : Sphere E × Sphere E, u z.1 * v z.2 ∂OrthogonalIncidence.measure a b := by
    apply integral_congr_ae
    filter_upwards [(firstMarginal mu a b).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (probability mu) u),
      (secondMarginal mu a b).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (probability mu) v)] with z hz hw
    rw [hz, hw]
  rw [hi]
  exact integral_map_of_stronglyMeasurable (Ζbe a b).measurable
    (show StronglyMeasurable (fun z : Sphere E × Sphere E => u z.1 * v z.2) by
      exact (show Continuous _ by fun_prop).stronglyMeasurable)

theorem continuous_image (hd : 1 < Module.finrank ℝ E)
    (a b : Sphere E) (hab : inner ℝ (a : E) (b : E) = 0)
    (v : C(Sphere E, ℝ)) :
    SphericalIncidenceOperator.operator mu hd (ContinuousMap.toLp 2 (probability mu) ℝ v) =
      ContinuousMap.toLp 2 (probability mu) ℝ (spherical a b v) := by
  apply ext_inner_left ℝ
  have hdense := ContinuousMap.toLp_denseRange ℝ (probability mu) ℝ
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have he := hdense.equalizer
    (show Continuous (fun u : Lp ℝ 2 (probability mu) =>
      inner ℝ u (SphericalIncidenceOperator.operator mu hd (ContinuousMap.toLp 2 (probability mu) ℝ v))) by fun_prop)
    (show Continuous (fun u : Lp ℝ 2 (probability mu) =>
      inner ℝ u (ContinuousMap.toLp 2 (probability mu) ℝ (spherical a b v))) by fun_prop)
    (show _ = _ from funext fun u => by
      change inner ℝ (ContinuousMap.toLp 2 (probability mu) ℝ u)
        (SphericalIncidenceOperator.operator mu hd (ContinuousMap.toLp 2 (probability mu) ℝ v)) =
        inner ℝ (ContinuousMap.toLp 2 (probability mu) ℝ u)
          (ContinuousMap.toLp 2 (probability mu) ℝ (spherical a b v))
      rw [Ζfv mu hd a b hab, continuous_inner, spherical_pairing])
  exact fun u => congrFun he u

end ShadowVerification.PairLaw

end

end

section

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.TwoStep
open Spherical OrthogonalHaar OrthogonalIncidence ConditionalAverage PairLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]

def sample (a b : Sphere E) (z : OrthogonalHaar.Group E × AxisStabilizer.subgroup b) :
    Sphere E × Sphere E := (rotate z.1 a, rotate (z.1 * z.2.1) a)

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem Ζat (a b : Sphere E) : Continuous (sample a b) := by
  apply Continuous.prodMk
  · exact Ζo.comp (continuous_fst.prodMk continuous_const)
  · exact Ζo.comp
      ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).prodMk continuous_const)

def measure (a b : Sphere E) : Measure (Sphere E × Sphere E) :=
  ((haar E).prod (AxisStabilizer.haar b)).map (sample a b)

instance probability (a b : Sphere E) : IsProbabilityMeasure (measure a b) :=
  Measure.isProbabilityMeasure_map (Ζat a b).measurable.aemeasurable

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem gram_sample (a b : Sphere E) (z : OrthogonalHaar.Group E × AxisStabilizer.subgroup b) :
    inner ℝ (sample a b z).1.val (sample a b z).2.val =
      inner ℝ (a : E) (rotate z.2.1 a : E) := by
  change inner ℝ (rotate z.1 a : E) (rotate (z.1 * z.2.1) a : E) = _
  rw [rotate_mul, Ζet]

variable (mu : Measure E) [mu.IsAddHaarMeasure]

theorem firstMarginal (a b : Sphere E) :
    MeasurePreserving Prod.fst (measure a b) (Spherical.probability mu) := by
  refine ⟨measurable_fst, ?_⟩
  rw [measure, Measure.map_map measurable_fst (Ζat a b).measurable]
  change ((haar E).prod (AxisStabilizer.haar b)).map ((orbit a) ∘ Prod.fst) = _
  rw [← Measure.map_map (orbit a).continuous.measurable measurable_fst, Measure.map_fst_prod]
  simp only [measure_univ, one_smul]
  exact SphericalRotation.Ζaq mu a

theorem secondMarginal (a b : Sphere E) :
    MeasurePreserving Prod.snd (measure a b) (Spherical.probability mu) := by
  refine ⟨measurable_snd, ?_⟩
  apply Measure.ext
  intro A hA
  let F : Sphere E → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hA
  have hm : Measurable (fun z : OrthogonalHaar.Group E × AxisStabilizer.subgroup b =>
      rotate (z.1 * z.2.1) a) := (Ζat a b).snd.measurable
  have hi (U : AxisStabilizer.subgroup b) :
      (∫⁻ R, F (rotate (R * U.1) a) ∂haar E) = Spherical.probability mu A := by
    simp_rw [rotate_mul]
    have hr : Measurable (fun R : OrthogonalHaar.Group E => rotate R (rotate U.1 a)) :=
      (Ζo.comp (continuous_id.prodMk continuous_const)).measurable
    rw [← lintegral_map hF hr, SphericalRotation.Ζaq mu]
    simp [F, lintegral_indicator hA]
  calc
    ((measure a b).map Prod.snd) A =
        ∫⁻ z, F (rotate (z.1 * z.2.1) a) ∂(haar E).prod (AxisStabilizer.haar b) := by
      calc
        _ = ∫⁻ y, F y ∂(measure a b).map Prod.snd := by simp [F, lintegral_indicator hA]
        _ = ∫⁻ z, F z.2 ∂measure a b := lintegral_map hF measurable_snd
        _ = _ := lintegral_map (hF.comp measurable_snd) (Ζat a b).measurable
    _ = ∫⁻ U : AxisStabilizer.subgroup b, ∫⁻ R, F (rotate (R * U.1) a)
        ∂haar E ∂AxisStabilizer.haar b := by
      exact (lintegral_prod _ (hF.comp hm).aemeasurable).trans
        (lintegral_lintegral_swap (hF.comp hm).aemeasurable)
    _ = Spherical.probability mu A := by simp_rw [hi]; simp

theorem Ζfv (hd : 1 < Module.finrank ℝ E)
    (a b : Sphere E) (hab : inner ℝ (a : E) (b : E) = 0)
    (u v : C(Sphere E, ℝ)) :
    inner ℝ (ContinuousMap.toLp 2 (Spherical.probability mu) ℝ u)
      (SphericalIncidenceOperator.operator mu hd (SphericalIncidenceOperator.operator mu hd
        (ContinuousMap.toLp 2 (Spherical.probability mu) ℝ v))) =
      ∫ z : Sphere E × Sphere E, u z.1 * v z.2 ∂measure a b := by
  have hba : inner ℝ (b : E) (a : E) = 0 := by rw [real_inner_comm, hab]
  rw [PairLaw.continuous_image mu hd b a hba v,
    PairLaw.Ζfv mu hd a b hab]
  simp_rw [spherical_orbit b a v, ← integral_const_mul]
  let k : C(OrthogonalHaar.Group E × AxisStabilizer.subgroup b, ℝ) :=
    ⟨fun z => u (sample a b z).1 * v (sample a b z).2,
      (u.continuous.comp (Ζat a b).fst).mul
        (v.continuous.comp (Ζat a b).snd)⟩
  have hi := memLp_one_iff_integrable.mp
    (k.memLp ℝ (p := 1) (μ := (haar E).prod (AxisStabilizer.haar b)))
  change (∫ R, ∫ U, k (R,U) ∂AxisStabilizer.haar b ∂haar E) = _
  rw [← integral_prod _ hi]
  exact (integral_map_of_stronglyMeasurable (Ζat a b).measurable
    (show StronglyMeasurable (fun z : Sphere E × Sphere E => u z.1 * v z.2) by
      exact (show Continuous _ by fun_prop).stronglyMeasurable)).symm

end ShadowVerification.TwoStep

end

end

section

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.Equatorial
open Spherical OrthogonalHaar AxisCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]

def embed (b : Sphere E) (y : Sphere (perpendicular b)) : Sphere E :=
  ⟨(y : perpendicular b), y.property⟩

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem Ζhc (b : Sphere E) : Continuous (embed b) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem embed_perpendicular (b : Sphere E) (y : Sphere (perpendicular b)) :
    inner ℝ (b : E) (embed b y : E) = 0 := Ζho b y

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem Ζov (b : Sphere E) (R : AxisStabilizer.subgroup b)
    (v : E) (hv : v ∈ perpendicular b) : (R.1 : E →L[ℝ] E) v ∈ perpendicular b := by
  have hb : (R.1 : E →L[ℝ] E) b = (b : E) := congrArg Subtype.val R.property
  have h := Unitary.inner_map_map R.1 (b : E) v
  rw [hb] at h
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  exact h.trans (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv)

def restriction (b : Sphere E) (R : AxisStabilizer.subgroup b) :
    perpendicular b ≃ₗᵢ[ℝ] perpendicular b where
  toFun v := ⟨(R.1 : E →L[ℝ] E) v, Ζov b R v v.property⟩
  invFun v := ⟨((R⁻¹).1 : E →L[ℝ] E) v, Ζov b R⁻¹ v v.property⟩
  left_inv v := by
    apply Subtype.ext
    change (((R⁻¹).1 * R.1 : OrthogonalHaar.Group E) : E →L[ℝ] E) v = (v : E)
    simp
  right_inv v := by
    apply Subtype.ext
    change ((R.1 * (R⁻¹).1 : OrthogonalHaar.Group E) : E →L[ℝ] E) v = (v : E)
    simp
  map_add' v w := by apply Subtype.ext; exact map_add (R.1 : E →L[ℝ] E) (v : E) (w : E)
  map_smul' t v := by apply Subtype.ext; exact map_smul (R.1 : E →L[ℝ] E) t (v : E)
  norm_map' v := Unitary.norm_map R.1 v

def Ζis (b : Sphere E) (R : AxisStabilizer.subgroup b) :
    OrthogonalHaar.Group (perpendicular b) := Unitary.linearIsometryEquiv.symm (restriction b R)

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem embed_rotate (b : Sphere E) (R : AxisStabilizer.subgroup b)
    (y : Sphere (perpendicular b)) :
    embed b (rotate (Ζis b R) y) = rotate R.1 (embed b y) := by
  apply Subtype.ext
  rfl

theorem orbit_map_eq (b a x : Sphere E)
    (h : inner ℝ (b : E) (a : E) = inner ℝ (b : E) (x : E)) :
    (AxisStabilizer.haar b).map (fun R => rotate R.1 a) =
      (AxisStabilizer.haar b).map (fun R => rotate R.1 x) := by
  obtain ⟨S, hS⟩ := AxisStabilizer.exists_latitude b a x h
  have hm : Measurable (fun R : AxisStabilizer.subgroup b => rotate R.1 a) :=
    (Ζo.comp (continuous_subtype_val.prodMk continuous_const)).measurable
  calc
    _ = ((AxisStabilizer.haar b).map (· * S)).map (fun R => rotate R.1 a) := by
      rw [AxisStabilizer.Ζcl]
    _ = _ := by
      rw [Measure.map_map hm (continuous_mul_const S).measurable]
      congr 1
      funext R
      simp only [Function.comp_apply, Subgroup.coe_mul, rotate_mul, hS]

theorem orbit_map_spherical (hd : 1 < Module.finrank ℝ E) (b a : Sphere E)
    (hba : inner ℝ (b : E) (a : E) = 0) :
    let : Nontrivial (perpendicular b) := Ζbp b hd
    (AxisStabilizer.haar b).map (fun R => rotate R.1 a) =
      (probability (Measure.addHaar : Measure (perpendicular b))).map (embed b) := by
  let : Nontrivial (perpendicular b) := Ζbp b hd
  apply Measure.ext
  intro A hA
  let F : Sphere E → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hA
  have hm (x : Sphere E) : Measurable (fun R : AxisStabilizer.subgroup b => rotate R.1 x) :=
    (Ζo.comp (continuous_subtype_val.prodMk continuous_const)).measurable
  have hc (y : Sphere (perpendicular b)) :
      (∫⁻ R : AxisStabilizer.subgroup b, F (rotate R.1 a) ∂AxisStabilizer.haar b) =
        ∫⁻ R : AxisStabilizer.subgroup b, F (rotate R.1 (embed b y)) ∂AxisStabilizer.haar b := by
    rw [← lintegral_map hF (hm a), ← lintegral_map hF (hm (embed b y)),
      orbit_map_eq b a (embed b y) (hba.trans (embed_perpendicular b y).symm)]
  calc
    ((AxisStabilizer.haar b).map (fun R => rotate R.1 a)) A =
        ∫⁻ R, F (rotate R.1 a) ∂AxisStabilizer.haar b := by
      rw [← lintegral_map hF (hm a)]
      simp [F, lintegral_indicator hA]
    _ = ∫⁻ y : Sphere (perpendicular b), ∫⁻ R, F (rotate R.1 (embed b y))
        ∂AxisStabilizer.haar b ∂probability (Measure.addHaar : Measure (perpendicular b)) := by
      simp_rw [← hc]
      simp
    _ = ∫⁻ R : AxisStabilizer.subgroup b, ∫⁻ y, F (rotate R.1 (embed b y))
        ∂probability (Measure.addHaar : Measure (perpendicular b)) ∂AxisStabilizer.haar b := by
      apply lintegral_lintegral_swap
      exact (hF.comp (Ζo.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          ((Ζhc b).comp continuous_fst))).measurable).aemeasurable
    _ = _ := by
      simp_rw [← embed_rotate]
      have hp (R : AxisStabilizer.subgroup b) :=
        (SphericalRotation.Ζae (Measure.addHaar : Measure (perpendicular b))
          (Ζis b R)).lintegral_comp (hF.comp (Ζhc b).measurable)
      have he (R : AxisStabilizer.subgroup b) :
          (∫⁻ y, F (embed b (rotate (Ζis b R) y))
            ∂probability (Measure.addHaar : Measure (perpendicular b))) =
          ∫⁻ y, F (embed b y) ∂probability (Measure.addHaar : Measure (perpendicular b)) := hp R
      simp_rw [he]
      simp only [lintegral_const, measure_univ, mul_one]
      rw [← lintegral_map hF (Ζhc b).measurable]
      simp [F, lintegral_indicator hA]

end ShadowVerification.Equatorial

end

end

section

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.InvariantPair
open Spherical OrthogonalHaar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

def diagonal (R : OrthogonalHaar.Group E) (z : Sphere E × Sphere E) :=
  (rotate R z.1, rotate R z.2)

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem Ζhv : Continuous (fun z : OrthogonalHaar.Group E ×
    (Sphere E × Sphere E) => diagonal z.1 z.2) := by
  exact (Ζo.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (Ζo.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

def gram (z : Sphere E × Sphere E) : ℝ := inner ℝ (z.1 : E) (z.2 : E)

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem Ζq : Continuous (gram (E := E)) := by unfold gram; fun_prop

abbrev GramRange (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Set.range (gram (E := E))

instance : CompactSpace (GramRange E) :=
  isCompact_iff_compactSpace.mp (isCompact_range (Ζq (E := E)))

def quotient : C(Sphere E × Sphere E, GramRange E) :=
  ⟨fun z => ⟨gram z, ⟨z, rfl⟩⟩, Ζq.subtype_mk _⟩

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem quotientMap : Topology.IsQuotientMap (quotient (E := E)) :=
  Topology.IsQuotientMap.of_surjective_continuous
    (fun ⟨t, ht⟩ => by obtain ⟨z, rfl⟩ := ht; exact ⟨z, rfl⟩) quotient.continuous

def translated (f : C(Sphere E × Sphere E, ℝ)) :
    C(OrthogonalHaar.Group E, C(Sphere E × Sphere E, ℝ)) :=
  (f.comp ⟨_, Ζhv⟩).curry

def average (f : C(Sphere E × Sphere E, ℝ)) : C(Sphere E × Sphere E, ℝ) :=
  ∫ R, translated f R ∂haar E

omit [MeasurableSpace E] [BorelSpace E] in
theorem Ζde (f : C(Sphere E × Sphere E, ℝ)) (z : Sphere E × Sphere E) :
    average f z = ∫ R, f (diagonal R z) ∂haar E :=
  ContinuousMap.integral_apply
    (memLp_one_iff_integrable.mp ((translated f).memLp ℝ (p := 1) (μ := haar E))) z

omit [MeasurableSpace E] [BorelSpace E] in
theorem average_invariant (f : C(Sphere E × Sphere E, ℝ))
    (S : OrthogonalHaar.Group E) (z : Sphere E × Sphere E) :
    average f (diagonal S z) = average f z := by
  rw [Ζde, Ζde]
  simpa only [diagonal, rotate_mul] using
    integral_mul_right_eq_self (fun R : OrthogonalHaar.Group E => f (diagonal R z)) S

omit [MeasurableSpace E] [BorelSpace E] in
theorem Ζfu (f : C(Sphere E × Sphere E, ℝ)) :
    Function.FactorsThrough (average f) (quotient (E := E)) := by
  intro z w h
  have hg : gram z = gram w := congrArg Subtype.val h
  obtain ⟨R, hx, hy⟩ := OrthogonalFrame.Ζjg z.1 z.2 w.1 w.2 hg
  have he : diagonal R z = w := Prod.ext hx hy
  rw [← he, average_invariant]

def descend (f : C(Sphere E × Sphere E, ℝ)) : C(GramRange E, ℝ) :=
  quotientMap.lift (average f) (Ζfu f)

omit [MeasurableSpace E] [BorelSpace E] in
theorem descend_quotient (f : C(Sphere E × Sphere E, ℝ)) (z : Sphere E × Sphere E) :
    descend f (quotient z) = average f z :=
  congrArg (fun g : C(Sphere E × Sphere E, ℝ) => g z)
    (quotientMap.lift_comp (average f) (Ζfu f))

def Invariant (nu : Measure (Sphere E × Sphere E)) : Prop :=
  ∀ R : OrthogonalHaar.Group E, MeasurePreserving (diagonal R) nu nu

theorem integral_average (nu : Measure (Sphere E × Sphere E)) [IsFiniteMeasure nu]
    (hn : Invariant nu) (f : C(Sphere E × Sphere E, ℝ)) :
    (∫ z, average f z ∂nu) = ∫ z, f z ∂nu := by
  simp_rw [Ζde]
  have hk : Integrable (fun z : (Sphere E × Sphere E) × OrthogonalHaar.Group E =>
      f (diagonal z.2 z.1)) (nu.prod (haar E)) :=
    memLp_one_iff_integrable.mp
      ((⟨_, f.continuous.comp (Ζhv.comp continuous_swap)⟩ :
        C((Sphere E × Sphere E) × OrthogonalHaar.Group E, ℝ)).memLp ℝ (p := 1) (μ := nu.prod (haar E)))
  haveI : SFinite nu := @MeasureTheory.instSFiniteOfSigmaFinite _ _ nu
    (MeasureTheory.IsFiniteMeasure.toSigmaFinite nu)
  rw [integral_integral_swap hk]
  have he (R : OrthogonalHaar.Group E) :
      (∫ z, f (diagonal R z) ∂nu) = ∫ z, f z ∂nu :=
    by
      rw [← integral_map (hn R).measurable.aemeasurable f.continuous.aestronglyMeasurable,
        (hn R).map_eq]
  simp_rw [he]
  simp

theorem ext_of_gram (nu eta : Measure (Sphere E × Sphere E))
    [IsFiniteMeasure nu] [IsFiniteMeasure eta] (hn : Invariant nu) (he : Invariant eta)
    (hg : nu.map gram = eta.map gram) : nu = eta := by
  have hq : nu.map quotient = eta.map quotient := by
    apply (MeasurableEmbedding.subtype_coe (isCompact_range Ζq).measurableSet).map_injective
    rw [Measure.map_map measurable_subtype_coe quotient.continuous.measurable,
      Measure.map_map measurable_subtype_coe quotient.continuous.measurable]
    exact hg
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let fc : C(Sphere E × Sphere E, ℝ) := f.toContinuousMap
  calc
    (∫ z, f z ∂nu) = ∫ z, average fc z ∂nu := (integral_average nu hn fc).symm
    _ = ∫ t, descend fc t ∂nu.map quotient := by
      rw [integral_map quotient.continuous.measurable.aemeasurable
        (descend fc).continuous.aestronglyMeasurable]
      simp_rw [descend_quotient]
    _ = ∫ t, descend fc t ∂eta.map quotient := by rw [hq]
    _ = ∫ z, average fc z ∂eta := by
      rw [integral_map quotient.continuous.measurable.aemeasurable
        (descend fc).continuous.aestronglyMeasurable]
      simp_rw [descend_quotient]
    _ = ∫ z, f z ∂eta := integral_average eta he fc

end ShadowVerification.InvariantPair

end

end

section

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.TwoStepGram
open Spherical OrthogonalHaar AxisCoordinates InvariantPair
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem product_null_iff (hd : 1 < Module.finrank ℝ E)
    (N : Set ℝ) (hN : MeasurableSet N) :
    ((probability mu).prod (probability mu)).map gram N = 0 ↔
      volume (N ∩ Ioo (-1) 1) = 0 := by
  rw [Measure.map_apply Ζq.measurable hN,
    Measure.prod_apply (hN.preimage Ζq.measurable),
    lintegral_eq_zero_iff (measurable_measure_prodMk_left
      (hN.preimage Ζq.measurable))]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists
    exact (LatitudeClass.Ζfb mu hd x N hN).mp hx
  · intro h
    exact Eventually.of_forall fun x => (LatitudeClass.Ζfb mu hd x N hN).mpr h

omit mu in
theorem twoStep_null_iff (hd : 2 < Module.finrank ℝ E) (a b : Sphere E)
    (hba : inner ℝ (b : E) (a : E) = 0) (N : Set ℝ) (hN : MeasurableSet N) :
    (TwoStep.measure a b).map gram N = 0 ↔ volume (N ∩ Ioo (-1) 1) = 0 := by
  have hd' : 1 < Module.finrank ℝ E := by omega
  let : Nontrivial (perpendicular b) := Ζbp b hd'
  have hdP : 1 < Module.finrank ℝ (perpendicular b) := by
    have he := Ζgf b
    omega
  let aP : Sphere (perpendicular b) :=
    ⟨⟨a, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hba⟩, a.property⟩
  have hg : (TwoStep.measure a b).map gram =
      (AxisStabilizer.haar b).map (fun U => inner ℝ (a : E) (rotate U.1 a : E)) := by
    rw [TwoStep.measure, Measure.map_map Ζq.measurable
      (TwoStep.Ζat a b).measurable]
    have hf : gram ∘ TwoStep.sample a b =
        (fun U : AxisStabilizer.subgroup b => inner ℝ (a : E) (rotate U.1 a : E)) ∘ Prod.snd :=
      funext (TwoStep.gram_sample a b)
    rw [hf, ← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod]
    simp
  rw [hg]
  have horbit := Equatorial.orbit_map_spherical hd' b a hba
  have he : (AxisStabilizer.haar b).map
      (fun U => inner ℝ (a : E) (rotate U.1 a : E)) =
      (probability (Measure.addHaar : Measure (perpendicular b))).map
        (fun y : Sphere (perpendicular b) => inner ℝ (aP : perpendicular b) (y : perpendicular b)) := by
    calc
      _ = ((AxisStabilizer.haar b).map (fun U => rotate U.1 a)).map
          (fun y : Sphere E => inner ℝ (a : E) (y : E)) := by
        rw [Measure.map_map (by fun_prop) (by
          exact (Ζo.comp (continuous_subtype_val.prodMk continuous_const)).measurable)]
        rfl
      _ = _ := by
        rw [horbit, Measure.map_map (by fun_prop) (Equatorial.Ζhc b).measurable]
        rfl
  rw [he, Measure.map_apply (by fun_prop) hN]
  exact LatitudeClass.Ζfb (Measure.addHaar : Measure (perpendicular b)) hdP aP N hN

theorem absolutelyContinuous (hd : 2 < Module.finrank ℝ E) (a b : Sphere E)
    (hba : inner ℝ (b : E) (a : E) = 0) :
    (TwoStep.measure a b).map gram ≪ ((probability mu).prod (probability mu)).map gram := by
  intro N hz
  let eta := ((probability mu).prod (probability mu)).map gram
  apply measure_mono_null (subset_toMeasurable eta N)
  apply (twoStep_null_iff hd a b hba (toMeasurable eta N) (measurableSet_toMeasurable _ _)).mpr
  apply (product_null_iff mu (by omega) (toMeasurable eta N) (measurableSet_toMeasurable _ _)).mp
  exact (measure_toMeasurable N).trans hz

end ShadowVerification.TwoStepGram

end

end

section

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.PairDensity
open Spherical OrthogonalHaar InvariantPair

theorem map_weighted {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (eta : Measure X) (p : X → Y) (hp : Measurable p)
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (eta.withDensity (fun x => f (p x))).map p = (eta.map p).withDensity f := by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply hp hS, withDensity_apply _ (hp hS), withDensity_apply _ hS,
    ← lintegral_indicator hS, lintegral_map (hf.indicator hS) hp,
    ← lintegral_indicator (hp hS)]
  congr 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

omit [Nontrivial E] in
theorem invariant_weight (eta : Measure (Sphere E × Sphere E)) (he : Invariant eta)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    Invariant (eta.withDensity (fun z => f (gram z))) := by
  intro R
  refine ⟨(he R).measurable, ?_⟩
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (he R).measurable hS,
    withDensity_apply _ ((he R).measurable hS), withDensity_apply _ hS,
    ← lintegral_indicator ((he R).measurable hS), ← lintegral_indicator hS]
  have hp := (he R).lintegral_comp ((hf.comp Ζq.measurable).indicator hS)
  calc
    _ = ∫⁻ z, S.indicator (fun z => f (gram z)) (diagonal R z) ∂eta := by
      congr 1
      funext z
      classical
      by_cases hz : InvariantPair.diagonal R z ∈ S
      · rw [Set.indicator_of_mem (show z ∈ InvariantPair.diagonal R ⁻¹' S from hz),
          Set.indicator_of_mem hz]
        simp only [gram, InvariantPair.diagonal, Ζet]
      · rw [Set.indicator_of_notMem (show z ∉ InvariantPair.diagonal R ⁻¹' S from hz),
          Set.indicator_of_notMem hz]
    _ = _ := hp

theorem invariant_product (mu : Measure E) [mu.IsAddHaarMeasure] :
    Invariant ((probability mu).prod (probability mu)) := by
  intro R
  exact (SphericalRotation.Ζae mu R).prod
    (SphericalRotation.Ζae mu R)

theorem invariant_twoStep (a b : Sphere E) : Invariant (TwoStep.measure a b) := by
  intro S
  have hm : Measurable (diagonal S) :=
    (Ζhv.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨hm, ?_⟩
  rw [TwoStep.measure, Measure.map_map hm (TwoStep.Ζat a b).measurable]
  let L : OrthogonalHaar.Group E × AxisStabilizer.subgroup b →
      OrthogonalHaar.Group E × AxisStabilizer.subgroup b := fun z => (S * z.1, z.2)
  have hp : MeasurePreserving L ((haar E).prod (AxisStabilizer.haar b))
      ((haar E).prod (AxisStabilizer.haar b)) :=
    (measurePreserving_mul_left (haar E) S).prod (MeasurePreserving.id _)
  have hh : diagonal S ∘ TwoStep.sample a b = TwoStep.sample a b ∘ L := by
    funext z
    simp only [Function.comp_apply, InvariantPair.diagonal, TwoStep.sample, L, rotate_mul, mul_assoc]
  rw [hh, ← Measure.map_map (TwoStep.Ζat a b).measurable hp.measurable, hp.map_eq]

theorem density_eq (nu eta : Measure (Sphere E × Sphere E))
    [IsFiniteMeasure nu] [IsFiniteMeasure eta] (hn : Invariant nu) (he : Invariant eta)
    (hac : nu.map gram ≪ eta.map gram) :
    nu = eta.withDensity (fun z => (nu.map gram).rnDeriv (eta.map gram) (gram z)) := by
  let f := (nu.map gram).rnDeriv (eta.map gram)
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hw : (eta.withDensity (fun z => f (gram z))).map gram = nu.map gram := by
    rw [map_weighted eta gram Ζq.measurable f hf]
    exact Measure.withDensity_rnDeriv_eq _ _ hac
  have hi : (∫⁻ z, f (gram z) ∂eta) ≠ ∞ := by
    rw [← lintegral_map hf Ζq.measurable]
    have hfinite := measure_ne_top (nu.map gram) Set.univ
    rw [← Measure.withDensity_rnDeriv_eq _ _ hac, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hfinite
    exact hfinite
  let : IsFiniteMeasure (eta.withDensity (fun z => f (gram z))) := isFiniteMeasure_withDensity hi
  exact ext_of_gram nu _ hn (invariant_weight eta he f hf) hw.symm


end ShadowVerification.PairDensity

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.ConstantMarginal

variable {X : Type*} [MeasurableSpace X]
  (sigma : Measure X)
  (rho : Measure (X × X))

theorem Ζfc (c : ℝ) (hc : 0 < c)
    (f : X × X → X) (hf : Measurable f)
    (hm : rho.map f = ENNReal.ofReal c • sigma) :
    MeasurePreserving f ((ENNReal.ofReal c)⁻¹ • rho) sigma := by
  refine ⟨hf, ?_⟩
  rw [Measure.map_smul, hm, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top, one_smul]

theorem Ζea (h : rho.map Prod.fst = 0) : rho = 0 := by
  exact (Measure.map_eq_zero_iff measurable_fst.aemeasurable).mp h

theorem Ζag (c : ℝ) (hc : 0 ≤ c)
    (hfst : rho.map Prod.fst = ENNReal.ofReal c • sigma)
    (hsnd : rho.map Prod.snd = ENNReal.ofReal c • sigma)
    (u v : Lp ℝ 2 sigma) : Integrable (fun z : X × X => u z.1 * v z.2) rho := by
  rcases eq_or_lt_of_le hc with he | he
  · have hc0 : c = 0 := he.symm
    subst c
    have hr : rho = 0 := Ζea rho (by simpa using hfst)
    simp [hr]
  · have hi := IncidenceRounding.Ζag sigma ((ENNReal.ofReal c)⁻¹ • rho)
      (Ζfc sigma rho c he Prod.fst measurable_fst hfst)
      (Ζfc sigma rho c he Prod.snd measurable_snd hsnd) u v
    have hscale : ENNReal.ofReal c • ((ENNReal.ofReal c)⁻¹ • rho) = rho := by
      rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr he)
        ENNReal.ofReal_ne_top, one_smul]
    have h := hi.smul_measure (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top
    rwa [hscale] at h



end ShadowVerification.ConstantMarginal

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.KernelMeasure

variable {X : Type*} [MeasurableSpace X]
  (sigma : Measure X) [IsFiniteMeasure sigma]

def joint (k : X × X → ℝ) : Measure (X × X) :=
  (sigma.prod sigma).withDensity (fun z => ENNReal.ofReal (k z))

theorem first_marginal (f : X × X → ℝ≥0∞) (hf : Measurable f) (c : ℝ≥0∞)
    (hr : ∀ x, (∫⁻ y, f (x,y) ∂sigma) = c) :
    ((sigma.prod sigma).withDensity f).map Prod.fst = c • sigma := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (hA.preimage measurable_fst)]
  have he : Prod.fst ⁻¹' A = A ×ˢ (univ : Set X) := by ext z; simp
  rw [he, setLIntegral_prod _ hf.aemeasurable.restrict]
  simp [hr]

theorem second_marginal (f : X × X → ℝ≥0∞) (hf : Measurable f) (c : ℝ≥0∞)
    (hc : ∀ y, (∫⁻ x, f (x,y) ∂sigma) = c) :
    ((sigma.prod sigma).withDensity f).map Prod.snd = c • sigma := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_snd hA, withDensity_apply _ (hA.preimage measurable_snd)]
  have he : Prod.snd ⁻¹' A = (univ : Set X) ×ˢ A := by ext z; simp
  rw [he, setLIntegral_prod_symm _ hf.aemeasurable.restrict]
  simp [hc]

omit [IsFiniteMeasure sigma] in
theorem pairing (k : X × X → ℝ) (hk : Measurable k) (h0 : ∀ z, 0 ≤ k z)
    (u v : X → ℝ) :
    (∫ z : X × X, u z.1 * v z.2 ∂joint sigma k) =
      ∫ z : X × X, k z * (u z.1 * v z.2) ∂sigma.prod sigma := by
  rw [joint, integral_withDensity_eq_integral_toReal_smul hk.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]


theorem Ζag (k : X × X → ℝ) (hk : Measurable k) (h0 : ∀ z, 0 ≤ k z)
    (c : ℝ) (hc : 0 ≤ c)
    (hir : ∀ x, Integrable (fun y => k (x,y)) sigma)
    (hic : ∀ y, Integrable (fun x => k (x,y)) sigma)
    (hr : ∀ x, (∫ y, k (x,y) ∂sigma) = c)
    (hcol : ∀ y, (∫ x, k (x,y) ∂sigma) = c)
    (u v : Lp ℝ 2 sigma) :
    Integrable (fun z : X × X => k z * (u z.1 * v z.2)) (sigma.prod sigma) := by
  have hfst : (joint sigma k).map Prod.fst = ENNReal.ofReal c • sigma := by
    apply first_marginal sigma _ hk.ennreal_ofReal
    intro x
    rw [← ofReal_integral_eq_lintegral_ofReal (hir x) (Eventually.of_forall fun y => h0 (x,y)), hr]
  have hsnd : (joint sigma k).map Prod.snd = ENNReal.ofReal c • sigma := by
    apply second_marginal sigma _ hk.ennreal_ofReal
    intro y
    rw [← ofReal_integral_eq_lintegral_ofReal (hic y) (Eventually.of_forall fun x => h0 (x,y)), hcol]
  have hi := ConstantMarginal.Ζag sigma (joint sigma k) c hc hfst hsnd u v
  have h := (integrable_withDensity_iff_integrable_smul' hk.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hi
  simpa only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul] using h

end ShadowVerification.KernelMeasure

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.SignedKernel
variable {X : Type*} [MeasurableSpace X]
  (sigma : Measure X)

def absolute (u : Lp ℝ 2 sigma) : Lp ℝ 2 sigma := (Lp.memLp u).norm.toLp (fun x => ‖u x‖)

theorem absolute_ae (u : Lp ℝ 2 sigma) :
    (absolute sigma u : X → ℝ) =ᵐ[sigma] (fun x => ‖u x‖) := MemLp.coeFn_toLp _

theorem absolute_norm (u : Lp ℝ 2 sigma) : ‖absolute sigma u‖ = ‖u‖ := by
  rw [absolute, Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]

theorem normalized_product_bound (rho : Measure (X × X))
    (hfst : MeasurePreserving Prod.fst rho sigma)
    (hsnd : MeasurePreserving Prod.snd rho sigma) (u v : Lp ℝ 2 sigma) :
    (∫ z : X × X, ‖u z.1‖ * ‖v z.2‖ ∂rho) ≤ ‖u‖ * ‖v‖ := by
  let F := CouplingOperator.operator sigma rho hfst hsnd
  have he : (∫ z : X × X, ‖u z.1‖ * ‖v z.2‖ ∂rho) =
      inner ℝ (absolute sigma u) (F (absolute sigma v)) := by
    rw [CouplingOperator.pairing]
    apply integral_congr_ae
    filter_upwards [hfst.quasiMeasurePreserving.ae (absolute_ae sigma u),
      hsnd.quasiMeasurePreserving.ae (absolute_ae sigma v)] with z hz hw
    rw [hz, hw]
  rw [he]
  calc
    _ ≤ ‖absolute sigma u‖ * ‖F (absolute sigma v)‖ := real_inner_le_norm _ _
    _ ≤ ‖absolute sigma u‖ * ‖absolute sigma v‖ :=
      mul_le_mul_of_nonneg_left (CouplingOperator.norm_apply_le sigma rho hfst hsnd _) (norm_nonneg _)
    _ = _ := by rw [absolute_norm, absolute_norm]

theorem product_bound (rho : Measure (X × X)) (c : ℝ) (hc : 0 ≤ c)
    (hfst : rho.map Prod.fst = ENNReal.ofReal c • sigma)
    (hsnd : rho.map Prod.snd = ENNReal.ofReal c • sigma) (u v : Lp ℝ 2 sigma) :
    (∫ z : X × X, ‖u z.1‖ * ‖v z.2‖ ∂rho) ≤ c * (‖u‖ * ‖v‖) := by
  rcases eq_or_lt_of_le hc with he | hp
  · subst c
    have hr := ConstantMarginal.Ζea rho (by simpa using hfst)
    simp [hr]
  · let eta := (ENNReal.ofReal c)⁻¹ • rho
    have h1 := ConstantMarginal.Ζfc sigma rho c hp Prod.fst measurable_fst hfst
    have h2 := ConstantMarginal.Ζfc sigma rho c hp Prod.snd measurable_snd hsnd
    have hb := normalized_product_bound sigma eta h1 h2 u v
    have hscale : ENNReal.ofReal c • eta = rho := by
      rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp)
        ENNReal.ofReal_ne_top, one_smul]
    calc
      _ = c * ∫ z : X × X, ‖u z.1‖ * ‖v z.2‖ ∂eta := by
        rw [← hscale, integral_smul_measure, ENNReal.toReal_ofReal hp.le, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hp.le

variable [IsFiniteMeasure sigma]

theorem norm_le (r : X × X → ℝ) (hm : Measurable r) (c : ℝ) (hc : 0 ≤ c)
    (hir : ∀ x, Integrable (fun y => ‖r (x,y)‖) sigma)
    (hic : ∀ y, Integrable (fun x => ‖r (x,y)‖) sigma)
    (hr : ∀ x, (∫ y, ‖r (x,y)‖ ∂sigma) = c)
    (hcol : ∀ y, (∫ x, ‖r (x,y)‖ ∂sigma) = c)
    (T : Lp ℝ 2 sigma →L[ℝ] Lp ℝ 2 sigma)
    (hp : ∀ u v, inner ℝ u (T v) =
      ∫ z : X × X, r z * (u z.1 * v z.2) ∂sigma.prod sigma) : ‖T‖ ≤ c := by
  let rho := KernelMeasure.joint sigma (fun z => ‖r z‖)
  have hfst : rho.map Prod.fst = ENNReal.ofReal c • sigma := by
    apply KernelMeasure.first_marginal sigma _ hm.norm.ennreal_ofReal
    intro x
    rw [← ofReal_integral_eq_lintegral_ofReal (hir x) (Eventually.of_forall fun _ => norm_nonneg _), hr]
  have hsnd : rho.map Prod.snd = ENNReal.ofReal c • sigma := by
    apply KernelMeasure.second_marginal sigma _ hm.norm.ennreal_ofReal
    intro y
    rw [← ofReal_integral_eq_lintegral_ofReal (hic y) (Eventually.of_forall fun _ => norm_nonneg _), hcol]
  have hb (u v : Lp ℝ 2 sigma) : ‖inner ℝ u (T v)‖ ≤ c * (‖u‖ * ‖v‖) := by
    rw [hp]
    calc
      _ ≤ ∫ z : X × X, ‖r z * (u z.1 * v z.2)‖ ∂sigma.prod sigma := norm_integral_le_integral_norm _
      _ = ∫ z : X × X, ‖u z.1‖ * ‖v z.2‖ ∂rho := by
        change _ = ∫ z : X × X, (fun x => ‖u x‖) z.1 * (fun y => ‖v y‖) z.2
          ∂KernelMeasure.joint sigma (fun z => ‖r z‖)
        rw [KernelMeasure.pairing sigma (fun z => ‖r z‖) hm.norm (fun z => norm_nonneg (r z))
          (fun x => ‖u x‖) (fun y => ‖v y‖)]
        simp only [norm_mul]
      _ ≤ _ := product_bound sigma rho c hc hfst hsnd u v
  apply T.opNorm_le_bound hc
  intro v
  have h := hb (T v) v
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
  by_cases hz : ‖T v‖ = 0
  · rw [hz]
    exact mul_nonneg hc (norm_nonneg v)
  · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg (T v)) (Ne.symm hz))).mp
    calc
      ‖T v‖ * ‖T v‖ = ‖T v‖ ^ 2 := (pow_two _).symm
      _ ≤ c * (‖T v‖ * ‖v‖) := h
      _ = ‖T v‖ * (c * ‖v‖) := by ring

end ShadowVerification.SignedKernel

end

end

section

noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace ShadowVerification.CompactFeature

variable {X H : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def continuousLinear (k : C(X,H)) : H →L[ℝ] C(X,ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun x => inner ℝ u (k x), by fun_prop⟩
      map_add' := by intros; ext; simp [inner_add_left]
      map_smul' := by intros; ext; simp [real_inner_smul_left] }
    ‖k‖ (fun u => by
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      intro x
      exact (norm_inner_le_norm u (k x)).trans
        (by nlinarith [k.norm_coe_le_norm x, norm_nonneg u]))

variable (mu : Measure X) [IsFiniteMeasure mu]

def operator (k : C(X,H)) : H →L[ℝ] Lp ℝ 2 mu :=
  (ContinuousMap.toLp 2 mu ℝ).comp (continuousLinear k)

theorem coe_ae (k : C(X,H)) (u : H) :
    (operator mu k u : X → ℝ) =ᵐ[mu] (fun x => inner ℝ u (k x)) :=
  ContinuousMap.coeFn_toLp mu (continuousLinear k u)

theorem norm_sq (k : C(X,H)) (u : H) :
    ‖operator mu k u‖ ^ 2 = ∫ x, (inner ℝ u (k x)) ^ 2 ∂mu := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_ae mu k u] with x hx
  simp [hx, pow_two]

theorem weak_to_strong (k : C(X,H)) (u : ℕ → H) (v : H)
    (hu : HilbertWeak.Converges u v) (R : ℝ) (hR : ∀ j, ‖u j‖ ≤ R) :
    Tendsto (fun j => operator mu k (u j)) atTop (𝓝 (operator mu k v)) := by
  have hR0 : 0 ≤ R := (norm_nonneg (u 0)).trans (hR 0)
  let B : ℝ := (R + ‖v‖) * ‖k‖
  have hB : 0 ≤ B := mul_nonneg (by positivity) (norm_nonneg k)
  have hb (j : ℕ) (x : X) : |inner ℝ (u j - v) (k x)| ≤ B := by
    have hn : ‖u j - v‖ ≤ R + ‖v‖ := (norm_sub_le _ _).trans (by linarith [hR j])
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hn (k.norm_coe_le_norm x) (norm_nonneg _) (by positivity))
  have ht : Tendsto (fun j => ∫ x, (inner ℝ (u j - v) (k x)) ^ 2 ∂mu)
      atTop (𝓝 (∫ _x : X, (0 : ℝ) ∂mu)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
    · intro j
      exact (show Continuous (fun x => (inner ℝ (u j - v) (k x)) ^ 2) by
        fun_prop).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hb j x, abs_nonneg (inner ℝ (u j - v) (k x)),
          sq_abs (inner ℝ (u j - v) (k x))]
    · exact Eventually.of_forall fun x => by
        have h := ((hu (k x)).sub_const (inner ℝ v (k x))).pow 2
        simpa only [inner_sub_left, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using h
  have hs : Tendsto (fun j => ‖operator mu k (u j) - operator mu k v‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [← norm_sq mu k, map_sub, integral_zero] using ht
  have hn := (Real.continuous_sqrt.tendsto 0).comp hs
  change Tendsto (fun j => Real.sqrt (‖operator mu k (u j) - operator mu k v‖ ^ 2))
    atTop (𝓝 (Real.sqrt 0)) at hn
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hn
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

theorem compact [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (k : C(X,H)) :
    IsCompactOperator (operator mu k) := by
  have hseq : IsSeqCompact (operator mu k '' closedBall (0 : H) 1) := by
    intro a ha
    choose u hu hTu using ha
    have hub (j : ℕ) : ‖u j‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hu j
    obtain ⟨v, s, hs, hv⟩ := HilbertWeak.Ζdg u 1 hub
    have hvb := CompactSquare.Ζot (u ∘ s) v hv 1 (fun j => hub (s j))
    refine ⟨operator mu k v,
      ⟨v, by simpa only [mem_closedBall, dist_zero_right] using hvb, rfl⟩, s, hs, ?_⟩
    change Tendsto (fun j => a (s j)) atTop (𝓝 (operator mu k v))
    simpa only [Function.comp_apply, hTu] using
      weak_to_strong mu k (u ∘ s) v hv 1 (fun j => hub (s j))
  apply (isCompactOperator_iff_image_closedBall_subset_compact (operator mu k).toLinearMap
    (show (0 : ℝ) < 1 by norm_num)).mpr
  exact ⟨_, hseq.isCompact, Subset.rfl⟩

end ShadowVerification.CompactFeature

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.ContinuousKernel

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (mu : Measure X) (nu : Measure Y) [IsFiniteMeasure mu] [IsFiniteMeasure nu]

def sections (k : C(X × Y,ℝ)) : C(X,Lp ℝ 2 nu) :=
  ⟨fun x => ContinuousMap.toLp 2 nu ℝ (k.curry x),
    (ContinuousMap.toLp 2 nu ℝ).continuous.comp k.curry.continuous⟩

def operator (k : C(X × Y,ℝ)) : Lp ℝ 2 nu →L[ℝ] Lp ℝ 2 mu :=
  CompactFeature.operator mu (sections nu k)

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem section_pairing (k : C(X × Y,ℝ)) (v : Lp ℝ 2 nu) (x : X) :
    inner ℝ v (sections nu k x) = ∫ y, k (x,y) * v y ∂nu := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) nu (k.curry x)] with y hy
  change inner ℝ (v y) (ContinuousMap.toLp 2 nu ℝ (k.curry x) y) = _
  rw [hy]
  simp only [RCLike.inner_apply, conj_trivial, ContinuousMap.curry_apply, mul_comm]

theorem coe_ae (k : C(X × Y,ℝ)) (v : Lp ℝ 2 nu) :
    (operator mu nu k v : X → ℝ) =ᵐ[mu] (fun x => ∫ y, k (x,y) * v y ∂nu) := by
  filter_upwards [CompactFeature.coe_ae mu (sections nu k) v] with x hx
  exact hx.trans (section_pairing nu k v x)

variable [OpensMeasurableSpace (X × Y)]

omit [BorelSpace X] [BorelSpace Y] in
theorem Ζag (k : C(X × Y,ℝ)) (u : Lp ℝ 2 mu) (v : Lp ℝ 2 nu) :
    Integrable (fun z : X × Y => k z * (u z.1 * v z.2)) (mu.prod nu) :=
  ((WeakIndicators.integrable mu u).mul_prod (WeakIndicators.integrable nu v)).bdd_mul
    k.continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => k.norm_coe_le_norm z)

theorem pairing (k : C(X × Y,ℝ)) (u : Lp ℝ 2 mu) (v : Lp ℝ 2 nu) :
    inner ℝ u (operator mu nu k v) =
      ∫ z : X × Y, k z * (u z.1 * v z.2) ∂mu.prod nu := by
  rw [L2.inner_def, integral_prod _ (Ζag mu nu k u v)]
  apply integral_congr_ae
  filter_upwards [coe_ae mu nu k v] with x hx
  rw [hx]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring

omit [OpensMeasurableSpace (X × Y)] in

theorem compact [IsSeparable nu] (k : C(X × Y,ℝ)) :
    IsCompactOperator (operator mu nu k) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  exact CompactFeature.compact mu (sections nu k)

end ShadowVerification.ContinuousKernel

end

end

section

noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace ShadowVerification.SphericalKernel
open Spherical OrthogonalHaar SphericalRotation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem row_integral_eq (k : Sphere E × Sphere E → ℝ) (hk : Measurable k)
    (hi : ∀ R : OrthogonalHaar.Group E, ∀ x y : Sphere E,
      k (rotate R x, rotate R y) = k (x,y)) (x z : Sphere E) :
    (∫ y, k (x,y) ∂probability mu) = ∫ y, k (z,y) ∂probability mu := by
  obtain ⟨R, hR, _⟩ := Ζcv x z
  have hf : StronglyMeasurable (fun y : Sphere E => k (z,y)) :=
    (hk.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  have h := integral_map_of_stronglyMeasurable (μ := probability mu)
    (Ζae mu R).measurable hf
  rw [(Ζae mu R).map_eq] at h
  calc
    (∫ y, k (x,y) ∂probability mu) = ∫ y, k (z,rotate R y) ∂probability mu := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by simpa only [hR] using (hi R x y).symm
    _ = ∫ y, k (z,y) ∂probability mu := h.symm

theorem Ζen (k : Sphere E × Sphere E → ℝ)
    (hi : ∀ R : OrthogonalHaar.Group E, ∀ x y : Sphere E,
      k (rotate R x, rotate R y) = k (x,y)) (z : Sphere E)
    (hz : Integrable (fun y => k (z,y)) (probability mu)) (x : Sphere E) :
    Integrable (fun y => k (x,y)) (probability mu) := by
  obtain ⟨R, hR, _⟩ := Ζcv x z
  have h := (Ζae mu R).integrable_comp_of_integrable hz
  have he : (fun y => k (z,y)) ∘ rotate R = (fun y => k (x,y)) := by
    funext y
    simpa only [Function.comp_apply, hR] using hi R x y
  rwa [he] at h

def gap (z : Sphere E × Sphere E) : ℝ :=
  max 0 (1 - (inner ℝ (z.1 : E) (z.2 : E)) ^ 2)













end ShadowVerification.SphericalKernel

end

end

section

noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal BoundedContinuousFunction
namespace ShadowVerification.ZonalCompactness
open Spherical OrthogonalHaar InvariantPair
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

def law : Measure ℝ := ((probability mu).prod (probability mu)).map gram

instance : IsProbabilityMeasure (law mu) :=
  Measure.isProbabilityMeasure_map Ζq.measurable.aemeasurable

omit [Nontrivial E] [mu.IsAddHaarMeasure] in
theorem global_integrable (h : ℝ → ℝ) (hi : Integrable h (law mu)) :
    Integrable (fun z : Sphere E × Sphere E => h (gram z))
      ((probability mu).prod (probability mu)) :=
  (integrable_map_measure hi.aestronglyMeasurable Ζq.measurable.aemeasurable).mp hi

theorem Ζen (h : ℝ → ℝ) (hi : Integrable h (law mu)) (x : Sphere E) :
    Integrable (fun y : Sphere E => h (gram (x,y))) (probability mu) := by
  obtain ⟨z, hz⟩ := (global_integrable mu h hi).prod_right_ae.exists
  apply SphericalKernel.Ζen mu (fun w => h (gram w)) _ z hz x
  intro R a b
  simp only [gram, Ζet]

theorem Ζmf (h : ℝ → ℝ) (hm : Measurable h) (hi : Integrable h (law mu))
    (x : Sphere E) :
    (∫ y : Sphere E, h (gram (x,y)) ∂probability mu) = ∫ t, h t ∂law mu := by
  have he (z : Sphere E) :
      (∫ y : Sphere E, h (gram (z,y)) ∂probability mu) =
        ∫ y : Sphere E, h (gram (x,y)) ∂probability mu := by
    apply SphericalKernel.row_integral_eq mu (fun w => h (gram w)) (hm.comp Ζq.measurable) _ z x
    intro R a b
    simp only [gram, Ζet]
  change _ = ∫ t, h t ∂((probability mu).prod (probability mu)).map gram
  rw [integral_map Ζq.measurable.aemeasurable hm.aestronglyMeasurable,
    integral_prod _ (global_integrable mu h hi)]
  simp_rw [he]
  simp

theorem Ζag (h : ℝ → ℝ) (hm : Measurable h) (h0 : ∀ t, 0 ≤ h t)
    (hi : Integrable h (law mu)) (u v : Lp ℝ 2 (probability mu)) :
    Integrable (fun z : Sphere E × Sphere E => h (gram z) * (u z.1 * v z.2))
      ((probability mu).prod (probability mu)) := by
  refine KernelMeasure.Ζag (probability mu) (fun z => h (gram z)) (hm.comp Ζq.measurable)
    (fun z => h0 (gram z)) (∫ t, h t ∂law mu) (integral_nonneg h0)
    (Ζen mu h hi) ?_ ?_ ?_ u v
  · intro y
    simpa only [gram, real_inner_comm (y : E)] using Ζen mu h hi y
  · exact Ζmf mu h hm hi
  · intro y
    simpa only [gram, real_inner_comm (y : E)] using Ζmf mu h hm hi y

def Ζkv (g : ℝ →ᵇ ℝ) : C(Sphere E × Sphere E, ℝ) :=
  ⟨fun z => g (gram z), g.continuous.comp Ζq⟩

theorem norm_error (h : ℝ → ℝ) (hm : Measurable h) (h0 : ∀ t, 0 ≤ h t)
    (hi : Integrable h (law mu))
    (T : Lp ℝ 2 (probability mu) →L[ℝ] Lp ℝ 2 (probability mu))
    (hp : ∀ u v, inner ℝ u (T v) = ∫ z : Sphere E × Sphere E,
      h (gram z) * (u z.1 * v z.2) ∂(probability mu).prod (probability mu))
    (g : ℝ →ᵇ ℝ) (hg : Integrable g (law mu)) :
    ‖T - ContinuousKernel.operator (probability mu) (probability mu) (Ζkv g)‖ ≤
      ∫ t, ‖h t - g t‖ ∂law mu := by
  let r : ℝ → ℝ := fun t => h t - g t
  have hrm : Measurable r := hm.sub g.continuous.measurable
  have hri : Integrable r (law mu) := hi.sub hg
  apply SignedKernel.norm_le (probability mu) (fun z => r (gram z))
    (hrm.comp Ζq.measurable) _ (integral_nonneg fun _ => norm_nonneg _)
    (Ζen mu (fun t => ‖r t‖) hri.norm)
  · intro y
    simpa only [gram, real_inner_comm (y : E)] using Ζen mu (fun t => ‖r t‖) hri.norm y
  · exact Ζmf mu (fun t => ‖r t‖) hrm.norm hri.norm
  · intro y
    simpa only [gram, real_inner_comm (y : E)] using Ζmf mu (fun t => ‖r t‖) hrm.norm hri.norm y
  · intro u v
    change inner ℝ u (T v - ContinuousKernel.operator _ _ _ v) = _
    rw [inner_sub_right, hp, ContinuousKernel.pairing]
    rw [← integral_sub (Ζag mu h hm h0 hi u v)
      (ContinuousKernel.Ζag (probability mu) (probability mu) (Ζkv g) u v)]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change h (gram z) * (u z.1 * v z.2) - g (gram z) * (u z.1 * v z.2) =
        (h (gram z) - g (gram z)) * (u z.1 * v z.2)
      ring

theorem compact (h : ℝ → ℝ) (hm : Measurable h) (h0 : ∀ t, 0 ≤ h t)
    (hi : Integrable h (law mu))
    (T : Lp ℝ 2 (probability mu) →L[ℝ] Lp ℝ 2 (probability mu))
    (hp : ∀ u v, inner ℝ u (T v) = ∫ z : Sphere E × Sphere E,
      h (gram z) * (u z.1 * v z.2) ∂(probability mu).prod (probability mu)) :
    IsCompactOperator T := by
  have he (j : ℕ) : ∃ g : ℝ →ᵇ ℝ,
      (∫ t, ‖h t - g t‖ ∂law mu) ≤ 1 / ((j : ℝ) + 1) ∧ Integrable g (law mu) :=
    hi.exists_boundedContinuous_integral_sub_le (by positivity)
  choose g hg hgi using he
  let K (j : ℕ) := ContinuousKernel.operator (probability mu) (probability mu) (Ζkv (g j))
  have he (j : ℕ) : ‖T - K j‖ ≤ 1 / ((j : ℝ) + 1) :=
    (norm_error mu h hm h0 hi T hp (g j) (hgi j)).trans (hg j)
  have ht : Tendsto K atTop (𝓝 T) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h := squeeze_zero (fun j => norm_nonneg (T - K j)) he
      tendsto_one_div_add_atTop_nhds_zero_nat
    convert h using 1
    all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
    funext j
    exact norm_sub_rev _ _
  exact isCompactOperator_of_tendsto ht
    (Eventually.of_forall fun j => ContinuousKernel.compact _ _ _)

end ShadowVerification.ZonalCompactness

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.SingularKernel
open Spherical OrthogonalHaar SphericalKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def kernel (beta : ℝ) (z : Sphere E × Sphere E) : ℝ := beta / Real.sqrt (gap z)





def scale (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem scale_tendsto : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat


variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]







end ShadowVerification.SingularKernel

end

end

section

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.HaarDensity
open Spherical OrthogonalHaar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]

def lift (A : Set (Sphere E)) (x : Sphere E) : Set (OrthogonalHaar.Group E) :=
  (fun R => rotate R x) ⁻¹' A

omit [Nontrivial E] in
theorem Ζie (A : Set (Sphere E)) (hA : MeasurableSet A) (x : Sphere E) :
    MeasurableSet (lift A x) :=
  hA.preimage (Ζo.comp (continuous_id.prodMk continuous_const)).measurable

def average (A : Set (Sphere E)) (x : Sphere E) (r : ℝ) : ℝ≥0∞ :=
  haar E (lift A x ∩ closedBall 1 r) / haar E (closedBall 1 r)

def representative (A : Set (Sphere E)) : Set (Sphere E) :=
  {x | Tendsto (fun j => average A x (SingularKernel.scale j)) atTop (𝓝 1)}

theorem average_measurable (A : Set (Sphere E)) (hA : MeasurableSet A) (r : ℝ) :
    Measurable (fun x => average A x r) := by
  have hrot : Measurable (fun z : Sphere E × OrthogonalHaar.Group E => rotate z.2 z.1) :=
    (Ζo.comp continuous_swap).measurable
  have hset : MeasurableSet {z : Sphere E × OrthogonalHaar.Group E |
      rotate z.2 z.1 ∈ A ∧ z.2 ∈ closedBall 1 r} :=
    (hA.preimage hrot).inter (isClosed_closedBall.measurableSet.preimage measurable_snd)
  have hi := (measurable_const.indicator hset : Measurable
    (fun z : Sphere E × OrthogonalHaar.Group E =>
      {z : Sphere E × OrthogonalHaar.Group E |
        rotate z.2 z.1 ∈ A ∧ z.2 ∈ closedBall 1 r}.indicator (fun _ => (1 : ℝ≥0∞)) z )).lintegral_prod_right' (ν := haar E)
  have he (x : Sphere E) :
      (∫⁻ R, {z : Sphere E × OrthogonalHaar.Group E |
        rotate z.2 z.1 ∈ A ∧ z.2 ∈ closedBall 1 r}.indicator (fun _ => (1 : ℝ≥0∞)) (x,R) ∂haar E) =
      haar E (lift A x ∩ closedBall 1 r) := by
    change (∫⁻ R, (lift A x ∩ closedBall 1 r).indicator (fun _ => (1 : ℝ≥0∞)) R ∂haar E) = _
    rw [lintegral_indicator ((Ζie A hA x).inter isClosed_closedBall.measurableSet)]
    simp
  simp_rw [he] at hi
  exact hi.div measurable_const

theorem Ζek (A : Set (Sphere E)) (hA : MeasurableSet A) :
    MeasurableSet (representative A) :=
  measurableSet_tendsto (𝓝 (1 : ℝ≥0∞)) (fun j => average_measurable A hA (SingularKernel.scale j))

theorem Ζns (A : Set (Sphere E)) (hA : MeasurableSet A)
    (x : Sphere E) (S : OrthogonalHaar.Group E) (r : ℝ) :
    average A (rotate S x) r =
      haar E (lift A x ∩ closedBall S r) / haar E (closedBall S r) := by
  have hp : MeasurePreserving (fun R : OrthogonalHaar.Group E => R * S) (haar E) (haar E) :=
    ⟨(continuous_mul_const S).measurable, Ζcl E S⟩
  have hb : (fun R : OrthogonalHaar.Group E => R * S) ⁻¹' closedBall S r = closedBall 1 r := by
    ext R
    simp only [mem_preimage, mem_closedBall]
    rw [show dist (R * S) S = dist R 1 by
      simpa only [one_mul] using OrthogonalFrame.dist_mul_right R 1 S]
  have hl : (fun R : OrthogonalHaar.Group E => R * S) ⁻¹' lift A x = lift A (rotate S x) := by
    ext R
    simp only [lift, mem_preimage, rotate_mul]
  rw [← hp.measure_preimage ((Ζie A hA x).inter isClosed_closedBall.measurableSet).nullMeasurableSet,
    ← hp.measure_preimage isClosed_closedBall.measurableSet.nullMeasurableSet, preimage_inter, hb, hl]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in

theorem ae_group_density (A : Set (OrthogonalHaar.Group E)) (hA : MeasurableSet A) :
    ∀ᵐ R ∂haar E, Tendsto
      (fun r => haar E (A ∩ closedBall R r) / haar E (closedBall R r)) (𝓝[>] 0)
      (𝓝 (A.indicator 1 R)) := by
  let j : OrthogonalHaar.Group E → (E →L[ℝ] E) := Subtype.val
  have hjc : Topology.IsClosedEmbedding j := isClosed_unitary.isClosedEmbedding_subtypeVal
  have hj : MeasurableEmbedding j := hjc.measurableEmbedding
  have himage : MeasurableSet (j '' A) := hj.measurableSet_image.mpr hA
  have hd := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet ((haar E).map j) himage
  have hp := ae_of_ae_map hj.measurable.aemeasurable hd
  filter_upwards [hp] with R hR
  have he (r : ℝ) :
      ((haar E).map j) (j '' A ∩ closedBall (j R) r) /
        ((haar E).map j) (closedBall (j R) r) =
      haar E (A ∩ closedBall R r) / haar E (closedBall R r) := by
    rw [Measure.map_apply hj.measurable (himage.inter isClosed_closedBall.measurableSet),
      Measure.map_apply hj.measurable isClosed_closedBall.measurableSet,
      preimage_inter, preimage_image_eq A hj.injective]
    rfl
  have hm : j R ∈ j '' A ↔ R ∈ A := by
    simp only [mem_image, hj.injective.eq_iff, exists_eq_right]
  have hv : (j '' A).indicator (1 : (E →L[ℝ] E) → ℝ≥0∞) (j R) = A.indicator 1 R := by
    by_cases ha : R ∈ A
    · simp [indicator_of_mem ha, indicator_of_mem (hm.mpr ha)]
    · simp [indicator_of_notMem ha, indicator_of_notMem (mt hm.mp ha)]
  simpa only [he, hv] using hR

variable (mu : Measure E) [mu.IsAddHaarMeasure]

theorem representative_ae (A : Set (Sphere E)) (hA : MeasurableSet A) (x : Sphere E) :
    representative A =ᵐ[probability mu] A := by
  have hd := ae_group_density (lift A x) (Ζie A hA x)
  have hs : Tendsto SingularKernel.scale atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨SingularKernel.scale_tendsto,
      Eventually.of_forall SingularKernel.scale_pos⟩
  have he : ∀ᵐ R ∂haar E, (rotate R x ∈ representative A ↔ rotate R x ∈ A) := by
    filter_upwards [hd] with R hR
    have ht := hR.comp hs
    simp_rw [← Ζns A hA x R] at ht
    change Tendsto (fun j => average A (rotate R x) (SingularKernel.scale j)) atTop
      (𝓝 ((lift A x).indicator 1 R)) at ht
    by_cases hm : rotate R x ∈ A
    · have hl : R ∈ lift A x := hm
      simp only [indicator_of_mem hl, Pi.one_apply] at ht
      exact ⟨fun _ => hm, fun _ => ht⟩
    · have hl : R ∉ lift A x := hm
      simp only [indicator_of_notMem hl] at ht
      refine ⟨fun h => ?_, fun h => (hm h).elim⟩
      have hz : (1 : ℝ≥0∞) = 0 := tendsto_nhds_unique h ht
      exact (one_ne_zero hz).elim
  have hm : Measurable (fun R : OrthogonalHaar.Group E => rotate R x) :=
    (Ζo.comp (continuous_id.prodMk continuous_const)).measurable
  rw [← SphericalRotation.Ζaq mu x]
  have hP : MeasurableSet {y | y ∈ representative A ↔ y ∈ A} :=
    (Ζek A hA).iff hA
  have hf := (ae_map_iff hm.aemeasurable hP).mpr he
  filter_upwards [hf] with y hy
  exact propext hy

theorem Ζna (A : Set (Sphere E)) (hA : MeasurableSet A) (x : Sphere E) :
    area mu (representative A) = area mu A := by
  unfold area Measure.real
  rw [measure_congr (representative_ae mu A hA x)]

end ShadowVerification.HaarDensity

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.IncidenceCompactness
open Spherical SphericalKernel SingularKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]
  (beta : ℝ) (hb : 0 ≤ beta) (x : Sphere E)
  (hi : Integrable (fun y => kernel beta (x,y)) (probability mu))
  (T : Lp ℝ 2 (probability mu) →L[ℝ] Lp ℝ 2 (probability mu))
  (hp : ∀ u v, inner ℝ u (T v) = ∫ z : Sphere E × Sphere E,
    kernel beta z * (u z.1 * v z.2) ∂(probability mu).prod (probability mu))

include hb hi hp








end ShadowVerification.IncidenceCompactness

end

end

section

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace ShadowVerification.IncidenceRecovery
open Spherical OrthogonalHaar HaarDensity

theorem ratio_sum_le_one {X : Type*} [MeasurableSpace X] (nu : Measure X)
    (A B U : Set X) (hB : MeasurableSet B) (hU : MeasurableSet U)
    (hz : nu (A ∩ B) = 0) :
    nu (A ∩ U) / nu U + nu (B ∩ U) / nu U ≤ 1 := by
  have hi : nu ((A ∩ U) ∩ (B ∩ U)) = 0 :=
    measure_mono_null (by intro x hx; exact ⟨hx.1.1, hx.2.1⟩) hz
  have hs : nu (A ∩ U) + nu (B ∩ U) ≤ nu U := by
    rw [← measure_union_add_inter (A ∩ U) (hB.inter hU), hi, add_zero]
    apply measure_mono
    intro x hx
    rcases hx with hx | hx
    · exact hx.2
    · exact hx.2
  rw [← ENNReal.add_div]
  exact (ENNReal.div_le_div_right hs _).trans ENNReal.div_self_le_one

theorem Ζow {X : Type*} [MeasurableSpace X] (nu : Measure X)
    (A B : Set X) (hB : MeasurableSet B) (U : ℕ → Set X)
    (hU : ∀ j, MeasurableSet (U j)) (hz : nu (A ∩ B) = 0)
    (ha : Tendsto (fun j => nu (A ∩ U j) / nu (U j)) atTop (𝓝 1))
    (hb : Tendsto (fun j => nu (B ∩ U j) / nu (U j)) atTop (𝓝 1)) : False := by
  have h : (1 : ℝ≥0∞) + 1 ≤ 1 := le_of_tendsto (ha.add hb)
    (Eventually.of_forall fun j => ratio_sum_le_one nu A B (U j) hB (hU j) hz)
  norm_num at h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [MeasurableSpace E] [BorelSpace E]

theorem representatives_avoid (a b : Sphere E)
    (hab : inner ℝ (a : E) (b : E) = 0)
    (D C : Set (Sphere E)) (hD : MeasurableSet D) (hC : MeasurableSet C)
    (hz : OrthogonalIncidence.measure a b (D ×ˢ C) = 0) :
    Avoids (representative D) (representative C) := by
  rw [OrthogonalIncidence.measure, Measure.map_apply
    (OrthogonalIncidence.Ζbe a b).measurable (hD.prod hC)] at hz
  change haar E (lift D a ∩ lift C b) = 0 at hz
  intro x hx y hy hxy
  obtain ⟨R, hRx, hRy⟩ := OrthogonalFrame.exists_pair a b x y hab hxy
  have hd : Tendsto (fun j => haar E (lift D a ∩ closedBall R (SingularKernel.scale j)) /
      haar E (closedBall R (SingularKernel.scale j))) atTop (𝓝 1) := by
    simp_rw [← Ζns D hD a R, hRx]
    exact hx
  have hc : Tendsto (fun j => haar E (lift C b ∩ closedBall R (SingularKernel.scale j)) /
      haar E (closedBall R (SingularKernel.scale j))) atTop (𝓝 1) := by
    simp_rw [← Ζns C hC b R, hRy]
    exact hy
  exact Ζow (haar E) (lift D a) (lift C b)
    (Ζie C hC b) (fun j => closedBall R (SingularKernel.scale j))
    (fun _ => isClosed_closedBall.measurableSet) hz hd hc

variable (mu : Measure E) [mu.IsAddHaarMeasure]

theorem pointwiseRecovery (hd : 1 < Module.finrank ℝ E) :
    Attainment.Ζjp mu (OrthogonalIncidence.realization mu hd).measure := by
  intro D C hD hC hz
  let a := OrthogonalIncidence.firstPoint (E := E) hd
  let b := OrthogonalIncidence.secondPoint (E := E) hd
  refine ⟨representative D, representative C, Ζek D hD,
    Ζek C hC, Ζna mu D hD a,
    Ζna mu C hC b, ?_⟩
  exact representatives_avoid a b (OrthogonalIncidence.Ζay hd).choose_spec.choose_spec
    D C hD hC hz

theorem Ζdv (hd : 1 < Module.finrank ℝ E)
    (hc : IsCompactOperator (SphericalIncidenceOperator.operator mu hd))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ A B : Set (Sphere E), Profile.Ζx mu p A B ∧ Profile.Ζac mu p A :=
  SphericalIncidenceOperator.Ζdv mu hd hc (pointwiseRecovery mu hd) p hp0 hp1

end ShadowVerification.IncidenceRecovery

end

end

section

noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace ShadowVerification.IncidenceAttainment
open Spherical OrthogonalHaar InvariantPair ZonalCompactness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

def Ζeb (a b : Sphere E) :
    Lp ℝ 2 (probability mu) →L[ℝ] Lp ℝ 2 (probability mu) :=
  CouplingOperator.operator (probability mu) (TwoStep.measure a b)
    (TwoStep.firstMarginal mu a b) (TwoStep.secondMarginal mu a b)

def Ζhm (a b : Sphere E) (t : ℝ) : ℝ :=
  ((TwoStep.measure a b).map gram |>.rnDeriv (law mu)) t |>.toReal

omit [BorelSpace E] [mu.IsAddHaarMeasure] in
theorem Ζit (a b : Sphere E) : Measurable (Ζhm mu a b) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

omit [mu.IsAddHaarMeasure] in
theorem scalarDensity_integrable (a b : Sphere E) : Integrable (Ζhm mu a b) (law mu) := by
  unfold Ζhm
  exact integrableOn_univ.mp
    (Measure.integrableOn_toReal_rnDeriv (μ := (TwoStep.measure a b).map gram) (ν := law mu)
      (s := Set.univ) (measure_ne_top _ _))

theorem joint_eq (hd : 2 < Module.finrank ℝ E) (a b : Sphere E)
    (hba : inner ℝ (b : E) (a : E) = 0) :
    TwoStep.measure a b = KernelMeasure.joint (probability mu)
      (fun z => Ζhm mu a b (gram z)) := by
  rw [PairDensity.density_eq _ _ (PairDensity.invariant_twoStep a b)
    (PairDensity.invariant_product mu) (TwoStepGram.absolutelyContinuous mu hd a b hba)]
  apply withDensity_congr_ae
  have hp : MeasurePreserving gram ((probability mu).prod (probability mu)) (law mu) :=
    ⟨Ζq.measurable, rfl⟩
  filter_upwards [hp.quasiMeasurePreserving.ae
    (Measure.rnDeriv_lt_top ((TwoStep.measure a b).map gram) (law mu))] with z hz
  exact (ENNReal.ofReal_toReal hz.ne).symm

theorem twoStep_compact (hd : 2 < Module.finrank ℝ E) (a b : Sphere E)
    (hba : inner ℝ (b : E) (a : E) = 0) : IsCompactOperator (Ζeb mu a b) := by
  apply ZonalCompactness.compact mu (Ζhm mu a b) (Ζit mu a b)
    (fun _ => ENNReal.toReal_nonneg) (scalarDensity_integrable mu a b)
  intro u v
  rw [Ζeb, CouplingOperator.pairing, joint_eq mu hd a b hba]
  exact KernelMeasure.pairing (probability mu) _
    ((Ζit mu a b).comp Ζq.measurable)
    (fun _ => ENNReal.toReal_nonneg) u v

theorem twoStep_continuous_pairing (a b : Sphere E) (u v : C(Sphere E, ℝ)) :
    inner ℝ (ContinuousMap.toLp 2 (probability mu) ℝ u)
      (Ζeb mu a b (ContinuousMap.toLp 2 (probability mu) ℝ v)) =
      ∫ z : Sphere E × Sphere E, u z.1 * v z.2 ∂TwoStep.measure a b := by
  rw [Ζeb, CouplingOperator.pairing]
  apply integral_congr_ae
  filter_upwards [(TwoStep.firstMarginal mu a b).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (probability mu) u),
    (TwoStep.secondMarginal mu a b).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (probability mu) v)] with z hz hw
  rw [hz, hw]

theorem square_eq (hd : 1 < Module.finrank ℝ E) (a b : Sphere E)
    (hab : inner ℝ (a : E) (b : E) = 0) :
    (SphericalIncidenceOperator.operator mu hd).comp (SphericalIncidenceOperator.operator mu hd) =
      Ζeb mu a b := by
  let F := SphericalIncidenceOperator.operator mu hd
  let T := Ζeb mu a b
  have hdense := ContinuousMap.toLp_denseRange ℝ (probability mu) ℝ
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have he (v : C(Sphere E, ℝ)) :
      F (F (ContinuousMap.toLp 2 (probability mu) ℝ v)) =
        T (ContinuousMap.toLp 2 (probability mu) ℝ v) := by
    apply ext_inner_left ℝ
    have h := hdense.equalizer
      (show Continuous (fun u : Lp ℝ 2 (probability mu) =>
        inner ℝ u (F (F (ContinuousMap.toLp 2 (probability mu) ℝ v)))) by fun_prop)
      (show Continuous (fun u : Lp ℝ 2 (probability mu) =>
        inner ℝ u (T (ContinuousMap.toLp 2 (probability mu) ℝ v))) by fun_prop)
      (show _ = _ from funext fun u => by
        change inner ℝ (ContinuousMap.toLp 2 (probability mu) ℝ u)
          (F (F (ContinuousMap.toLp 2 (probability mu) ℝ v))) =
          inner ℝ (ContinuousMap.toLp 2 (probability mu) ℝ u)
            (T (ContinuousMap.toLp 2 (probability mu) ℝ v))
        exact (TwoStep.Ζfv mu hd a b hab u v).trans
          (twoStep_continuous_pairing mu a b u v).symm)
    exact fun u => congrFun h u
  have heq := hdense.equalizer (F.continuous.comp F.continuous) T.continuous (funext he)
  exact ContinuousLinearMap.ext (fun v => congrFun heq v)

theorem compact (hd : 2 < Module.finrank ℝ E) :
    IsCompactOperator (SphericalIncidenceOperator.operator mu (by omega)) := by
  have hd' : 1 < Module.finrank ℝ E := by omega
  obtain ⟨a,b,hab⟩ := OrthogonalIncidence.Ζay hd'
  have hba : inner ℝ (b : E) (a : E) = 0 := by rw [real_inner_comm, hab]
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  apply CompactSquare.compact_of_comp_self (SphericalIncidenceOperator.operator mu hd')
    (SphericalIncidenceOperator.symmetric mu hd')
  change IsCompactOperator ((SphericalIncidenceOperator.operator mu hd').comp
    (SphericalIncidenceOperator.operator mu hd'))
  rw [square_eq mu hd' a b hab]
  exact twoStep_compact mu hd a b hba

theorem exists_optimizer (hd : 2 < Module.finrank ℝ E)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ A B : Set (Sphere E), Profile.Ζx mu p A B ∧ Profile.Ζac mu p A :=
  IncidenceRecovery.Ζdv mu (by omega) (compact mu hd) p hp0 hp1

end ShadowVerification.IncidenceAttainment

end

end

section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.ProfileClosedness
open Spherical Antipodal Profile WeakIndicators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

def region : Set (ℝ × ℝ) :=
  {z | ∃ A B : Set (Sphere E), MeasurableSet A ∧ MeasurableSet B ∧
    Ζg A ∧ Ζg B ∧ Avoids A B ∧
    area mu A = z.1 ∧ area mu B = z.2}

theorem region_bounds {z : ℝ × ℝ} (hz : z ∈ region mu) :
    z ∈ Icc (0, 0) (1, 1) := by
  obtain ⟨A,B,_,_,_,_,_,hA,hB⟩ := hz
  exact ⟨⟨hA ▸ Ζcq mu A, hB ▸ Ζcq mu B⟩,
    ⟨hA ▸ Ζcr mu A, hB ▸ Ζcr mu B⟩⟩

theorem Ζmg {z : ℝ × ℝ} (hz : z ∈ region mu) :
    z.2 + profile mu z.1 ≤ 1 := by
  obtain ⟨A,B,hA,hB,ha,_,hAB,hmA,hmB⟩ := hz
  simpa only [hmA, hmB] using Ζfy mu A B hA hB ha hAB

theorem optimal_mem_region (hd : 2 < Module.finrank ℝ E)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : (p, 1 - profile mu p) ∈ region mu := by
  obtain ⟨A,B,h,_⟩ := IncidenceAttainment.exists_optimizer mu hd p hp.1 hp.2
  exact ⟨A,B,h.measurable_left,h.measurable_right,h.antipodal_left,
    h.antipodal_right,h.avoids,h.mass_left,h.mass_right⟩

set_option maxHeartbeats 800000 in
theorem region_closed (hd : 2 < Module.finrank ℝ E) : IsClosed (region mu) := by
  apply isSeqClosed_iff_isClosed.mp
  intro z w hz hw
  choose A B hA hB ha hb hAB hmA hmB using hz
  have hd' : 1 < Module.finrank ℝ E := by omega
  let I := OrthogonalIncidence.realization mu hd'
  obtain ⟨u,v,s,hs,hu,hv⟩ := Ζjf (probability mu) A B hA hB
  have hu0 := nonneg_ae (probability mu) (A ∘ s) (fun j => hA (s j)) u hu
  have hu1 := le_one_ae (probability mu) (A ∘ s) (fun j => hA (s j)) u hu
  have hv0 := nonneg_ae (probability mu) (B ∘ s) (fun j => hB (s j)) v hv
  have hv1 := le_one_ae (probability mu) (B ∘ s) (fun j => hB (s j)) v hv
  have hmu : (∫ x, u x ∂probability mu) = w.1 := by
    apply Ζhb (probability mu) (A ∘ s) (fun j => hA (s j)) u hu
    change Tendsto (fun j => area mu (A (s j))) atTop (𝓝 w.1)
    simp only [hmA]
    exact hw.fst_nhds.comp hs.tendsto_atTop
  have hmv : (∫ x, v x ∂probability mu) = w.2 := by
    apply Ζhb (probability mu) (B ∘ s) (fun j => hB (s j)) v hv
    change Tendsto (fun j => area mu (B (s j))) atTop (𝓝 w.2)
    simp only [hmB]
    exact hw.snd_nhds.comp hs.tendsto_atTop
  have hzuv : (∫ z, u z.1 * v z.2 ∂I.measure) = 0 := by
    rw [← Attainment.pairing mu I]
    exact HilbertWeak.Ζmz (Attainment.operator mu I)
      (IncidenceAttainment.compact mu hd) _ _ u v hu hv 1 1
      (fun j => Ζbo (probability mu) (A (s j)) (hA (s j)))
      (fun j => Ζbo (probability mu) (B (s j)) (hB (s j)))
      (fun j => Attainment.Ζjx mu I _ _ (hA (s j)) (hB (s j)) (hAB (s j)))
  have hzero := IncidenceRounding.Ζff (probability mu)
    I.measure I.firstMarginal I.secondMarginal u v hu0 hv0 hzuv
  obtain ⟨D,C,hD,hC,hmD,hmC,hDC⟩ := IncidenceRecovery.pointwiseRecovery mu hd'
    _ _ (Ζbg (probability mu) u)
    (Ζbg (probability mu) v) hzero
  have hlargeD : w.1 ≤ area mu (symmetrize D) := by
    rw [← hmu]
    exact (Ζca (probability mu) u hu0 hu1).trans
      (by change area mu {x | 0 < u x} ≤ _; rw [← hmD]; exact measureReal_mono (subset_symmetrize D))
  have hlargeC : w.2 ≤ area mu (symmetrize C) := by
    rw [← hmv]
    exact (Ζca (probability mu) v hv0 hv1).trans
      (by change area mu {x | 0 < v x} ≤ _; rw [← hmC]; exact measureReal_mono (subset_symmetrize C))
  have hw0 : (0,0) ≤ w := ge_of_tendsto hw
    (Eventually.of_forall fun j => ⟨hmA j ▸ Ζcq mu (A j), hmB j ▸ Ζcq mu (B j)⟩)
  obtain ⟨D',hD'D,hD',haD',hmD'⟩ := AntipodalTrimming.Ζbs mu hd'
    (symmetrize D) (Ζbn D hD) (Ζax D) w.1 hw0.1 hlargeD
  obtain ⟨C',hC'C,hC',haC',hmC'⟩ := AntipodalTrimming.Ζbs mu hd'
    (symmetrize C) (Ζbn C hC) (Ζax C) w.2 hw0.2 hlargeC
  exact ⟨D',C',hD',hC',haD',haC',
    fun x hx y hy => Attainment.Ζou D C hDC x (hD'D hx) y (hC'C hy),hmD',hmC'⟩

theorem region_compact (hd : 2 < Module.finrank ℝ E) : IsCompact (region mu) :=
  isCompact_Icc.of_isClosed_subset (region_closed mu hd) (fun _ h => region_bounds mu h)

theorem profile_monotone (hd : 1 < Module.finrank ℝ E) :
    MonotoneOn (profile mu) (Icc 0 1) := by
  intro p hp q hq hpq
  apply le_csInf (ProfileSequence.Ζgp mu hd q hq.1 hq.2)
  rintro r ⟨A,hA,ha,hmA,hr⟩
  obtain ⟨D,hDA,hD,haD,hmD⟩ := AntipodalTrimming.Ζbs mu hd A hA ha p hp.1
    (by simpa only [hmA] using hpq)
  have hsub : shadow D ⊆ shadow A := by
    rintro y ⟨x,hx,hxy⟩
    exact ⟨x,hDA hx,hxy⟩
  calc
    profile mu p = profile mu (area mu D) := by rw [hmD]
    _ ≤ area mu (shadow D) := Ζbk mu D hD haD
    _ ≤ area mu (shadow A) := measureReal_mono hsub
    _ = r := hr

end ShadowVerification.ProfileClosedness

end

section

open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace ShadowVerification.SmallShadowCaps
open Spherical Antipodal Profile ProfileClosedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem open_area_pos (U : Set (Sphere E)) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < area mu U := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  change ((mu.toSphere univ)⁻¹ • mu.toSphere) U ≠ 0
  rw [Measure.smul_apply,smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (hU.measure_pos _ hne).ne'

theorem latitude_null (hd : 1 < Module.finrank ℝ E) (e : Sphere E) (t : ℝ) :
    probability mu {x : Sphere E | inner ℝ (e : E) (x : E) = t} = 0 := by
  have h := LatitudeClass.Ζfb mu hd e {t} (measurableSet_singleton t)
  apply h.mpr
  exact measure_mono_null inter_subset_left (measure_singleton t)

theorem Ζjq (hd : 1 < Module.finrank ℝ E) (e : Sphere E) (t : ℝ) :
    probability mu {x : Sphere E | |inner ℝ (e : E) (x : E)| = t} = 0 := by
  apply measure_mono_null (t := {x : Sphere E | inner ℝ (e : E) (x : E) = t} ∪
    {x : Sphere E | inner ℝ (e : E) (x : E) = -t})
  · intro x hx
    change |inner ℝ (e : E) (x : E)| = t at hx
    rcases le_total 0 (inner ℝ (e : E) (x : E)) with h | h
    · exact Or.inl (by rwa [abs_of_nonneg h] at hx)
    · apply Or.inr
      change inner ℝ (e : E) (x : E) = -t
      rw [abs_of_nonpos h] at hx
      linarith
  · exact measure_union_null (latitude_null mu hd e t) (latitude_null mu hd e (-t))

theorem thin_belt (hd : 1 < Module.finrank ℝ E) (e : Sphere E) (d : ℝ) (hdpos : 0 < d) :
    ∃ r > 0, area mu {x : Sphere E | |inner ℝ (e : E) (x : E)| ≤ r} < d := by
  let c : Sphere E → ℝ := fun x => |inner ℝ (e : E) (x : E)|
  have hc : Measurable c := by dsimp [c]; fun_prop
  have hcont := Trimming.Ζos (probability mu) c hc (Ζjq mu hd e)
  have hzero : Trimming.Ζfn (probability mu) c 0 = 0 := by
    unfold Trimming.Ζfn
    have he : {x | c x ≤ 0} = {x | c x = 0} := by
      ext x
      exact ⟨fun h => le_antisymm h (abs_nonneg _), fun h => h.le⟩
    rw [he]
    change ((probability mu) {x | |inner ℝ (e : E) (x : E)| = 0}).toReal = 0
    rw [Ζjq mu hd e,ENNReal.toReal_zero]
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), Trimming.Ζfn (probability mu) c r < d :=
    hcont.continuousAt.eventually (eventually_lt_nhds (show Trimming.Ζfn (probability mu) c 0 < d by rw [hzero]; exact hdpos))
  obtain ⟨R,hR,hRR⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨R/2,half_pos hR,?_⟩
  exact hRR (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hR)]; linarith)

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem shadow_ball_subset (e : Sphere E) (r : ℝ) :
    shadow (Metric.ball e r) ⊆ {y : Sphere E | |inner ℝ (e : E) (y : E)| ≤ r} := by
  rintro y ⟨x,hx,hxy⟩
  have hnorm : ‖(e : E) - x‖ < r := by
    simpa only [mem_ball,Subtype.dist_eq,dist_eq_norm,norm_sub_rev] using hx
  have h := abs_real_inner_le_norm ((e : E) - x) (y : E)
  rw [inner_sub_left,hxy,sub_zero,mem_sphere_zero_iff_norm.mp y.property,mul_one] at h
  exact (h.trans_lt hnorm).le

theorem Ζnb (hd : 1 < Module.finrank ℝ E) (d : ℝ) (hdpos : 0 < d) :
    ∃ C : Set (Sphere E), MeasurableSet C ∧ Ζg C ∧
      0 < area mu C ∧ area mu (shadow C) < d := by
  obtain ⟨e,_,_⟩ := OrthogonalIncidence.Ζay hd
  obtain ⟨r,hr,hsmall⟩ := thin_belt mu hd e d hdpos
  let C := symmetrize (Metric.ball e r)
  refine ⟨C,Ζbn _ isOpen_ball.measurableSet,Ζax _,?_,?_⟩
  · exact (open_area_pos mu _ isOpen_ball ⟨e,mem_ball_self hr⟩).trans_le
      (measureReal_mono (subset_symmetrize _))
  · rw [show shadow C = shadow (Metric.ball e r) from Ζjn _]
    exact (measureReal_mono (shadow_ball_subset e r)).trans_lt hsmall

theorem profile_lt_one (hd : 1 < Module.finrank ℝ E) (p : ℝ) (hp : 0 ≤ p) (hp1 : p < 1) :
    profile mu p < 1 := by
  obtain ⟨C,hC,haC,hpos,hsmall⟩ := Ζnb mu hd (1-p) (sub_pos.mpr hp1)
  let D := Ζao mu C
  have hmD : p ≤ area mu D := by
    rw [show area mu D = 1 - area mu (shadow C) from Ζcw mu C]
    linarith
  obtain ⟨A,hAD,hA,haA,hmA⟩ := AntipodalTrimming.Ζbs mu hd D
    (Ζav mu C) (Ζeh mu C) p hp hmD
  have hAC : Avoids A C := by
    intro x hx y hy hxy
    exact Ζcd mu C y hy x (hAD hx) (by rwa [real_inner_comm])
  have h := Ζfy mu A C hA hC haA hAC
  rw [hmA] at h
  linarith

theorem profile_small_near_zero (hd : 1 < Module.finrank ℝ E) (d : ℝ) (hdpos : 0 < d) :
    ∃ r > 0, ∀ p, 0 ≤ p → p ≤ r → profile mu p < d := by
  obtain ⟨C,hC,haC,hpos,hsmall⟩ := Ζnb mu hd d hdpos
  refine ⟨area mu C,hpos,fun p hp hpr => ?_⟩
  exact ((profile_monotone mu hd ⟨hp,hpr.trans (Ζcr mu C)⟩
    ⟨hpos.le,Ζcr mu C⟩ hpr).trans (Ζbk mu C hC haC)).trans_lt hsmall

end ShadowVerification.SmallShadowCaps

end

section

open MeasureTheory

namespace ShadowVerification

variable {X : Type*}

theorem threshold_indicator_le (A C : Set X) (w : X → ℝ) (τ : ℝ)
    (hinside : ∀ x ∈ C, τ ≤ w x) (houtside : ∀ x ∉ C, w x ≤ τ) :
    A.indicator (fun x => w x - τ) ≤ C.indicator (fun x => w x - τ) := by
  classical
  intro x
  by_cases ha : x ∈ A <;> by_cases hc : x ∈ C
  · simp [ha, hc]
  · simpa [ha, hc] using sub_nonpos.mpr (houtside x hc)
  · simpa [ha, hc] using sub_nonneg.mpr (hinside x hc)
  · simp [ha, hc]

variable [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem Ζox (A C : Set X) (w : X → ℝ) (τ : ℝ)
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hw : Integrable w μ)
    (hmass : μ A = μ C)
    (hinside : ∀ x ∈ C, τ ≤ w x) (houtside : ∀ x ∉ C, w x ≤ τ) :
    (∫ x in A, w x ∂μ) ≤ ∫ x in C, w x ∂μ := by
  have hf : Integrable (fun x => w x - τ) μ := hw.sub (integrable_const τ)
  have hi := integral_mono (hf.indicator hA) (hf.indicator hC)
    (threshold_indicator_le A C w τ hinside houtside)
  rw [integral_indicator hA, integral_indicator hC] at hi
  rw [integral_sub hw.integrableOn (integrable_const τ),
    integral_sub hw.integrableOn (integrable_const τ)] at hi
  simpa only [setIntegral_const, measureReal_def, hmass, sub_le_sub_iff_right] using hi



end ShadowVerification

end

section

noncomputable section
open Set MeasureTheory Real
open scoped Topology ENNReal
namespace ShadowVerification.SphericalMomentBound
open Spherical SphericalCaps CapFunctions
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem cap_threshold (a : Sphere E) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (Real.pi/2))
    (x : Sphere E) : x ∈ cap a r ↔ Real.cos r ^ 2 < (inner ℝ (a : E) (x : E)) ^ 2 := by
  have hc : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr.1,Real.pi_pos],hr.2⟩
  change Real.cos r < |inner ℝ (a : E) (x : E)| ↔ _
  rw [← sq_abs (inner ℝ (a : E) (x : E))]
  exact (sq_lt_sq₀ hc (abs_nonneg _)).symm

theorem equal_cap_measure (hd : 1 < Module.finrank ℝ E) (a : Sphere E) (r : ℝ)
    (hr : r ∈ Icc (0 : ℝ) (Real.pi/2)) (A : Set (Sphere E))
    (hmass : area mu A = Ζar (Module.finrank ℝ E - 2) r) :
    probability mu A = probability mu (cap a r) := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact hmass.trans (cap_area mu hd a r hr).symm

theorem moment_maximal (hd : 1 < Module.finrank ℝ E) (a : Sphere E) (r : ℝ)
    (hr : r ∈ Icc (0 : ℝ) (Real.pi/2)) (A : Set (Sphere E)) (hA : MeasurableSet A)
    (hmass : area mu A = Ζar (Module.finrank ℝ E - 2) r) :
    (∫ x in A, (inner ℝ (a : E) (x : E)) ^ 2 ∂probability mu) ≤
      Ζof (Module.finrank ℝ E - 2) r := by
  rw [← cap_axial_moment mu hd a r hr]
  apply Ζox (probability mu) A (cap a r)
    (fun x => (inner ℝ (a : E) (x : E)) ^ 2) (Real.cos r ^ 2) hA (Ζnq a r)
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
    (equal_cap_measure mu hd a r hr A hmass)
  · intro x hx
    exact ((cap_threshold a r hr x).mp hx).le
  · intro x hx
    exact le_of_not_gt (fun h => hx ((cap_threshold a r hr x).mpr h))


end ShadowVerification.SphericalMomentBound

end

end

section

noncomputable section
open Set MeasureTheory Matrix
open scoped Topology BigOperators Matrix.Norms.Elementwise
namespace ShadowVerification.CapRayleigh
open Spherical Integrated Paired SphericalCaps SphericalMomentBound CapFunctions
variable {n : Type*} [Fintype n] [DecidableEq n]

def rayleighLinear (z : n → ℝ) : Matrix n n ℝ →ₗ[ℝ] ℝ where
  toFun M := z ⬝ᵥ (M *ᵥ z)
  map_add' M N := by simp only [Matrix.add_mulVec,dotProduct_add]
  map_smul' c M := by simp only [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,RingHom.id_apply]

omit [DecidableEq n] in
theorem unit_rep (z : n → ℝ) (hz : z ⬝ᵥ z = 1) :
    ∃ a : Ζa n, ⇑(a : EuclideanSpace ℝ n) = z := by
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 z
  have hv : ‖v‖ = 1 := by
    have h : inner ℝ v v = 1 := by simpa only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] using hz
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg v]
  exact ⟨⟨v,mem_sphere_zero_iff_norm.mpr hv⟩,rfl⟩

variable [Nonempty n] [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

theorem rayleigh_identity (A : Set (Ζa n)) (a : Ζa n) :
    ⇑(a : EuclideanSpace ℝ n) ⬝ᵥ (Ζf mu A *ᵥ ⇑(a : EuclideanSpace ℝ n)) =
      area mu A - (Fintype.card n : ℝ) *
        ∫ x in A, (inner ℝ (a : EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n)) ^ 2 ∂probability mu := by
  let L := (rayleighLinear ⇑(a : EuclideanSpace ℝ n)).toContinuousLinearMap
  have hi := L.integral_comp_comm (Ζp
    ((probability mu).restrict A) _ Ζes)
  change L (∫ x in A, Ζbt ⇑(x : EuclideanSpace ℝ n) ∂probability mu) = _
  erw [← hi]
  have he : (fun x : Ζa n => L (Ζbt ⇑(x : EuclideanSpace ℝ n))) =
      fun x : Ζa n => 1 - (Fintype.card n : ℝ) * (inner ℝ (a : EuclideanSpace ℝ n) (x : EuclideanSpace ℝ n)) ^ 2 := by
    funext x
    change ⇑(a : EuclideanSpace ℝ n) ⬝ᵥ
      ((1 - (Fintype.card n : ℝ) • vecMulVec ⇑(x : EuclideanSpace ℝ n) ⇑(x : EuclideanSpace ℝ n)) *ᵥ
        ⇑(a : EuclideanSpace ℝ n)) = _
    simp only [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,Coordinates.Ζib,
      Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,dotProduct_smul,smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct,star_trivial,op_smul_eq_mul]
    rw [dotProduct_comm ⇑(a : EuclideanSpace ℝ n) ⇑(x : EuclideanSpace ℝ n)]
    ring
  erw [he]
  rw [integral_sub (integrable_const _) ((Ζp
    ((probability mu).restrict A) _ (by fun_prop)).const_mul _),integral_const_mul]
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ,area]

theorem sharp_rayleigh (hd : 1 < Module.finrank ℝ (EuclideanSpace ℝ n))
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (Real.pi/2)) (A : Set (Ζa n)) (hA : MeasurableSet A)
    (hmass : area mu A = Ζar (Fintype.card n - 2) r)
    (z : n → ℝ) (hz : z ⬝ᵥ z = 1) :
    -Ζfw (Fintype.card n - 2) r ≤ z ⬝ᵥ (Ζf mu A *ᵥ z) := by
  obtain ⟨a,rfl⟩ := unit_rep z hz
  rw [rayleigh_identity,hmass]
  have h := moment_maximal mu hd a r hr A hA (by simpa using hmass)
  have he := moment_identity (Fintype.card n - 2) r
  have hn : Fintype.card n - 2 + 2 = Fintype.card n := by
    have hh : 1 < Fintype.card n := by simpa using hd
    omega
  rw [hn] at he
  simp only [finrank_euclideanSpace] at h
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]


end ShadowVerification.CapRayleigh

end

end

section

noncomputable section
open Set Filter Real
open scoped Topology
namespace ShadowVerification.CapRadius
open CapFunctions

theorem capMass_mem (m : ℕ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (Real.pi/2)) :
    Ζar m r ∈ Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (Real.pi/2) := ⟨le_rfl, by positivity⟩
  have h1 : Real.pi/2 ∈ Icc (0 : ℝ) (Real.pi/2) := ⟨by positivity,le_rfl⟩
  constructor
  · simpa only [Ζgi] using (Ζcn m).monotoneOn h0 hr hr.1
  · simpa only [Ζdx] using (Ζcn m).monotoneOn hr h1 hr.2

theorem capMass_surj (m : ℕ) : SurjOn (Ζar m) (Icc (0 : ℝ) (Real.pi/2)) (Icc (0 : ℝ) 1) := by
  have h := intermediate_value_Icc (show (0 : ℝ) ≤ Real.pi/2 by positivity) (Ζog m).continuousOn
  intro p hp
  exact h (by simpa only [Ζgi,Ζdx] using hp)

def massMap (m : ℕ) (r : Icc (0 : ℝ) (Real.pi/2)) : Icc (0 : ℝ) 1 :=
  ⟨Ζar m r,capMass_mem m r r.property⟩

theorem massMap_strictMono (m : ℕ) : StrictMono (massMap m) :=
  fun a b hab => Ζcn m a.property b.property hab

theorem Ζoy (m : ℕ) : Function.Surjective (massMap m) := by
  intro p
  obtain ⟨r,hr,he⟩ := capMass_surj m p.property
  exact ⟨⟨r,hr⟩,Subtype.ext he⟩

def massIso (m : ℕ) : Icc (0 : ℝ) (Real.pi/2) ≃o Icc (0 : ℝ) 1 :=
  StrictMono.orderIsoOfRightInverse (massMap m) (massMap_strictMono m)
    (Function.surjInv (Ζoy m)) (Function.rightInverse_surjInv (Ζoy m))

def radius (m : ℕ) (p : ℝ) : ℝ :=
  (massIso m).symm (projIcc (0 : ℝ) 1 (by norm_num) p)

theorem radius_mem (m : ℕ) (p : ℝ) : radius m p ∈ Icc (0 : ℝ) (Real.pi/2) :=
  ((massIso m).symm (projIcc (0 : ℝ) 1 (by norm_num) p)).property

theorem Ζjy (m : ℕ) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : Ζar m (radius m p) = p := by
  have h := congrArg Subtype.val ((massIso m).apply_symm_apply (projIcc (0 : ℝ) 1 (by norm_num) p))
  change Ζar m (radius m p) = (projIcc (0 : ℝ) 1 (by norm_num) p : ℝ) at h
  simpa only [projIcc_of_mem _ hp] using h

theorem radius_mass (m : ℕ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (Real.pi/2)) : radius m (Ζar m r) = r := by
  exact (Ζcn m).injOn (radius_mem m _) hr (Ζjy m _ (capMass_mem m r hr))

theorem Ζge (m : ℕ) : Continuous (radius m) :=
  continuous_subtype_val.comp ((massIso m).symm.continuous.comp continuous_projIcc)

theorem radius_zero (m : ℕ) : radius m 0 = 0 := by
  have h := radius_mass m 0 ⟨le_rfl,by positivity⟩
  simpa only [Ζgi] using h

theorem radius_one (m : ℕ) : radius m 1 = Real.pi/2 := by
  have h := radius_mass m (Real.pi/2) ⟨by positivity,le_rfl⟩
  simpa only [Ζdx] using h

theorem Ζec (m : ℕ) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    radius m p ∈ Ioo (0 : ℝ) (Real.pi/2) := by
  have hr := radius_mem m p
  have he := Ζjy m p ⟨hp.1.le,hp.2.le⟩
  constructor
  · apply lt_of_le_of_ne hr.1
    intro h
    rw [← h,Ζgi] at he
    linarith [hp.1]
  · apply lt_of_le_of_ne hr.2
    intro h
    rw [h,Ζdx] at he
    linarith [hp.2]

theorem Ζix (m : ℕ) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin (radius m p) :=
  Real.sin_pos_of_pos_of_lt_pi (Ζec m p hp).1 (by linarith [(Ζec m p hp).2,Real.pi_pos])

theorem radius_cos_pos (m : ℕ) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < Real.cos (radius m p) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(Ζec m p hp).1,Real.pi_pos],(Ζec m p hp).2⟩

theorem radius_hasDeriv (m : ℕ) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (radius m) (normalizer m * Real.sin (radius m p) ^ m)⁻¹ p := by
  apply HasDerivAt.of_local_left_inverse (Ζge m).continuousAt (Ζkq m _)
    (mul_pos (Ζcm m) (pow_pos (Ζix m p hp) m)).ne'
  filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
  exact Ζjy m q ⟨hq.1.le,hq.2.le⟩

end ShadowVerification.CapRadius

end

end

section

noncomputable section
open Set Filter Real
open scoped Topology ContDiff
namespace ShadowVerification.CapModel
open CapFunctions CapRadius

def model (m : ℕ) (p : ℝ) : ℝ := Ζeu m (radius m p)
def Ζgq (m : ℕ) (r : ℝ) : ℝ := (Real.cos r / Real.sin r) ^ m
def slope (m : ℕ) (p : ℝ) : ℝ := Ζgq m (radius m p)
def bound (m : ℕ) (p : ℝ) : ℝ := Ζfw m (radius m p)

theorem model_continuous (m : ℕ) : Continuous (model m) :=
  (beltMass_continuous m).comp (Ζge m)

theorem model_zero (m : ℕ) : model m 0 = 0 := by simp only [model,radius_zero,beltMass_zero]
theorem model_one (m : ℕ) : model m 1 = 1 := by simp only [model,radius_one,beltMass_half_pi]

theorem model_mass (m : ℕ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (Real.pi/2)) :
    model m (Ζar m r) = Ζeu m r := by rw [model,radius_mass m r hr]


theorem slope_pos (m : ℕ) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < slope m p :=
  pow_pos (div_pos (radius_cos_pos m p hp) (Ζix m p hp)) m

theorem bound_pos (m : ℕ) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < bound m p :=
  momentBound_pos m (radius m p) (Ζec m p hp)

theorem bound_continuous (m : ℕ) : Continuous (bound m) := by
  unfold bound Ζfw
  exact ((continuous_const.mul (Real.continuous_cos.comp (Ζge m))).mul
    ((Real.continuous_sin.comp (Ζge m)).pow (m+1)))

theorem model_hasDeriv (m : ℕ) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (model m) (slope m p) p := by
  have h := (beltMass_hasDeriv m (radius m p)).comp p (radius_hasDeriv m p hp)
  apply h.congr_deriv
  dsimp only [slope,Ζgq]
  rw [div_pow]
  field_simp [(Ζcm m).ne', (Ζix m p hp).ne']

theorem angularSlope_hasDeriv (m : ℕ) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (Real.pi/2)) :
    HasDerivAt (Ζgq m) (-(m : ℝ) * Ζgq m r / (Real.sin r * Real.cos r)) r := by
  have hs : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2,Real.pi_pos])
  have hc : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1,Real.pi_pos],hr.2⟩
  have hcot : HasDerivAt (fun t => Real.cos t / Real.sin t) (-1 / Real.sin r ^ 2) r := by
    apply ((Real.hasDerivAt_cos r).div (Real.hasDerivAt_sin r) hs.ne').congr_deriv
    congr 1
    nlinarith [Real.sin_sq_add_cos_sq r]
  have h := hcot.pow m
  apply h.congr_deriv
  cases m with
  | zero => simp [Ζgq]
  | succ k =>
    simp only [Ζgq,Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    field_simp [hs.ne',hc.ne']

theorem Ζnt (m : ℕ) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (slope m) (-(m : ℝ) * slope m p / bound m p) p := by
  have h := (angularSlope_hasDeriv m (radius m p) (Ζec m p hp)).comp p
    (radius_hasDeriv m p hp)
  apply h.congr_deriv
  dsimp only [slope,bound,Ζfw]
  rw [pow_succ]
  field_simp [(Ζcm m).ne', (Ζix m p hp).ne', (radius_cos_pos m p hp).ne']

theorem Ζoa (m : ℕ) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : deriv (model m) p = slope m p :=
  (model_hasDeriv m p hp).deriv


theorem slope_continuousOn (m : ℕ) : ContinuousOn (slope m) (Ioo (0 : ℝ) 1) :=
  fun p hp => (Ζnt m p hp).continuousAt.continuousWithinAt

theorem second_hasDeriv (m : ℕ) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (model m)) (-(m : ℝ) * slope m p / bound m p) p := by
  apply (Ζnt m p hp).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
  exact Ζoa m q hq

theorem model_ode (m : ℕ) (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (model m)) p / deriv (model m) p = -(m : ℝ) / bound m p := by
  rw [(second_hasDeriv m p hp).deriv,Ζoa m p hp]
  field_simp [(slope_pos m p hp).ne']



end ShadowVerification.CapModel

end

end

section

noncomputable section
open Set MeasureTheory Real
open scoped Topology ENNReal
namespace ShadowVerification.CapShadow
open Spherical SphericalCaps CapFunctions
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem shadow_cap (a : Sphere E) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (Real.pi/2)) :
    shadow (cap a r) = {y : Sphere E | |inner ℝ (a : E) (y : E)| < Real.sin r} := by
  ext y
  have ha : ‖(a : E)‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
  have hy : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hyy : inner ℝ (y : E) (y : E) = 1 := by rw [real_inner_self_eq_norm_sq,hy]; norm_num
  have haa : inner ℝ (a : E) (a : E) = 1 := by rw [real_inner_self_eq_norm_sq,ha]; norm_num
  have hc : 0 ≤ Real.cos r := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hr.1,Real.pi_pos],hr.2⟩
  have hs : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr.1 (by linarith [hr.2,Real.pi_pos])
  let v : E := (a : E) - inner ℝ (a : E) (y : E) • (y : E)
  have hvy : inner ℝ v (y : E) = 0 := by simp [v,inner_sub_left,real_inner_smul_left]
  have hav : inner ℝ (a : E) v = ‖v‖ ^ 2 := by
    have he : inner ℝ v v = inner ℝ (a : E) v := by
      rw [show inner ℝ v v = inner ℝ ((a : E) - inner ℝ (a : E) (y : E) • (y : E)) v from rfl,
        inner_sub_left,real_inner_smul_left,real_inner_comm v (y : E),hvy]
      ring
    exact (real_inner_self_eq_norm_sq v).symm.trans he |>.symm
  have hv : ‖v‖ ^ 2 = 1 - (inner ℝ (a : E) (y : E)) ^ 2 := by
    rw [← hav]
    simp only [v,inner_sub_right,real_inner_smul_right,haa]
    ring
  constructor
  · rintro ⟨x,hx,hxy⟩
    have hxx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    have hax : inner ℝ v (x : E) = inner ℝ (a : E) (x : E) := by
      simp [v,inner_sub_left,real_inner_smul_left,real_inner_comm (x : E) (y : E),hxy]
    have hb := abs_real_inner_le_norm v (x : E)
    rw [hax,hxx,mul_one] at hb
    change Real.cos r < |inner ℝ (a : E) (x : E)| at hx
    have hcv : Real.cos r < ‖v‖ := hx.trans_le hb
    have hsq := (sq_lt_sq₀ hc (norm_nonneg v)).mpr hcv
    change |inner ℝ (a : E) (y : E)| < Real.sin r
    nlinarith [Real.sin_sq_add_cos_sq r,sq_abs (inner ℝ (a : E) (y : E)),abs_nonneg (inner ℝ (a : E) (y : E))]
  · intro h
    change |inner ℝ (a : E) (y : E)| < Real.sin r at h
    have ht := (sq_lt_sq₀ (abs_nonneg (inner ℝ (a : E) (y : E))) hs).mpr h
    rw [sq_abs] at ht
    have hcv : Real.cos r < ‖v‖ := by nlinarith [Real.sin_sq_add_cos_sq r,norm_nonneg v]
    have hvpos : 0 < ‖v‖ := hc.trans_lt hcv
    let x : Sphere E := ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvpos),inv_mul_cancel₀ hvpos.ne']⟩
    refine ⟨x,?_,?_⟩
    · change Real.cos r < |inner ℝ (a : E) (‖v‖⁻¹ • v)|
      rw [real_inner_smul_right,hav]
      have he : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by field_simp
      rw [he,abs_of_nonneg (norm_nonneg v)]
      exact hcv
    · change inner ℝ (‖v‖⁻¹ • v) (y : E) = 0
      simp only [real_inner_smul_left,hvy,mul_zero]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]


theorem shadow_cap_area (hd : 1 < Module.finrank ℝ E) (a : Sphere E) (r : ℝ)
    (hr : r ∈ Icc (0 : ℝ) (Real.pi/2)) :
    area mu (shadow (cap a r)) = Ζeu (Module.finrank ℝ E - 2) r := by
  have hn : ∀ᵐ x : Sphere E ∂probability mu, |inner ℝ (a : E) (x : E)| ≠ Real.sin r := by
    simpa only [ae_iff, not_not] using (SmallShadowCaps.Ζjq mu hd a (Real.sin r))
  have he : shadow (cap a r) =ᵐ[probability mu] (cap a (Real.pi/2-r))ᶜ := by
    rw [shadow_cap a r hr]
    filter_upwards [hn] with x hx
    apply propext
    change (|inner ℝ (a : E) (x : E)| < Real.sin r) ↔ ¬ Real.cos (Real.pi/2-r) < |inner ℝ (a : E) (x : E)|
    rw [Real.cos_pi_div_two_sub,not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left hx)
  unfold area
  rw [measureReal_congr he]
  erw [measureReal_compl (Ζnq a _)]
  rw [show (probability mu).real (cap a (Real.pi/2-r)) = Ζar (Module.finrank ℝ E - 2) (Real.pi/2-r)
    from cap_area mu hd a _ ⟨by linarith [hr.2],by linarith [hr.1]⟩]
  simpa using (Ζhr (Module.finrank ℝ E - 2) r).symm

theorem profile_le_cap (hd : 1 < Module.finrank ℝ E) (a : Sphere E) (r : ℝ)
    (hr : r ∈ Icc (0 : ℝ) (Real.pi/2)) :
    Profile.profile mu (Ζar (Module.finrank ℝ E - 2) r) ≤ Ζeu (Module.finrank ℝ E - 2) r := by
  rw [← cap_area mu hd a r hr,← shadow_cap_area mu hd a r hr]
  exact Profile.Ζbk mu (cap a r) (Ζnq a r) (cap_antipodal a r)

end ShadowVerification.CapShadow

end

end

section

open Matrix Set Filter
open scoped Topology BigOperators
namespace ShadowVerification.FlowMaximum
open WeightedFlow Curves

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem flow_first_zero (u : E → ℝ) (H : E →L[ℝ] E) (x : E)
    (hu : DifferentiableAt ℝ u x) (hm : IsLocalMax u x) :
    deriv (fun t => u (Projective.flow H x t)) 0 = 0 := by
  rw [Ζev u H x hu, Elliptic.Ζgl hm]

theorem flowHessian_neg_posSemidef (u : E → ℝ) (H : ι → E →L[ℝ] E) (x : E)
    (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMax u x) :
    (-Ζbi u H x).PosSemidef := by
  have hc (i j : ι) : Ζbi u H x i j =
      ((fderiv ℝ (fderiv ℝ u) x (H i x)) (H j x) +
        (fderiv ℝ (fderiv ℝ u) x (H j x)) (H i x)) / 2 := by
    rw [Ζfk u H x hu, hm.fderiv_eq_zero]
    simp
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext i j
    change -(Ζbi u H x j i) = -(Ζbi u H x i j)
    rw [hc, hc]
    ring
  · intro v
    have h := Elliptic.Ζio hu.continuousAt hm (∑ i, v i • H i x)
    rw [Ζcx u x _ hu] at h
    have heq : v ⬝ᵥ (Ζbi u H x *ᵥ v) =
        (fderiv ℝ (fderiv ℝ u) x (∑ i, v i • H i x)) (∑ i, v i • H i x) := by
      simp only [dotProduct, mulVec, hc, Finset.mul_sum]
      have hcontract := Ζom (rankOne v)
        (fun i j => (fderiv ℝ (fderiv ℝ u) x (H i x)) (H j x)) (rankOne_isSymm v)
      simp only [rankOne] at hcontract
      simp only [map_sum, map_smul, _root_.sum_apply,
        _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
      convert hcontract using 1
      all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
      · apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    simpa only [star_trivial, neg_mulVec, dotProduct_neg, heq, neg_nonneg] using h

theorem isClosed_posSemidef : IsClosed {M : Matrix ι ι ℝ | M.PosSemidef} := by
  simp only [posSemidef_iff_dotProduct_mulVec, IsHermitian, ofPred_and, ofPred_forall]
  exact (isClosed_eq (by fun_prop) continuous_id).inter
    (isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))

theorem Ζmh (M R : Matrix ι ι ℝ)
    (h : ∀ eps : ℝ, 0 < eps → (M + eps • R).PosSemidef) : M.PosSemidef := by
  have hc : Continuous (fun eps : ℝ => M + eps • R) := by fun_prop
  have hlim : Tendsto (fun eps : ℝ => M + eps • R) (𝓝[>] 0) (𝓝 M) := by
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply isClosed_posSemidef.mem_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact h eps heps

end ShadowVerification.FlowMaximum

end

section

open Matrix Set MeasureTheory
open scoped Topology BigOperators Matrix.Norms.Frobenius
namespace ShadowVerification.OptimizerVariation
open Spherical Profile ProfileSupport ProfileContact ActualContact ActualLocal
open AmbientArea FullFrame Paired Integrated FlowMaximum
open _root_.ShadowVerification.Frame

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

theorem stationarity_at_maximum (p : ℝ) (A B : Set (Ζa n))
    (h : Ζx mu p A B) (k rho : ℝ)
    (hm : IsLocalMax (contact mu A B (profile mu p) p k rho) (base (n := n))) :
    ∀ i, Ζad mu B i = k * Ζad mu A i := by
  intro i
  let T := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n)
  have hc := Ζbr mu A B (profile mu p) p k rho T
  have hd := contact_first mu A B h.measurable_left h.measurable_right
    (profile mu p) p k rho T (frame (Ζe (n := n)) i)
    (Ζe i).property.1 (Ζe i).property.2
  have he : action T = id := funext Ζfs
  have hm' : IsLocalMax (contact mu A B (profile mu p) p k rho) (point T) := by
    simpa only [T, Ζam] using hm
  rw [flow_first_zero _ _ _ (hc.differentiableAt (by norm_num)) hm'] at hd
  simp only [T, Ζam, Ζdm mu A h.measurable_left, h.mass_left,
    Ζlr, dual_identity] at hd
  change 0 = k * AreaContraction.Ζaw mu (action T '' A) (frame Ζe i) -
    AreaContraction.Ζaw mu (action T '' B) (frame Ζe i) at hd
  rw [he, image_id, image_id] at hd
  exact (sub_eq_zero.mp hd.symm).symm

theorem variation_at_maximum (p : ℝ) (A B : Set (Ζa n))
    (h : Ζx mu p A B) (k rho : ℝ)
    (hm : IsLocalMax (contact mu A B (profile mu p) p k rho) (base (n := n))) :
    (rho • rankOne (Ζad mu A) - Ζdu mu A B k).PosSemidef := by
  let T := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n)
  have hc := Ζbr mu A B (profile mu p) p k rho T
  have hm' : IsLocalMax (contact mu A B (profile mu p) p k rho) (point T) := by
    simpa only [T, Ζam] using hm
  have hv := flowHessian_neg_posSemidef _ Ζap _ hc hm'
  rw [contact_hessian mu A B h.measurable_left h.measurable_right] at hv
  have he : action T = id := funext Ζfs
  simp only [T, Ζam, Ζdm mu A h.measurable_left, h.mass_left,
    Ζlr, dual_identity] at hv
  change (-WeightedSource.Ζci mu (action T '' A) (action T '' B) k rho).PosSemidef at hv
  simpa only [he, image_id, WeightedSource.Ζci, neg_sub] using hv

theorem pair_stationarity (p : ℝ) (A B : Set (Ζa n))
    (h : Ζx mu p A B) (k rho : ℝ)
    (hexp : Ζi (profile mu) p k rho) :
    ∀ i, Ζad mu B i = k * Ζad mu A i :=
  stationarity_at_maximum mu p A B h k (rho + 1)
    (Ζgo mu p A B h k rho 1 hexp zero_lt_one)

theorem pair_second_variation (p : ℝ) (A B : Set (Ζa n))
    (h : Ζx mu p A B) (k rho : ℝ)
    (hexp : Ζi (profile mu) p k rho) :
    (rho • rankOne (Ζad mu A) - Ζdu mu A B k).PosSemidef := by
  apply Ζmh _ (rankOne (Ζad mu A))
  intro eps heps
  have hv := variation_at_maximum mu p A B h k (rho + eps)
    (Ζgo mu p A B h k rho eps hexp heps)
  convert hv using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  module


theorem pair_matrix_bound (p : ℝ) (A B : Set (Ζa n))
    (h : Ζx mu p A B) (k rho : ℝ)
    (hexp : Ζi (profile mu) p k rho) :
    (rho • (Ζf mu A * Ζf mu A) +
      (((Fintype.card n : ℝ) - 2) * k) • Ζf mu A).PosSemidef :=
  actual_variation_bound mu A B h.measurable_left h.measurable_right k rho
    (pair_stationarity mu p A B h k rho hexp)
    (pair_second_variation mu p A B h k rho hexp)

theorem optimizer_matrix_bound (p : ℝ) (A : Set (Ζa n))
    (hA : Ζac mu p A) (k rho : ℝ)
    (hexp : Ζi (profile mu) p k rho) :
    (rho • (Ζf mu A * Ζf mu A) +
      (((Fintype.card n : ℝ) - 2) * k) • Ζf mu A).PosSemidef :=
  pair_matrix_bound mu p A (Ζao mu A) (Ζin mu p A hA)
    k rho hexp

end ShadowVerification.OptimizerVariation

end

section

open Set MeasureTheory Filter
open scoped Topology
namespace ShadowVerification.CompressionJacobian
open Compression Spherical Projective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem axisProjection_symmetric (e : Sphere E) :
    (Ζc e : E →ₗ[ℝ] E).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, Ζcz,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (e : E) x]
  ring

theorem Ζmi (e : Sphere E) :
    ((1 - Ζc e : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
  LinearMap.IsSymmetric.one.sub (axisProjection_symmetric e)

variable [FiniteDimensional ℝ E]

theorem axisProjection_trace (e : Sphere E) :
    LinearMap.trace ℝ E (Ζc e : E →ₗ[ℝ] E) = 1 := by
  change LinearMap.trace ℝ E ((innerSL ℝ (e : E)).toLinearMap.smulRight (e : E)) = 1
  rw [LinearMap.trace_smulRight]
  exact Ζma e

theorem complementProjection_trace (e : Sphere E) :
    LinearMap.trace ℝ E ((1 - Ζc e : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (Module.finrank ℝ E : ℝ) - 1 := by
  change LinearMap.trace ℝ E (1 - (Ζc e : E →ₗ[ℝ] E)) = _
  rw [map_sub, axisProjection_trace, LinearMap.trace_one]

theorem flow_complementProjection (e : Sphere E) (u : ℝ) :
    (Ζj (1 - Ζc e) u : E →L[ℝ] E) = dilation e (Real.exp u) := by
  ext x
  have hax : (1 - Ζc e) (Ζc e x) = (0 : ℝ) • Ζc e x := by
    simp [Ζej]
  have hperp : (1 - Ζc e) (x - Ζc e x) =
      (1 : ℝ) • (x - Ζc e x) := by
    simp [map_sub, Ζej]
  have hx : x = Ζc e x + (x - Ζc e x) := by module
  calc
    Ζj (1 - Ζc e) u x =
        Ζj (1 - Ζc e) u (Ζc e x) +
          Ζj (1 - Ζc e) u (x - Ζc e x) := by rw [← map_add, ← hx]
    _ = dilation e (Real.exp u) x := by
      rw [Ζbx, Ζbx, Ζdj _ _ _ _ hax,
        Ζdj _ _ _ _ hperp]
      simp [Ζbv]

theorem dilation_determinant (e : Sphere E) (s : ℝ) (hs : 0 < s) :
    LinearMap.det (Ζdd e s hs.ne' : E →ₗ[ℝ] E) =
      Real.exp (Real.log s * ((Module.finrank ℝ E : ℝ) - 1)) := by
  have heq : (Ζdd e s hs.ne' : E →ₗ[ℝ] E) =
      (Ζj (1 - Ζc e) (Real.log s) : E →ₗ[ℝ] E) := by
    have h := flow_complementProjection e (Real.log s)
    rw [Real.exp_log hs] at h
    exact congrArg ContinuousLinearMap.toLinearMap h.symm
  rw [heq, flow_determinant _ (Ζmi e), complementProjection_trace]

variable [Nontrivial E]

theorem dilation_determinant_pow (e : Sphere E) (s : ℝ) (hs : 0 < s) :
    LinearMap.det (Ζdd e s hs.ne' : E →ₗ[ℝ] E) = s ^ (Module.finrank ℝ E - 1) := by
  rw [dilation_determinant e s hs]
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hcast : (Module.finrank ℝ E : ℝ) - 1 = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast, ← Real.rpow_def_of_pos hs, Real.rpow_natCast]

variable [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]

noncomputable def kernel (e : Sphere E) (s : ℝ) (x : Sphere E) : ℝ :=
  s ^ (Module.finrank ℝ E - 1) * ‖dilation e s (x : E)‖⁻¹ ^ Module.finrank ℝ E

theorem Ζjz (A : Set (Sphere E)) (hA : MeasurableSet A)
    (e : Sphere E) (s : ℝ) (hs : 0 < s) :
    Ζd mu A (Ζdd e s hs.ne') = ∫ x in A, kernel e s x ∂probability mu := by
  rw [Radial.Ζct mu _ A hA, dilation_determinant_pow e s hs,
    abs_of_pos (pow_pos hs _)]
  exact (integral_const_mul _ _).symm

theorem kernel_integral_one (e : Sphere E) (s : ℝ) (hs : 0 < s) :
    ∫ x, kernel e s x ∂probability mu = 1 := by
  have h := Ζjz mu univ MeasurableSet.univ e s hs
  simpa only [Ζcu, setIntegral_univ] using h.symm

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem kernel_nonneg (e : Sphere E) (s : ℝ) (hs : 0 ≤ s) (x : Sphere E) :
    0 ≤ kernel e s x := by unfold kernel; positivity

end ShadowVerification.CompressionJacobian

end

section

open Set MeasureTheory Filter
open scoped Topology
namespace ShadowVerification.CompressionTail
open Spherical Compression CompressionJacobian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dilation_norm_sq (e : Sphere E) (x : E) (s : ℝ) :
    ‖dilation e s x‖ ^ 2 = ‖Ζc e x‖ ^ 2 + s ^ 2 * ‖x - Ζc e x‖ ^ 2 := by
  rw [Ζbv, norm_add_sq_real, real_inner_smul_right, Ζic,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem dilation_norm_lower (e : Sphere E) (x : E) (s : ℝ) :
    s * ‖x - Ζc e x‖ ≤ ‖dilation e s x‖ := by
  have h := dilation_norm_sq e x s
  nlinarith [sq_nonneg ‖Ζc e x‖, norm_nonneg (dilation e s x)]

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem kernel_le_away_axis (e x : Sphere E) (s r : ℝ) (hs : 0 < s) (hr : 0 < r)
    (hx : r ≤ ‖(x : E) - Ζc e (x : E)‖) :
    kernel e s x ≤ s⁻¹ * r⁻¹ ^ Module.finrank ℝ E := by
  have hl : s * r ≤ ‖dilation e s (x : E)‖ :=
    (mul_le_mul_of_nonneg_left hx hs.le).trans (dilation_norm_lower e (x : E) s)
  have hi : ‖dilation e s (x : E)‖⁻¹ ≤ (s * r)⁻¹ := inv_anti₀ (mul_pos hs hr) hl
  have hp := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hi (Module.finrank ℝ E)
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  calc
    kernel e s x ≤ s ^ (Module.finrank ℝ E - 1) * ((s * r)⁻¹ ^ Module.finrank ℝ E) :=
      mul_le_mul_of_nonneg_left hp (pow_nonneg hs.le _)
    _ = s⁻¹ * r⁻¹ ^ Module.finrank ℝ E := by
      rw [mul_inv, mul_pow, pow_sub₀ s hs.ne' hn, pow_one, inv_pow]
      field_simp

variable [MeasurableSpace E] [BorelSpace E] (mu : Measure E) [mu.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem Ζjr (e : Sphere E) (s : ℝ) (hs : 0 < s) : Continuous (kernel e s) := by
  have hn (x : Sphere E) : ‖dilation e s (x : E)‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    rw [← dilationEquiv_coe e s hs.ne']
    simpa only [ContinuousLinearEquiv.coe_coe, map_zero] using
      (Ζdd e s hs.ne').injective.ne (Ζt x)
  unfold kernel
  exact continuous_const.mul
    ((((dilation e s).continuous.comp continuous_subtype_val).norm.inv₀ hn).pow _)

theorem kernel_integrable (e : Sphere E) (s : ℝ) (hs : 0 < s) :
    Integrable (kernel e s) (probability mu) := by
  let : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  exact (Ζjr e s hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


end ShadowVerification.CompressionTail

end

section

open Set MeasureTheory Filter Metric
open scoped Topology
namespace ShadowVerification.CompressionLevels
open Spherical Antipodal AntipodalDensity Compression CompressionJacobian CompressionTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def height (e x : Sphere E) : ℝ := |inner ℝ (e : E) (x : E)|

theorem height_continuous (e : Sphere E) : Continuous (height e) := by unfold height; fun_prop

theorem height_nonneg (e x : Sphere E) : 0 ≤ height e x := abs_nonneg _

theorem Ζka (e x : Sphere E) : ‖Ζc e (x : E)‖ = height e x := by
  rw [Ζcz, norm_smul, Real.norm_eq_abs,
    mem_sphere_zero_iff_norm.mp e.property, mul_one]
  rfl

theorem Ζgr (e x : Sphere E) :
    ‖(x : E) - Ζc e (x : E)‖ ^ 2 = 1 - height e x ^ 2 := by
  have h := projection_sq_sum e x
  rw [Ζka] at h
  linarith

theorem height_le_one (e x : Sphere E) : height e x ≤ 1 := by
  have h := Ζgr e x
  nlinarith [sq_nonneg ‖(x : E) - Ζc e (x : E)‖]

theorem distance_sq (e x : Sphere E) : dist x e ^ 2 = 2 - 2 * inner ℝ (e : E) (x : E) := by
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real,
    mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp e.property,
    real_inner_comm (x : E) (e : E)]
  ring

theorem distance_antipode_sq (e x : Sphere E) :
    dist x (antipode e) ^ 2 = 2 + 2 * inner ℝ (e : E) (x : E) := by
  rw [distance_sq]
  change 2 - 2 * inner ℝ (-(e : E)) (x : E) = _
  rw [inner_neg_left]
  ring

theorem Ζel (e x : Sphere E) (r : ℝ) (hr : 0 ≤ r) :
    x ∈ Ζs e r ↔ 1 - r ^ 2 / 2 ≤ height e x := by
  have h₁ := distance_sq e x
  have h₂ := distance_antipode_sq e x
  have hd₁ := dist_nonneg (x := x) (y := e)
  have hd₂ := dist_nonneg (x := x) (y := antipode e)
  simp only [Ζs, mem_union, mem_closedBall, height, abs_eq_max_neg, le_max_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (by nlinarith)
    · exact Or.inr (by nlinarith)
  · rintro (h | h)
    · exact Or.inl (by nlinarith)
    · exact Or.inr (by nlinarith)

theorem Ζmj (e x : Sphere E) (s : ℝ) :
    ‖dilation e s (x : E)‖ ^ 2 = s ^ 2 + (1 - s ^ 2) * height e x ^ 2 := by
  rw [dilation_norm_sq, Ζka, Ζgr]
  ring

theorem Ζhw (e x : Sphere E) (r : ℝ)
    (hr : 0 < r) (hx : x ∉ Ζs e r) :
    r / 2 ≤ ‖(x : E) - Ζc e (x : E)‖ := by
  have hh : height e x < 1 - r ^ 2 / 2 :=
    lt_of_not_ge (fun h => hx ((Ζel e x r hr.le).mpr h))
  have hsq := Ζgr e x
  have hh0 := height_nonneg e x
  have hh1 := height_le_one e x
  have hn := norm_nonneg ((x : E) - Ζc e (x : E))
  nlinarith [sq_nonneg (1 - r), mul_nonneg (sub_nonneg.mpr hh.le) (add_nonneg hh0 (by nlinarith : 0 ≤ 1 - r ^ 2 / 2))]

variable [FiniteDimensional ℝ E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in

theorem kernel_mono_height (e x y : Sphere E) (s : ℝ) (hs : 1 ≤ s)
    (hxy : height e x ≤ height e y) : kernel e s x ≤ kernel e s y := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hx := Ζmj e x s
  have hy := Ζmj e y s
  have ha : height e x ^ 2 ≤ height e y ^ 2 := by nlinarith [height_nonneg e x, height_nonneg e y]
  have hnorm : ‖dilation e s (y : E)‖ ≤ ‖dilation e s (x : E)‖ := by
    nlinarith [norm_nonneg (dilation e s (x : E)), norm_nonneg (dilation e s (y : E)),
      mul_nonneg (by nlinarith : 0 ≤ s ^ 2 - 1) (sub_nonneg.mpr ha)]
  have hyn : 0 < ‖dilation e s (y : E)‖ := by
    rw [norm_pos_iff, ← dilationEquiv_coe e s hs0.ne']
    simpa only [ContinuousLinearEquiv.coe_coe, map_zero] using
      (Ζdd e s hs0.ne').injective.ne (Ζt y)
  unfold kernel
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hyn hnorm) _)
    (pow_nonneg hs0.le _)

variable [MeasurableSpace E] [BorelSpace E]

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in

theorem superlevel_doubleBall_data (e : Sphere E) (s u : ℝ) (hs : 1 ≤ s)
    (hne : {x : Sphere E | u ≤ kernel e s x}.Nonempty) :
    ∃ r ≥ 0, ∃ y : Sphere E, u ≤ kernel e s y ∧ r ^ 2 = 2 - 2 * height e y ∧
      {x : Sphere E | u ≤ kernel e s x} = Ζs e r := by
  let : CompactSpace (Sphere E) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have hc : IsCompact {x : Sphere E | u ≤ kernel e s x} :=
    (isClosed_le continuous_const (Ζjr e s (zero_lt_one.trans_le hs))).isCompact
  obtain ⟨y, hy, hmin⟩ := hc.exists_isMinOn hne (height_continuous e).continuousOn
  let r := Real.sqrt (2 - 2 * height e y)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = 2 - 2 * height e y := Real.sq_sqrt (by linarith [height_le_one e y])
  refine ⟨r, hr, y, hy, hrsq, ?_⟩
  ext x
  rw [Ζel e x r hr]
  constructor
  · intro hx
    have hm : height e y ≤ height e x := hmin hx
    linarith
  · intro hx
    have hheight : height e y ≤ height e x := by linarith
    exact hy.trans (kernel_mono_height e y x s hs hheight)


end ShadowVerification.CompressionLevels

end

section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.CompressionLayercake

variable {X : Type*} [MeasurableSpace X]

theorem Ζig (nu eta : Measure X) (f : X → ℝ)
    (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hlevel : ∀ t > 0, eta {x | t ≤ f x} ≤ c * nu {x | t ≤ f x}) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂eta ≤ c * ∫⁻ x, ENNReal.ofReal (f x) ∂nu := by
  rw [lintegral_eq_lintegral_meas_le eta (Eventually.of_forall hpos) hf.aemeasurable,
    lintegral_eq_lintegral_meas_le nu (Eventually.of_forall hpos) hf.aemeasurable,
    ← lintegral_const_mul' c _ hc]
  apply lintegral_mono_ae
  exact (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hlevel t ht)

theorem Ζiu (nu eta : Measure X) (f : X → ℝ)
    (hf : Measurable f) (hpos : ∀ x, 0 ≤ f x) (hnu : Integrable f nu) (heta : Integrable f eta)
    (c : ℝ) (hc : 0 ≤ c)
    (hlevel : ∀ t > 0, eta {x | t ≤ f x} ≤ ENNReal.ofReal c * nu {x | t ≤ f x}) :
    ∫ x, f x ∂eta ≤ c * ∫ x, f x ∂nu := by
  have h := Ζig nu eta f hf hpos (ENNReal.ofReal c)
    ENNReal.ofReal_ne_top hlevel
  rw [← ofReal_integral_eq_lintegral_ofReal heta (Eventually.of_forall hpos),
    ← ofReal_integral_eq_lintegral_ofReal hnu (Eventually.of_forall hpos),
    ← ENNReal.ofReal_mul hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_nonneg hpos))).mp h

omit [MeasurableSpace X] in

theorem positive_part_superlevel (q : X → ℝ) (M t : ℝ) (ht : 0 < t) :
    {x | t ≤ max (q x - M) 0} = {x | t + M ≤ q x} := by
  ext x
  simp only [mem_ofPred_eq, le_max_iff]
  constructor
  · intro h
    rcases h with h | h <;> linarith
  · intro h
    exact Or.inl (by linarith)

theorem Ζkb (nu : Measure X) [IsProbabilityMeasure nu]
    (A : Set X) (q : X → ℝ) (hq : Measurable q)
    (hqi : Integrable q nu) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∫ x, q x ∂nu = 1)
    (eps M : ℝ) (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hlevel : ∀ t > M, nu (A ∩ {x | t ≤ q x}) ≤ ENNReal.ofReal eps * nu {x | t ≤ q x}) :
    ∫ x in A, q x ∂nu ≤ eps + M := by
  let f : X → ℝ := fun x => max (q x - M) 0
  have hf : Measurable f := (hq.sub measurable_const).max measurable_const
  have hfi : Integrable f nu := (hqi.sub (integrable_const M)).pos_part
  have hf0 (x : X) : 0 ≤ f x := le_max_right _ _
  have hfq (x : X) : f x ≤ q x := max_le (by linarith) (hq0 x)
  have hshift : ∫ x in A, f x ∂nu ≤ eps * ∫ x, f x ∂nu := by
    apply Ζiu nu (nu.restrict A) f hf hf0 hfi hfi.integrableOn eps heps
    intro t ht
    rw [show {x | t ≤ f x} = {x | t + M ≤ q x} from positive_part_superlevel q M t ht,
      Measure.restrict_apply (measurableSet_le measurable_const hq), inter_comm]
    exact hlevel (t + M) (by linarith)
  have hwhole : ∫ x, f x ∂nu ≤ 1 := by
    rw [← hq1]
    exact integral_mono hfi hqi hfq
  have ha : nu.real A ≤ 1 := by
    exact measureReal_le_one
  calc
    (∫ x in A, q x ∂nu) ≤ ∫ x in A, f x + M ∂nu := by
      apply integral_mono hqi.integrableOn (hfi.integrableOn.add (integrable_const M))
      intro x
      have := le_max_left (q x - M) 0
      dsimp [f]
      linarith
    _ = (∫ x in A, f x ∂nu) + nu.real A * M := by
      rw [integral_add hfi.integrableOn (integrable_const M)]
      simp [measureReal_def]
    _ ≤ eps * (∫ x, f x ∂nu) + nu.real A * M := by linarith
    _ ≤ eps + M := by nlinarith

end ShadowVerification.CompressionLayercake

end

section

open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace ShadowVerification.CompressionConcentration
open Spherical Antipodal AntipodalDensity Compression CompressionJacobian CompressionTail CompressionLevels

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem Ζoz (A : Set (Sphere E))
    (hanti : Ζg A) (e : Sphere E) (he : e ∉ A)
    (hd : Tendsto (fun r => probability mu (A ∩ Ζs e r) / probability mu (Ζs e r))
      (𝓝[>] 0) (𝓝 0)) (eps : ℝ) (heps : 0 < eps) :
    ∃ delta > 0, ∀ r, 0 ≤ r → r < delta →
      probability mu (A ∩ Ζs e r) ≤ ENNReal.ofReal eps * probability mu (Ζs e r) := by
  have hevent := hd.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr heps))
  obtain ⟨delta, hdelta, hsub⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hevent
  refine ⟨delta, hdelta, ?_⟩
  intro r hr hrdelta
  by_cases hr0 : r = 0
  · subst r
    have he' : antipode e ∉ A := by
      intro h
      exact he (by simpa only [Ζu] using hanti _ h)
    have hz : A ∩ Ζs e 0 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rcases hx with ⟨hx, hxball⟩
      simp only [Ζs, closedBall_zero, mem_union, mem_singleton_iff] at hxball
      rcases hxball with rfl | rfl <;> contradiction
    rw [hz, measure_empty]
    exact bot_le
  · have hratio : probability mu (A ∩ Ζs e r) / probability mu (Ζs e r) ≤
        ENNReal.ofReal eps := (hsub ⟨lt_of_le_of_ne hr (Ne.symm hr0), hrdelta⟩).le
    exact (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top)
      (Or.inl (measure_ne_top _ _))).mp hratio

omit [BorelSpace E] [mu.IsAddHaarMeasure] in

theorem high_superlevel_mass_bound (A : Set (Sphere E)) (e : Sphere E)
    (eps delta : ℝ) (hdelta : 0 < delta)
    (hd : ∀ r, 0 ≤ r → r < delta → probability mu (A ∩ Ζs e r) ≤
      ENNReal.ofReal eps * probability mu (Ζs e r))
    (s u : ℝ) (hs : 1 ≤ s)
    (hu : s⁻¹ * (delta / 4)⁻¹ ^ Module.finrank ℝ E < u) :
    probability mu (A ∩ {x | u ≤ kernel e s x}) ≤
      ENNReal.ofReal eps * probability mu {x | u ≤ kernel e s x} := by
  by_cases hne : {x : Sphere E | u ≤ kernel e s x}.Nonempty
  · obtain ⟨r, hr, y, hy, hrsq, heq⟩ := superlevel_doubleBall_data e s u hs hne
    have hymem : y ∈ Ζs e (delta / 2) := by
      by_contra hout
      have hperp := Ζhw e y (delta / 2) (by positivity) hout
      have hbound := kernel_le_away_axis e y s (delta / 4) (zero_lt_one.trans_le hs)
        (by positivity) (by linarith)
      linarith
    have hh := (Ζel e y (delta / 2) (by positivity)).mp hymem
    have hrdelta : r < delta := by nlinarith
    rw [heq]
    exact hd r hr hrdelta
  · have hz := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hz]

theorem Ζnu (A : Set (Sphere E))
    (hanti : Ζg A) (e : Sphere E) (he : e ∉ A)
    (hd : Tendsto (fun r => probability mu (A ∩ Ζs e r) / probability mu (Ζs e r))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => ∫ x in A, kernel e s x ∂probability mu) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact ha.trans_le (integral_nonneg (kernel_nonneg e s hs.le))
  · intro b hb
    obtain ⟨delta, hdelta, hsmall⟩ := Ζoz mu A hanti e he hd
      (b / 2) (by positivity)
    have hM : Tendsto (fun s : ℝ => s⁻¹ * (delta / 4)⁻¹ ^ Module.finrank ℝ E) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul_const ((delta / 4)⁻¹ ^ Module.finrank ℝ E)
    have hMsmall := hM.eventually (eventually_lt_nhds (show (0 : ℝ) < b / 2 by positivity))
    filter_upwards [eventually_ge_atTop (1 : ℝ), hMsmall] with s hs hMs
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    have hbound := CompressionLayercake.Ζkb (probability mu) A
      (kernel e s) (Ζjr e s hs0).measurable (kernel_integrable mu e s hs0)
      (kernel_nonneg e s hs0.le) (kernel_integral_one mu e s hs0) (b / 2)
      (s⁻¹ * (delta / 4)⁻¹ ^ Module.finrank ℝ E) (by positivity) (by positivity)
      (fun u hu => high_superlevel_mass_bound mu A e (b / 2) delta hdelta hsmall s u hs hu)
    linarith

theorem Ζnv (A : Set (Sphere E)) (hA : MeasurableSet A)
    (hanti : Ζg A) (e : Sphere E) (he : e ∉ A)
    (hd : Tendsto (fun r => probability mu (A ∩ Ζs e r) / probability mu (Ζs e r))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (Ζl mu A e) atTop (𝓝 0) := by
  have h := (Ζnu mu A hanti e he hd).comp Real.tendsto_sqrt_atTop
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Ζef mu A hA e t ht]
  exact (Ζjz mu A hA e (Real.sqrt t) (Real.sqrt_pos.mpr ht)).symm

theorem Ζjh (A : Set (Sphere E)) (hA : MeasurableSet A)
    (hanti : Ζg A) (hp : area mu A < 1) :
    ∃ e : Sphere E, Tendsto (Ζl mu A e) atTop (𝓝 0) := by
  obtain ⟨e, he, hd⟩ := Ζmd mu A hA hanti hp
  exact ⟨e, Ζnv mu A hA hanti e he hd⟩

end ShadowVerification.CompressionConcentration

end

section

open Set MeasureTheory Filter
open scoped Topology
namespace ShadowVerification.OptimizerCompression
open Spherical Integrated Compression AmbientArea FullFrame

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def path (e : Ζa n) (t : ℝ) : Ambient n :=
  Ζk.symm (Ζw e t)

theorem path_continuous (e : Ζa n) : Continuous (path e) :=
  Ζk.symm.continuous.comp (Ζmc e)

theorem path_one (e : Ζa n) : path e 1 = base := by
  apply Ζk.injective
  rw [path, ContinuousLinearEquiv.apply_symm_apply, Ζjd, coordinate_base]

theorem path_eq_point (e : Ζa n) (t : ℝ) (ht : 0 < t) :
    path e t = point (Ζbd e t ht) := rfl

variable [Nonempty n] [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

omit [Nonempty n] [BorelSpace (EuclideanSpace ℝ n)] [mu.IsAddHaarMeasure] in
theorem Ζhn (A : Set (Ζa n)) (e : Ζa n) (t : ℝ) :
    primal mu A (path e t) = Ζl mu A e t := by
  simp only [primal, path, Ζl, ContinuousLinearEquiv.apply_symm_apply]

theorem compressionArea_one (A : Set (Ζa n)) (hA : MeasurableSet A) (e : Ζa n) :
    Ζl mu A e 1 = area mu A := by
  rw [← Ζhn, path_one, ProfileContact.Ζdm mu A hA]

theorem Ζhd (A : Set (Ζa n)) (p : ℝ)
    (hlocal : primal mu A =ᶠ[𝓝 (base (n := n))] (fun _ => p))
    (e : Ζa n) (t : ℝ) (ht : 0 < t) : Ζl mu A e t = p := by
  have hp : Tendsto (path e) (𝓝 1) (𝓝 (base (n := n))) := by
    simpa only [path_one] using (path_continuous e).continuousAt.tendsto (x := (1 : ℝ))
  have hnear : Ζl mu A e =ᶠ[𝓝 1] (fun _ => p) := by
    filter_upwards [hp.eventually hlocal] with s hs
    simpa only [Ζhn] using hs
  exact (Ζda mu A e).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) (convex_Ioi (0 : ℝ)).isPreconnected
    (by norm_num : (1 : ℝ) ∈ Ioi 0) hnear ht

theorem Ζhe (p : ℝ) (A : Set (Ζa n))
    (hA : Profile.Ζac mu p A) (k rho : ℝ)
    (hexp : ProfileSupport.Ζi (Profile.profile mu) p k rho)
    (hk : 0 < k) (hn : (2 : ℝ) < Fintype.card n) (hiso : Paired.Ζf mu A = 0)
    (e : Ζa n) (t : ℝ) (ht : 0 < t) : Ζl mu A e t = p :=
  Ζhd mu A p
    (LocalArea.Ζht mu p A hA k rho hexp hk hn hiso) e t ht

theorem Ζhx (p : ℝ) (A : Set (Ζa n))
    (hA : Profile.Ζac mu p A) (k rho : ℝ)
    (hexp : ProfileSupport.Ζi (Profile.profile mu) p k rho)
    (hk : 0 < k) (hn : (2 : ℝ) < Fintype.card n) (hp : 0 < p)
    (e : Ζa n)
    (hlimit : Tendsto (Ζl mu A e) atTop (𝓝 0)) : Paired.Ζf mu A ≠ 0 := by
  intro hiso
  have he : Ζl mu A e =ᶠ[atTop] (fun _ => p) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact Ζhe mu p A hA k rho hexp hk hn hiso e t ht
  have hc : Tendsto (Ζl mu A e) atTop (𝓝 p) := tendsto_const_nhds.congr' he.symm
  exact hp.ne' (tendsto_nhds_unique hc hlimit)

theorem Ζkc (p : ℝ) (A : Set (Ζa n))
    (hA : Profile.Ζac mu p A) (k rho : ℝ)
    (hexp : ProfileSupport.Ζi (Profile.profile mu) p k rho)
    (hk : 0 < k) (hn : (2 : ℝ) < Fintype.card n) (hp : 0 < p) (hp1 : p < 1) :
    Paired.Ζf mu A ≠ 0 := by
  obtain ⟨e, hlimit⟩ := CompressionConcentration.Ζjh mu A
    hA.measurable hA.antipodal (by simpa only [hA.mass] using hp1)
  exact Ζhx mu p A hA k rho hexp hk hn hp e hlimit


end ShadowVerification.OptimizerCompression

end

section

open Set MeasureTheory Filter
open scoped Topology Matrix.Norms.Frobenius
namespace ShadowVerification.AffineContact
open Spherical Integrated FullFrame AmbientArea ActualContact MomentField ContactOperator
open Compression OptimizerCompression
open _root_.ShadowVerification.Dual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dilation_inner (e : Sphere E) (s : ℝ) (x y : E) :
    inner ℝ (dilation e s x) y = inner ℝ x (dilation e s y) := by
  simp only [Ζbv, Ζcz, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
  rw [real_inner_comm x (e : E)]
  ring

variable [FiniteDimensional ℝ E]

theorem dual_compression (e : Sphere E) (t : ℝ) (ht : 0 < t) :
    dualEquiv (Ζbd e t ht) = Ζbd e t⁻¹ (inv_pos.mpr ht) := by
  symm
  apply DualFlow.Ζnz
  intro x y
  change inner ℝ (dilation e (Real.sqrt t) x) (dilation e (Real.sqrt t⁻¹) y) = _
  rw [dilation_inner, dilation_comp, Real.sqrt_inv,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne', Ζmb]
  rfl

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

theorem affine_local_constant (A B : Set (Ζa n))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (q p k : ℝ)
    (hmax : IsLocalMax (contact mu A B q p k 0) (base (n := n))) :
    contact mu A B q p k 0 =ᶠ[𝓝 (base (n := n))]
      (fun _ => contact mu A B q p k 0 base) := by
  let T := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n)
  have hp : point T = base := ActualLocal.Ζam
  have hnear : ∀ᶠ x in 𝓝 (base (n := n)),
      ContDiffAt ℝ 2 (contact mu A B q p k 0) x ∧
      (coefficients mu A 0 x).PosSemidef ∧
      (1 : ℝ) * ‖(0 : ℝ)‖ ^ 2 ≤ WeightedFrame.op (coefficients mu A 0)
        (fun i x => Ζbb i x) (drift mu A 0) (contact mu A B q p k 0) x := by
    filter_upwards [hp ▸ Ζew T] with x hx
    obtain ⟨U,rfl⟩ := hx
    refine ⟨Ζbr mu A B q p k 0 U,
      (FullWeight.Ζdl (moment mu A) 0 _ le_rfl (by simp)).posSemidef, ?_⟩
    simpa using variable_source mu A B hA hB q p k 0 0 U le_rfl le_rfl (by simp) (by simp)
  have h := WeightedOpen.Ζfr
    (coefficients mu A 0) (fun i x => Ζbb i x) (drift mu A 0)
    (contact mu A B q p k 0) (fun _ => (0 : ℝ)) base 1 zero_lt_one
    (fun i j => by simpa only [hp] using Ζei mu A 0 T i j)
    (fun i => (Ζbb i).continuous.continuousAt)
    (by simpa only [hp] using Ζon mu A 0 T)
    (FullWeight.Ζdl (moment mu A) 0 _ le_rfl (by simp))
    Ζfj hmax hnear
  exact h.mono fun _ hx => hx.1

theorem dual_path (B : Set (Ζa n)) (hB : MeasurableSet B)
    (e : Ζa n) (t : ℝ) (ht : 0 < t) :
    dual mu B (path e t) = Ζl mu B e t⁻¹ := by
  rw [path_eq_point e t ht, Ζfq mu B hB, dual_compression,
    Ζef mu B hB e t⁻¹ (inv_pos.mpr ht)]

theorem contact_path (A B : Set (Ζa n)) (hB : MeasurableSet B)
    (q p k : ℝ) (e : Ζa n) (t : ℝ) (ht : 0 < t) :
    contact mu A B q p k 0 (path e t) =
      Ζl mu B e t⁻¹ + q + k * (Ζl mu A e t - p) := by
  rw [contact, dual_path mu B hB e t ht, Ζhn]
  simp [Contact.support, add_assoc]

omit [DecidableEq n] in
theorem analytic_affine_path (A B : Set (Ζa n)) (q p k : ℝ) (e : Ζa n) :
    AnalyticOnNhd ℝ
      (fun t => Ζl mu B e t⁻¹ + q + k * (Ζl mu A e t - p))
      (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have hB := (Ζda mu B e t⁻¹ (inv_pos.mpr ht)).comp
    (analyticAt_id.inv ht.ne')
  exact (hB.add analyticAt_const).add
    (analyticAt_const.mul ((Ζda mu A e t ht).sub analyticAt_const))

theorem Ζpa (A B : Set (Ζa n))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (q p k : ℝ)
    (hmax : IsLocalMax (contact mu A B q p k 0) (base (n := n)))
    (e : Ζa n) (t : ℝ) (ht : 0 < t) :
    contact mu A B q p k 0 (path e t) = contact mu A B q p k 0 base := by
  have hp : Tendsto (path e) (𝓝 1) (𝓝 (base (n := n))) := by
    simpa only [path_one] using (path_continuous e).continuousAt.tendsto (x := (1 : ℝ))
  have hnear := hp.eventually (affine_local_constant mu A B hA hB q p k hmax)
  have he : (fun s => Ζl mu B e s⁻¹ + q + k * (Ζl mu A e s - p))
      =ᶠ[𝓝 1] (fun _ => contact mu A B q p k 0 base) := by
    filter_upwards [hnear, isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi 0 by norm_num)] with s hs hpos
    rw [← contact_path mu A B hB q p k e s hpos]
    exact hs
  rw [contact_path mu A B hB q p k e t ht]
  exact (analytic_affine_path mu A B q p k e).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) (convex_Ioi (0 : ℝ)).isPreconnected
    (by norm_num : (1 : ℝ) ∈ Ioi 0) he ht

end ShadowVerification.AffineContact

end

section

open Set MeasureTheory Filter
open scoped Topology
namespace ShadowVerification.ProfileConcavity
open Spherical Integrated FullFrame AmbientArea ActualContact Profile ProfileClosedness
open Compression OptimizerCompression AffineContact
open _root_.ShadowVerification.Dual

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

omit [DecidableEq n] [Nonempty n] [BorelSpace (EuclideanSpace ℝ n)] [mu.IsAddHaarMeasure] in
theorem profile_zero : profile mu 0 = 0 := by
  have h := (Attainment.empty_optimizer mu).minimal
  simpa [shadow, area] using h.symm

theorem Ζkd (A B : Set (Ζa n))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : Antipodal.Ζg A) (hb : Antipodal.Ζg B) (hAB : Avoids A B)
    (T : EuclideanSpace ℝ n ≃L[ℝ] EuclideanSpace ℝ n) :
    (primal mu A (point T), dual mu B (point T)) ∈ region mu := by
  rw [Ζcy mu A hA, Ζfq mu B hB]
  exact ⟨action T '' A, action (dualEquiv T) '' B,
    Ζn T A hA, Ζn (dualEquiv T) B hB,
    Antipodal.Ζfx T A ha, Antipodal.Ζfx (dualEquiv T) B hb,
    Ζod T A B hAB, rfl, rfl⟩

set_option maxHeartbeats 800000 in
theorem chord_bound (hd : 2 < Module.finrank ℝ (EuclideanSpace ℝ n))
    (a b p q k : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hap : a < p) (hpb : p < b)
    (hqa : q = profile mu a) (hqb : q + k * (b - a) = profile mu b) :
    q + k * (p - a) ≤ profile mu p := by
  by_contra! hbad
  let S : Set (ℝ × ℝ) := region mu ∩ {z | z.1 ∈ Icc a b}
  let F : ℝ × ℝ → ℝ := fun z => z.2 + q + k * (z.1 - a)
  have hc : IsCompact S := (region_compact mu hd).inter_right
    (isClosed_Icc.preimage continuous_fst)
  have hstart : (p, 1 - profile mu p) ∈ S :=
    ⟨optimal_mem_region mu hd p ⟨by linarith, by linarith⟩, hap.le, hpb.le⟩
  obtain ⟨w,hw,hmax⟩ := hc.exists_isMaxOn ⟨_,hstart⟩
    (show ContinuousOn F S from (by unfold F; fun_prop : Continuous F).continuousOn)
  have hwgt : 1 < F w := by
    have h := hmax hstart
    change 1 - profile mu p + q + k * (p - a) ≤ F w at h
    linarith
  have hwbound := Ζmg mu hw.1
  have haw : a < w.1 := by
    have hle := hw.2.1
    apply lt_of_le_of_ne hle
    intro he
    have he' : w.1 = a := he.symm
    rw [he', ← hqa] at hwbound
    dsimp [F] at hwgt
    rw [he'] at hwgt
    nlinarith
  have hwb : w.1 < b := by
    apply lt_of_le_of_ne hw.2.2
    intro he
    rw [he, ← hqb] at hwbound
    dsimp [F] at hwgt
    rw [he] at hwgt
    linarith
  obtain ⟨A,B,hA,hB,haA,haB,hAB,hmA,hmB⟩ := hw.1
  have hbase : contact mu A B q a k 0 (base (n := n)) = F w := by
    rw [contact, ProfileContact.Ζdm mu A hA, ProfileContact.dual_base mu B hB, hmA,hmB]
    simp [F,Contact.support,add_assoc]
  let T := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ n)
  have hpoint : point T = base := ActualLocal.Ζam
  have hcont : ContinuousAt (primal mu A) (base (n := n)) := by
    simpa only [hpoint] using (Ζak mu A T).continuousAt
  have hslab : ∀ᶠ x in 𝓝 (base (n := n)), primal mu A x ∈ Ioo a b :=
    hcont.eventually (isOpen_Ioo.mem_nhds (by rw [ProfileContact.Ζdm mu A hA,hmA]; exact ⟨haw,hwb⟩))
  have hlocal : IsLocalMax (contact mu A B q a k 0) (base (n := n)) := by
    filter_upwards [hpoint ▸ MomentField.Ζew T,hslab] with x hx hxs
    obtain ⟨U,rfl⟩ := hx
    rw [hbase]
    have h := hmax (show (primal mu A (point U), dual mu B (point U)) ∈ S from
      ⟨Ζkd mu A B hA hB haA haB hAB U,hxs.1.le,hxs.2.le⟩)
    simpa [contact,Contact.support,F,add_assoc] using h
  obtain ⟨e,hlim⟩ := CompressionConcentration.Ζjh mu A hA haA
    (by rw [hmA]; linarith)
  have hconstant (t : ℝ) (ht : 0 < t) :
      contact mu A B q a k 0 (path e t) = F w :=
    (Ζpa mu A B hA hB q a k hlocal e t ht).trans hbase
  by_cases ha0 : a = 0
  · have hq0 : q = 0 := by rw [hqa,ha0,profile_zero]
    have hineq : ∀ᶠ t : ℝ in atTop, F w ≤ 1 + k * Ζl mu A e t := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have h := Ζcr mu (action (dualEquiv (Ζbd e t ht)) '' B)
      change Ζd mu B (dualEquiv (Ζbd e t ht)) ≤ 1 at h
      rw [← Ζfq mu B hB, ← path_eq_point e t ht] at h
      have hh := hconstant t ht
      rw [contact,Ζhn] at hh
      simp only [Contact.support,hq0,ha0,sub_zero,zero_div,zero_mul,sub_zero,zero_add] at hh
      linarith
    have ht : Tendsto (fun t => 1 + k * Ζl mu A e t) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hlim)
    exact (not_le_of_gt hwgt) (ge_of_tendsto ht hineq)
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    obtain ⟨R,hR,hlow⟩ := (eventually_gt_atTop (1 : ℝ)).and
      (hlim.eventually (eventually_lt_nhds ha')) |>.exists
    have hca : ContinuousOn (Ζl mu A e) (Icc 1 R) := by
      intro t ht
      exact ((Ζda mu A e) t (show 0 < t by linarith [ht.1])).continuousAt.continuousWithinAt
    obtain ⟨t,ht,hat⟩ := intermediate_value_Icc' hR.le hca
      (show a ∈ Icc (Ζl mu A e R) (Ζl mu A e 1) by
        rw [compressionArea_one mu A hA e,hmA]; exact ⟨hlow.le,haw.le⟩)
    have ht0 : 0 < t := by linarith [ht.1]
    have hreg := Ζkd mu A B hA hB haA haB hAB (Ζbd e t ht0)
    have h := Ζmg mu hreg
    rw [← path_eq_point e t ht0,Ζhn,hat,← hqa] at h
    have hh := hconstant t ht0
    rw [contact,Ζhn,hat] at hh
    simp only [Contact.support,sub_self,mul_zero,zero_pow (by norm_num : 2 ≠ 0),zero_div,
      sub_zero,add_zero] at hh
    exact (not_le_of_gt hwgt) (by linarith)

theorem concave (hd : 2 < Module.finrank ℝ (EuclideanSpace ℝ n)) :
    ConcaveOn ℝ (Icc 0 1) (profile mu) := by
  apply concaveOn_of_slope_anti_adjacent (convex_Icc (0 : ℝ) 1)
  intro a p b ha hb hap hpb
  have hab : a < b := hap.trans hpb
  have h := chord_bound mu hd a b p (profile mu a)
    ((profile mu b - profile mu a) / (b-a)) ha.1 hb.2 hap hpb rfl
    (by rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]; ring)
  apply (div_le_div_iff₀ (sub_pos.mpr hpb) (sub_pos.mpr hap)).mpr
  have hdpos := sub_pos.mpr hab
  have hh := mul_le_mul_of_nonneg_right h hdpos.le
  field_simp at hh
  nlinarith

theorem locallyLipschitz (hd : 2 < Module.finrank ℝ (EuclideanSpace ℝ n)) :
    LocallyLipschitzOn (Ioo 0 1) (profile mu) := by
  simpa only [interior_Icc] using (concave mu hd).locallyLipschitzOn_interior

theorem continuous_interior (hd : 2 < Module.finrank ℝ (EuclideanSpace ℝ n)) :
    ContinuousOn (profile mu) (Ioo 0 1) := (locallyLipschitz mu hd).continuousOn

end ShadowVerification.ProfileConcavity

end

section

open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.ProfileEndpoints
open Spherical Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem avoiding_mass_bound (hd : 1 < Module.finrank ℝ E)
    (A B : Set (Sphere E)) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Avoids A B) :
    area mu A + area mu B ≤ 1 := by
  let I := OrthogonalIncidence.realization mu hd
  let nu := I.measure
  let : IsProbabilityMeasure nu := by
    dsimp [nu,I,OrthogonalIncidence.realization]
    infer_instance
  let S : Set (Sphere E × Sphere E) := Prod.fst ⁻¹' A
  let T : Set (Sphere E × Sphere E) := Prod.snd ⁻¹' B
  have hz : nu (S ∩ T) = 0 := IncidenceRounding.Ζiq nu
    (fun x y : Sphere E => inner ℝ (x : E) (y : E) = 0) I.orthogonal A B hAB
  have hS : nu.real S = area mu A := I.firstMarginal.measureReal_preimage hA.nullMeasurableSet
  have hT : nu.real T = area mu B := I.secondMarginal.measureReal_preimage hB.nullMeasurableSet
  have he := measureReal_union_add_inter (μ := nu) (s := S) (hB.preimage measurable_snd)
  have hzero : nu.real (S ∩ T) = 0 := by simp only [measureReal_def,hz,ENNReal.toReal_zero]
  rw [hzero,add_zero,hS,hT] at he
  rw [← he]
  exact (measureReal_mono (subset_univ _)).trans_eq (by simp)

theorem mass_le_shadow (hd : 1 < Module.finrank ℝ E)
    (A : Set (Sphere E)) (hA : MeasurableSet A) : area mu A ≤ area mu (shadow A) := by
  have h := avoiding_mass_bound mu hd A (Ζao mu A) hA
    (Ζav mu A) (Ζcd mu A)
  rw [Ζcw mu A] at h
  linarith

theorem mass_le_profile (hd : 1 < Module.finrank ℝ E) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    p ≤ profile mu p := by
  apply le_csInf (ProfileSequence.Ζgp mu hd p hp.1 hp.2)
  rintro q ⟨A,hA,_,hmA,hmS⟩
  simpa only [hmA,hmS] using mass_le_shadow mu hd A hA

theorem Ζob (hd : 1 < Module.finrank ℝ E) : profile mu 1 = 1 :=
  le_antisymm (ProfileSequence.profile_bounds mu hd 1 zero_le_one le_rfl).2
    (mass_le_profile mu hd 1 ⟨zero_le_one,le_rfl⟩)

theorem continuous_zero (hd : 1 < Module.finrank ℝ E) :
    ContinuousWithinAt (profile mu) (Icc 0 1) 0 := by
  have hzero : profile mu 0 = 0 := by
    have h := (Attainment.empty_optimizer mu).minimal
    simpa [shadow,area] using h.symm
  apply Metric.continuousWithinAt_iff.mpr
  intro eps heps
  obtain ⟨r,hr,hrp⟩ := SmallShadowCaps.profile_small_near_zero mu hd eps heps
  refine ⟨r,hr,fun p hp hdist => ?_⟩
  rw [hzero,Real.dist_eq,sub_zero,abs_of_nonneg (ProfileSequence.profile_bounds mu hd p hp.1 hp.2).1]
  apply hrp p hp.1
  have h : |p| < r := by simpa only [Real.dist_eq,sub_zero] using hdist
  exact (le_abs_self p).trans h.le

theorem continuous_one (hd : 1 < Module.finrank ℝ E) :
    ContinuousWithinAt (profile mu) (Icc 0 1) 1 := by
  apply Metric.continuousWithinAt_iff.mpr
  intro eps heps
  refine ⟨eps,heps,fun p hp hdist => ?_⟩
  rw [Ζob mu hd,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr
    (ProfileSequence.profile_bounds mu hd p hp.1 hp.2).2)]
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hp.2)] at hdist
  linarith [mass_le_profile mu hd p hp]

end ShadowVerification.ProfileEndpoints

end

section

open Set Filter MeasureTheory
open scoped Topology Asymptotics
namespace ShadowVerification.RightSlopeTaylor
open ProfileSupport

theorem expansion_hasDerivAt (f : ℝ → ℝ) (p k rho : ℝ)
    (h : Ζi f p k rho) : HasDerivAt f k p := by
  have hz : Tendsto (fun x : ℝ => x-p) (𝓝 p) (𝓝 0) := by
    simpa using (tendsto_id.sub_const p : Tendsto (fun x : ℝ => x-p) (𝓝 p) (𝓝 (p-p)))
  have ho : (fun x : ℝ => x-p) =o[𝓝 p] (fun _ => (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr hz
  have hsq : (fun x : ℝ => (x-p)^2) =o[𝓝 p] (fun x => x-p) := by
    simpa only [one_mul,← pow_two] using ho.mul_isBigO (Asymptotics.isBigO_refl (fun x : ℝ => x-p) (𝓝 p))
  have hh := (h.trans hsq).sub (hsq.const_mul_left (rho/2))
  have he : (fun x => (f x - Contact.support (f p) p k rho x) - rho/2*(x-p)^2) =
      fun x => f x - f p - (x-p) * k := by
    funext x
    dsimp [Contact.support]
    ring
  rw [he] at hh
  exact HasDerivAt.of_isLittleO (by simpa only [smul_eq_mul] using hh)

theorem Ζms (f v : ℝ → ℝ) (a b p lam : ℝ)
    (hp : p ∈ Ioo a b) (hf : ContinuousOn f (Ioo a b))
    (hv : ∀ x ∈ Ioo a b, HasDerivWithinAt f (v x) (Ioi x) x)
    (hvp : HasDerivAt v lam p) : Ζi f p (v p) (-lam) := by
  let R : ℝ → ℝ := fun x => f x - Contact.support (f p) p (v p) (-lam) x
  let D : ℝ → ℝ := fun x => v x - Contact.slope p (v p) (-lam) x
  have hR0 : R p = 0 := by simp [R,Contact.support]
  have hRc : ContinuousOn R (Ioo a b) := hf.sub (by unfold Contact.support; fun_prop)
  have hRd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivWithinAt R (D x) (Ici x) x :=
    ((hv x hx).sub (Contact.support_hasDeriv (f p) p (v p) (-lam) x).hasDerivWithinAt).Ici_of_Ioi
  have hDo : D =o[𝓝 p] (fun x => x-p) := by
    have he : D = fun x => v x - v p - (x-p) * lam := by
      funext x
      dsimp [D,Contact.slope]
      ring
    rw [he]
    simpa only [smul_eq_mul] using hvp.isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro eps heps
  have hn := (hDo.def heps).and (isOpen_Ioo.mem_nhds hp)
  obtain ⟨d,hd,hnear⟩ := Metric.eventually_nhds_iff.mp hn
  filter_upwards [Metric.ball_mem_nhds p hd] with s hs
  have hsd : |s-p| < d := by simpa only [Metric.mem_ball,Real.dist_eq] using hs
  have hinterval (t : ℝ) (ht : t ∈ uIcc p s) :
      t ∈ Ioo a b ∧ ‖D t‖ ≤ eps * |s-p| := by
    have htle : |t-p| ≤ |s-p| := by
      rcases le_total p s with hps | hsp
      · rw [uIcc_of_le hps] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr hps)]
        linarith [ht.2]
      · rw [uIcc_of_ge hsp] at ht
        rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr hsp)]
        linarith [ht.1]
    have h := hnear (show dist t p < d by rw [Real.dist_eq]; exact htle.trans_lt hsd)
    exact ⟨h.2,h.1.trans (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using htle) heps.le)⟩
  have hbound : ‖R s‖ ≤ eps * |s-p| ^ 2 := by
    rcases le_total p s with hps | hsp
    · have hsub : Icc p s ⊆ Ioo a b := fun t ht => (hinterval t (by rwa [uIcc_of_le hps])).1
      have h := norm_image_sub_le_of_norm_deriv_right_le_segment (hRc.mono hsub)
        (fun t ht => hRd t (hsub ⟨ht.1,ht.2.le⟩))
        (fun t ht => (hinterval t (by rw [uIcc_of_le hps]; exact ⟨ht.1,ht.2.le⟩)).2)
        s (right_mem_Icc.mpr hps)
      rw [hR0,sub_zero] at h
      rw [abs_of_nonneg (sub_nonneg.mpr hps)] at h ⊢
      nlinarith
    · have hsub : Icc s p ⊆ Ioo a b := fun t ht => (hinterval t (by rwa [uIcc_of_ge hsp])).1
      have h := norm_image_sub_le_of_norm_deriv_right_le_segment (hRc.mono hsub)
        (fun t ht => hRd t (hsub ⟨ht.1,ht.2.le⟩))
        (fun t ht => (hinterval t (by rw [uIcc_of_ge hsp]; exact ⟨ht.1,ht.2.le⟩)).2)
        p (right_mem_Icc.mpr hsp)
      rw [hR0,zero_sub,norm_neg] at h
      rw [abs_of_nonpos (sub_nonpos.mpr hsp)] at h ⊢
      nlinarith
  simpa only [R,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (s-p)),sq_abs] using hbound

noncomputable def Ζv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -derivWithin (-f) (Ioi x) x

theorem Ζhy (f : ℝ → ℝ) (a b : ℝ) (hf : ConcaveOn ℝ (Icc a b) f)
    (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivWithinAt f (Ζv f x) (Ioi x) x := by
  have h := (hf.neg.hasDerivWithinAt_rightDeriv_of_mem_interior
    (show x ∈ interior (Icc a b) by simpa only [interior_Icc] using hx)).neg
  simpa only [neg_neg,Ζv] using h

theorem Ζnc (f : ℝ → ℝ) (a b : ℝ) (hf : ConcaveOn ℝ (Icc a b) f) :
    AntitoneOn (Ζv f) (Ioo a b) := by
  have h := hf.neg.monotoneOn_rightDeriv
  intro x hx y hy hxy
  exact neg_le_neg (h (by simpa only [interior_Icc] using hx)
    (by simpa only [interior_Icc] using hy) hxy)

theorem Ζnw (f : ℝ → ℝ) (a b : ℝ) (hf : ConcaveOn ℝ (Icc a b) f) :
    ∀ᵐ p : ℝ, p ∈ Ioo a b → DifferentiableAt ℝ (Ζv f) p := by
  have h := hf.neg.monotoneOn_rightDeriv.ae_differentiableWithinAt_of_mem
  filter_upwards [h] with p hp hpin
  have hin : p ∈ interior (Icc a b) := by simpa only [interior_Icc] using hpin
  exact ((hp hin).differentiableAt (isOpen_interior.mem_nhds hin)).neg

theorem ae_quadratic_expansion (f : ℝ → ℝ) (a b : ℝ) (hf : ConcaveOn ℝ (Icc a b) f) :
    ∀ᵐ p : ℝ, p ∈ Ioo a b →
      Ζi f p (Ζv f p) (-deriv (Ζv f) p) := by
  filter_upwards [Ζnw f a b hf] with p hp hpin
  apply Ζms f (Ζv f) a b p _ hpin
  · simpa only [interior_Icc] using hf.continuousOn_interior
  · exact Ζhy f a b hf
  · exact (hp hpin).hasDerivAt

end ShadowVerification.RightSlopeTaylor

end

section

open Set MeasureTheory Filter
open scoped Topology
namespace ShadowVerification.ProfileRegularity
open Spherical Profile RightSlopeTaylor ProfileEndpoints

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]
  (hd : 2 < Module.finrank ℝ (EuclideanSpace ℝ n))

include hd

theorem continuous : ContinuousOn (profile mu) (Icc 0 1) := by
  intro p hp
  by_cases hp0 : p = 0
  · rw [hp0]
    exact continuous_zero mu (by omega)
  by_cases hp1 : p = 1
  · rw [hp1]
    exact continuous_one mu (by omega)
  have hin : p ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hp.1 (Ne.symm hp0),lt_of_le_of_ne hp.2 hp1⟩
  exact ((ProfileConcavity.continuous_interior mu hd).continuousAt (isOpen_Ioo.mem_nhds hin)).continuousWithinAt

theorem rightSlope_lower_bound (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    (1 - profile mu p) / (1-p) ≤ Ζv (profile mu) p := by
  have h := (ProfileConcavity.concave mu hd).slope_le_of_hasDerivWithinAt_Ioi
    (show p ∈ Icc (0 : ℝ) 1 from ⟨hp.1.le,hp.2.le⟩) (right_mem_Icc.mpr zero_le_one) hp.2
    (Ζhy (profile mu) 0 1 (ProfileConcavity.concave mu hd) p hp)
  simpa only [slope_def_field,Ζob mu (by omega)] using h

theorem rightSlope_pos (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < Ζv (profile mu) p := by
  have hlt := SmallShadowCaps.profile_lt_one mu (by omega) p hp.1.le hp.2
  exact (div_pos (sub_pos.mpr hlt) (sub_pos.mpr hp.2)).trans_le (rightSlope_lower_bound mu hd p hp)



theorem curvature_nonneg (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 ≤ -deriv (Ζv (profile mu)) p := by
  have h := (Ζnc (profile mu) 0 1 (ProfileConcavity.concave mu hd)).derivWithin_nonpos (x := p)
  rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hp)] at h
  linarith

theorem Ζfg :
    ∀ᵐ p : ℝ, p ∈ Ioo (0 : ℝ) 1 →
      0 < Ζv (profile mu) p ∧ 0 ≤ -deriv (Ζv (profile mu)) p ∧
      HasDerivAt (profile mu) (Ζv (profile mu) p) p ∧
      ProfileSupport.Ζi (profile mu) p (Ζv (profile mu) p)
        (-deriv (Ζv (profile mu)) p) := by
  filter_upwards [ae_quadratic_expansion (profile mu) 0 1 (ProfileConcavity.concave mu hd)] with p hp hpin
  exact ⟨rightSlope_pos mu hd p hpin,curvature_nonneg mu hd p hpin,
    expansion_hasDerivAt _ _ _ _ (hp hpin),hp hpin⟩


theorem ae_optimizer_nonisotropic :
    ∀ᵐ p : ℝ, p ∈ Ioo (0 : ℝ) 1 →
      (∃ A : Set (Sphere (EuclideanSpace ℝ n)), Ζac mu p A) ∧
      ∀ A : Set (Sphere (EuclideanSpace ℝ n)), Ζac mu p A → Paired.Ζf mu A ≠ 0 := by
  filter_upwards [Ζfg mu hd] with p hp hpin
  obtain ⟨A,_,_,hA⟩ := IncidenceAttainment.exists_optimizer mu hd p hpin.1.le hpin.2.le
  refine ⟨⟨A,hA⟩,fun B hB => ?_⟩
  have hn : (2 : ℝ) < Fintype.card n := by
    have h : 2 < Fintype.card n := by simpa using hd
    exact_mod_cast h
  exact OptimizerCompression.Ζkc mu p B hB
    (Ζv (profile mu) p) (-deriv (Ζv (profile mu)) p)
    (hp hpin).2.2.2 (hp hpin).1 hn hpin.1 hpin.2

end ShadowVerification.ProfileRegularity

end

section

open scoped BigOperators Matrix

namespace ShadowVerification

variable {ι n : Type*} [Fintype ι] [Fintype n]

theorem Ζkw
    (G : Matrix n n ℝ) (hG : G.IsSymm) (htrace : G.trace = 0) (hne : G ≠ 0) :
    ∃ (d : ℝ) (z : n → ℝ), 0 < d ∧ z ⬝ᵥ z = 1 ∧ G *ᵥ z = (-d) • z := by
  classical
  have hHerm : G.IsHermitian := by simpa using hG
  have hneg : ∃ i, hHerm.eigenvalues i < 0 := by
    by_contra h
    push Not at h
    have hpsd : G.PosSemidef := hHerm.posSemidef_iff_eigenvalues_nonneg.mpr h
    exact hne (hpsd.trace_eq_zero_iff.mp htrace)
  obtain ⟨i, hi⟩ := hneg
  refine ⟨-hHerm.eigenvalues i, ⇑(hHerm.eigenvectorBasis i), neg_pos.mpr hi, ?_, ?_⟩
  · have hvnorm : ‖hHerm.eigenvectorBasis i‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
    have hin : inner ℝ (hHerm.eigenvectorBasis i) (hHerm.eigenvectorBasis i) = 1 := by
      simp [inner_self_eq_norm_sq_to_K, hvnorm]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hin
  · simpa using hHerm.mulVec_eigenvectorBasis i

theorem Ζhz
    (G : Matrix n n ℝ) (z : n → ℝ) (d D : ℝ)
    (hz : z ⬝ᵥ z = 1) (heigen : G *ᵥ z = (-d) • z)
    (hRayleigh : ∀ w : n → ℝ, w ⬝ᵥ w = 1 → -D ≤ w ⬝ᵥ (G *ᵥ w)) :
    d ≤ D := by
  have h := hRayleigh z hz
  rw [heigen, dotProduct_smul, hz] at h
  simpa using h


end ShadowVerification

end

section

open Matrix Set MeasureTheory Filter
open scoped Topology BigOperators
namespace ShadowVerification.ProfileVariations
open Spherical Profile ProfileSupport Paired Integrated RightSlopeTaylor OptimizerVariation

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]
  (hdim : 2 < Module.finrank ℝ (EuclideanSpace ℝ n))

include hdim

theorem optimizer_spectral_bound (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (A : Set (Ζa n)) (hA : Ζac mu p A) (k rho : ℝ)
    (hexp : Ζi (profile mu) p k rho) (hk : 0 < k) :
    ∃ (d : ℝ) (z : n → ℝ), 0 < d ∧ z ⬝ᵥ z = 1 ∧
      Ζf mu A *ᵥ z = (-d) • z ∧
      ((Fintype.card n : ℝ) - 2) * k / d ≤ rho := by
  have hn : (2 : ℝ) < Fintype.card n := by
    have h : 2 < Fintype.card n := by simpa using hdim
    exact_mod_cast h
  have hne := OptimizerCompression.Ζkc mu p A hA k rho hexp hk hn hp.1 hp.2
  obtain ⟨d,z,hd,hz,heigen⟩ := Ζkw (Ζf mu A)
    (Integrated.Ζoe _) (Integrated.Ζmw _) hne
  exact ⟨d,z,hd,hz,heigen,Ζkn _ z rho
    (((Fintype.card n : ℝ) - 2) * k) d hd hz heigen
    (optimizer_matrix_bound mu p A hA k rho hexp)⟩

theorem Ζih (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1)
    (A : Set (Ζa n)) (hA : Ζac mu p A) (k rho D : ℝ)
    (hexp : Ζi (profile mu) p k rho) (hk : 0 < k)
    (hRayleigh : ∀ z : n → ℝ, z ⬝ᵥ z = 1 → -D ≤ z ⬝ᵥ (Ζf mu A *ᵥ z)) :
    ((Fintype.card n : ℝ) - 2) * k / D ≤ rho := by
  obtain ⟨d,z,hd,hz,heigen,hbound⟩ := optimizer_spectral_bound mu hdim p hp A hA k rho hexp hk
  have hn : (2 : ℝ) ≤ Fintype.card n := by
    have h : 2 ≤ Fintype.card n := by simpa using hdim.le
    exact_mod_cast h
  exact moment_bound_transfer rho (((Fintype.card n : ℝ) - 2) * k) d D
    (mul_nonneg (sub_nonneg.mpr hn) hk.le) hd
    (Ζhz _ z d D hz heigen hRayleigh) hbound




end ShadowVerification.ProfileVariations

end

section

noncomputable section
open Set MeasureTheory Filter Matrix
open scoped Topology BigOperators
namespace ShadowVerification.ProfileCapInequality
open Spherical Profile ProfileSupport Integrated Paired RightSlopeTaylor
open CapFunctions CapRadius CapModel CapRayleigh

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]

omit [DecidableEq n] in
theorem profile_le_model (hd : 1 < Module.finrank ℝ (EuclideanSpace ℝ n))
    (a : Ζa n) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    profile mu p ≤ model (Fintype.card n - 2) p := by
  have h := CapShadow.profile_le_cap mu hd a (radius (Fintype.card n - 2) p)
    (radius_mem (Fintype.card n - 2) p)
  simpa only [model,finrank_euclideanSpace,Ζjy _ p hp] using h

theorem moment_bound_at_mass (hd : 1 < Module.finrank ℝ (EuclideanSpace ℝ n))
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (A : Set (Ζa n)) (hA : MeasurableSet A)
    (hmass : area mu A = p) (z : n → ℝ) (hz : z ⬝ᵥ z = 1) :
    -bound (Fintype.card n - 2) p ≤ z ⬝ᵥ (Ζf mu A *ᵥ z) :=
  sharp_rayleigh mu hd (radius (Fintype.card n - 2) p) (radius_mem _ p) A hA
    (hmass.trans (Ζjy _ p hp).symm) z hz

theorem optimizer_curvature_bound (hdim : 2 < Module.finrank ℝ (EuclideanSpace ℝ n))
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (A : Set (Ζa n)) (hA : Ζac mu p A)
    (k rho : ℝ) (hexp : Ζi (profile mu) p k rho) (hk : 0 < k) :
    ((Fintype.card n : ℝ) - 2) * k / bound (Fintype.card n - 2) p ≤ rho := by
  apply ProfileVariations.Ζih mu hdim p hp A hA k rho _ hexp hk
  exact moment_bound_at_mass mu (by omega) p ⟨hp.1.le,hp.2.le⟩ A hA.measurable hA.mass

theorem ae_profile_inequality (hdim : 2 < Module.finrank ℝ (EuclideanSpace ℝ n)) :
    ∀ᵐ p : ℝ, p ∈ Ioo (0 : ℝ) 1 →
      deriv (Ζv (profile mu)) p +
        ((Fintype.card n : ℝ) - 2) * Ζv (profile mu) p /
          bound (Fintype.card n - 2) p ≤ 0 := by
  filter_upwards [ProfileRegularity.Ζfg mu hdim,
    ProfileRegularity.ae_optimizer_nonisotropic mu hdim] with p hp ha hpin
  obtain ⟨A,hA⟩ := (ha hpin).1
  have h := optimizer_curvature_bound mu hdim p hpin A hA _ _ (hp hpin).2.2.2 (hp hpin).1
  linarith

theorem Ζpb (hdim : 2 < Module.finrank ℝ (EuclideanSpace ℝ n)) :
    ∀ᵐ p : ℝ, p ∈ Ioo (0 : ℝ) 1 →
      deriv (Ζv (profile mu)) p -
        (deriv (deriv (model (Fintype.card n - 2))) p / deriv (model (Fintype.card n - 2)) p) *
          Ζv (profile mu) p ≤ 0 := by
  filter_upwards [ae_profile_inequality mu hdim] with p hp hpin
  rw [model_ode _ p hpin]
  have hn : 2 ≤ Fintype.card n := by simpa using hdim.le
  rw [Nat.cast_sub hn,Nat.cast_ofNat]
  convert hp hpin using 1
  all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  ring

end ShadowVerification.ProfileCapInequality

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace ShadowVerification.SharpProfile
open Spherical Profile Integrated RightSlopeTaylor CapModel

theorem Ζhf (m : ℕ) : StrictMonoOn (model m) (Icc (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (model_continuous m).continuousOn
  intro p hp
  rw [interior_Icc] at hp
  rw [Ζoa m p hp]
  exact slope_pos m p hp

theorem model_mem (m : ℕ) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : model m p ∈ Icc (0 : ℝ) 1 := by
  constructor
  · simpa only [model_zero] using (Ζhf m).monotoneOn ⟨le_rfl,zero_le_one⟩ hp hp.1
  · simpa only [model_one] using (Ζhf m).monotoneOn hp ⟨zero_le_one,le_rfl⟩ hp.2

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]
  (hdim : 2 < Module.finrank ℝ (EuclideanSpace ℝ n))

include hdim

theorem rightSlope_ratio_antitone :
    AntitoneOn (fun p => Ζv (profile mu) p / CapModel.slope (Fintype.card n - 2) p)
      (Ioo (0 : ℝ) 1) := by
  apply BVLogComparison.ratio_antitone (Ζv (profile mu)) (CapModel.slope (Fintype.card n - 2))
    (fun p => -((Fintype.card n - 2 : ℕ) : ℝ) * CapModel.slope (Fintype.card n - 2) p /
      bound (Fintype.card n - 2) p) 0 1
    (Ζnc (profile mu) 0 1 (ProfileConcavity.concave mu hdim))
    (ProfileRegularity.rightSlope_pos mu hdim) (slope_pos _) (Ζnt _)
  · exact (continuousOn_const.mul (slope_continuousOn _)).div (bound_continuous _).continuousOn
      (fun p hp => (bound_pos _ p hp).ne')
  · filter_upwards [ProfileCapInequality.Ζpb mu hdim] with p hp hpin
    simpa only [(second_hasDeriv _ p hpin).deriv,Ζoa _ p hpin] using hp hpin

theorem model_le_profile (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    model (Fintype.card n - 2) p ≤ profile mu p := by
  by_cases h0 : p = 0
  · rw [h0,model_zero,ProfileConcavity.profile_zero mu]
  by_cases h1 : p = 1
  · rw [h1,model_one,ProfileEndpoints.Ζob mu (by omega)]
  have hpin : p ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hp.1 (Ne.symm h0),lt_of_le_of_ne hp.2 h1⟩
  exact RatioSupport.endpoint_chord (profile mu) (model (Fintype.card n - 2)) (Ζv (profile mu))
    (CapModel.slope (Fintype.card n - 2)) (ProfileRegularity.continuous mu hdim)
    (model_continuous _).continuousOn
    (Ζhy (profile mu) 0 1 (ProfileConcavity.concave mu hdim))
    (model_hasDeriv _) (slope_pos _) (rightSlope_ratio_antitone mu hdim)
    (ProfileConcavity.profile_zero mu) (ProfileEndpoints.Ζob mu (by omega))
    (model_zero _) (model_one _) p hpin (model_mem _ p hp)

theorem profile_eq_model (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    profile mu p = model (Fintype.card n - 2) p := by
  obtain ⟨a,ha⟩ : (Sphere (EuclideanSpace ℝ n)).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  exact le_antisymm (ProfileCapInequality.profile_le_model mu (by omega) ⟨a,ha⟩ p hp)
    (model_le_profile mu hdim p hp)








end ShadowVerification.SharpProfile

end

end

section

noncomputable section
open Set MeasureTheory Matrix
open scoped Topology BigOperators
namespace ShadowVerification.OptimizerRigidity
open Spherical Profile Integrated Paired CapFunctions CapRadius CapModel

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]
  (hdim : 2 < Module.finrank ℝ (EuclideanSpace ℝ n))

include hdim


theorem borel_shadow_bound (A : Set (Ζa n)) (hA : MeasurableSet A)
    (hanti : Antipodal.Ζg A) :
    model (Fintype.card n - 2) (area mu A) ≤ area mu (shadow A) := by
  rw [← SharpProfile.profile_eq_model mu hdim _ ⟨Ζcq mu A,Ζcr mu A⟩]
  exact Ζbk mu A hA hanti


end ShadowVerification.OptimizerRigidity

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.ShadowRegularity
open Spherical Antipodal CompactInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem shadow_mono {A B : Set (Sphere E)} (hAB : A ⊆ B) : shadow A ⊆ shadow B := by
  rintro y ⟨x,hx,hxy⟩
  exact ⟨x,hAB hx,hxy⟩

theorem shadow_iUnion {ι : Type*} (A : ι → Set (Sphere E)) :
    shadow (⋃ i, A i) = ⋃ i, shadow (A i) := by
  ext y
  simp only [shadow,mem_ofPred_eq,mem_iUnion]
  aesop

variable [FiniteDimensional ℝ E]

theorem shadow_compact (A : Set (Sphere E)) (hA : IsCompact A) : IsCompact (shadow A) := by
  let R : Set (Sphere E × Sphere E) := {q | inner ℝ (q.1 : E) (q.2 : E) = 0}
  have hR : IsClosed R := isClosed_eq (by fun_prop) continuous_const
  have he : shadow A = Prod.snd '' ((A ×ˢ univ) ∩ R) := by
    ext y
    constructor
    · rintro ⟨x,hx,hxy⟩
      exact ⟨(x,y),⟨⟨hx,mem_univ _⟩,hxy⟩,rfl⟩
    · rintro ⟨⟨x,z⟩,⟨⟨hx,_⟩,hxy⟩,rfl⟩
      exact ⟨x,hx,hxy⟩
  rw [he]
  exact ((hA.prod isCompact_univ).inter_right hR).image continuous_snd

theorem shadow_sigmaCompact (A : Set (Sphere E)) (hA : IsSigmaCompact A) :
    IsSigmaCompact (shadow A) := by
  obtain ⟨K,hK,rfl⟩ := hA
  rw [shadow_iUnion]
  exact ⟨fun n => shadow (K n),fun n => shadow_compact _ (hK n),rfl⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem symmetrize_sigmaCompact (A : Set (Sphere E)) (hA : IsSigmaCompact A) :
    IsSigmaCompact (symmetrize A) := by
  obtain ⟨K,hK,rfl⟩ := hA
  refine ⟨fun n => symmetrize (K n),fun n => (hK n).union ((hK n).image Ζcb),?_⟩
  simp only [symmetrize,image_iUnion,iUnion_union_distrib]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem antipode_image_eq_preimage (A : Set (Sphere E)) : antipode '' A = antipode ⁻¹' A := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [mem_preimage,Ζu] using hy
  · intro hx
    exact ⟨antipode x,hx,Ζu x⟩

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

def Ζem (A : Set (Sphere E)) : ℝ := (Ζeo (probability mu) A).toReal

theorem innerMeasure_ne_top (A : Set (Sphere E)) : Ζeo (probability mu) A ≠ ∞ :=
  ne_top_of_le_ne_top (measure_ne_top _ _) (Ζlj _ _)

theorem innerArea_mono {A B : Set (Sphere E)} (hAB : A ⊆ B) : Ζem mu A ≤ Ζem mu B :=
  ENNReal.toReal_mono (innerMeasure_ne_top mu B) (innerMeasure_mono _ hAB)

theorem innerArea_le_area (A : Set (Sphere E)) : Ζem mu A ≤ area mu A :=
  ENNReal.toReal_mono (measure_ne_top _ _) (Ζlj _ _)

theorem innerArea_eq_area (A : Set (Sphere E)) (hA : NullMeasurableSet A (probability mu)) :
    Ζem mu A = area mu A := by
  rw [Ζem,innerMeasure_eq _ A hA]
  rfl

theorem Ζnx {B A : Set (Sphere E)} (hB : MeasurableSet B) (hBA : B ⊆ A) :
    area mu B ≤ Ζem mu A := by
  rw [← innerArea_eq_area mu B hB.nullMeasurableSet]
  exact innerArea_mono mu hBA

theorem symmetrize_nullMeasurable (A : Set (Sphere E)) (hA : NullMeasurableSet A (probability mu)) :
    NullMeasurableSet (symmetrize A) (probability mu) := by
  unfold symmetrize
  rw [antipode_image_eq_preimage]
  exact hA.union (hA.preimage (SphericalCaps.Ζhk mu).quasiMeasurePreserving)

theorem exists_antipodal_core (A : Set (Sphere E)) (hA : NullMeasurableSet A (probability mu))
    (hanti : Ζg A) :
    ∃ B : Set (Sphere E), B ⊆ A ∧ IsSigmaCompact B ∧ MeasurableSet B ∧ Ζg B ∧
      B =ᵐ[probability mu] A ∧ MeasurableSet (shadow B) := by
  obtain ⟨C,hCA,hC,hCAe⟩ := Ζkf (probability mu) A hA
  have hsub : symmetrize C ⊆ A := by
    rintro x (hx | ⟨y,hy,rfl⟩)
    · exact hCA hx
    · exact hanti y (hCA hy)
  have hB := symmetrize_sigmaCompact C hC
  refine ⟨symmetrize C,hsub,hB,Ζiy hB,Ζax C,?_,
    Ζiy (shadow_sigmaCompact _ hB)⟩
  filter_upwards [hCAe] with x hx
  exact propext ⟨fun h => hsub h,fun h => subset_symmetrize C (Eq.mp hx.symm h)⟩

end ShadowVerification.ShadowRegularity

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.SharpShadow
open Spherical Antipodal ShadowRegularity CapFunctions CapRadius CapModel

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]
  (hdim : 2 < Module.finrank ℝ (EuclideanSpace ℝ n))

include hdim

theorem shadow_inequality (A : Set (Sphere (EuclideanSpace ℝ n)))
    (hA : NullMeasurableSet A (probability mu)) (hanti : Ζg A) :
    model (Fintype.card n - 2) (area mu A) ≤ Ζem mu (shadow A) := by
  obtain ⟨B,hBA,_,hB,hBanti,hBAe,hsh⟩ := exists_antipodal_core mu A hA hanti
  have hmass : area mu B = area mu A := congrArg ENNReal.toReal (measure_congr hBAe)
  have hlo := OptimizerRigidity.borel_shadow_bound mu hdim B hB hBanti
  rw [hmass] at hlo
  exact hlo.trans (Ζnx mu hsh (shadow_mono hBA))



theorem Ζpc (A : Set (Sphere (EuclideanSpace ℝ n)))
    (hA : NullMeasurableSet A (probability mu)) :
    model (Fintype.card n - 2) (area mu A) ≤ Ζem mu (shadow A) := by
  have hs := shadow_inequality mu hdim (symmetrize A) (symmetrize_nullMeasurable mu A hA)
    (Ζax A)
  rw [Ζjn] at hs
  have hm := (SharpProfile.Ζhf (Fintype.card n - 2)).monotoneOn
    ⟨Ζcq mu A,Ζcr mu A⟩
    ⟨Ζcq mu (symmetrize A),Ζcr mu (symmetrize A)⟩
    (show area mu A ≤ area mu (symmetrize A) from measureReal_mono (subset_symmetrize A))
  exact hm.trans hs


end ShadowVerification.SharpShadow

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.DoubleCap
open Spherical Antipodal ShadowRegularity CapFunctions CapRadius CapModel SphericalCaps

def delta (m : ℕ) : ℝ := Ζar m (Real.pi/4)

theorem Ζbj : Real.pi/4 ∈ Ioo (0 : ℝ) (Real.pi/2) := by
  constructor <;> linarith [Real.pi_pos]

theorem delta_mem (m : ℕ) : delta m ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · have h := Ζcn m ⟨le_rfl,by positivity⟩
      ⟨Ζbj.1.le,Ζbj.2.le⟩ Ζbj.1
    simpa only [Ζgi,delta] using h
  · have h := Ζcn m ⟨Ζbj.1.le,Ζbj.2.le⟩
      ⟨by positivity,le_rfl⟩ Ζbj.2
    simpa only [Ζdx,delta] using h

theorem model_delta (m : ℕ) : model m (delta m) = 1 - delta m := by
  rw [delta,model_mass m _ ⟨Ζbj.1.le,Ζbj.2.le⟩,Ζhr]
  congr 2
  ring

theorem budget_implies_bound (m : ℕ) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hbudget : model m p + p ≤ 1) : p ≤ delta m := by
  by_contra! h
  have hm := SharpProfile.Ζhf m ⟨(delta_mem m).1.le,(delta_mem m).2.le⟩ hp h
  rw [model_delta] at hm
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]



variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]

theorem avoiding_inner_budget (A B : Set (Sphere E))
    (hB : NullMeasurableSet B (probability mu)) (hAB : Avoids A B) :
    Ζem mu (shadow A) + area mu B ≤ 1 := by
  have hsub : shadow A ⊆ Bᶜ := by
    rintro y ⟨x,hx,hxy⟩ hy
    exact hAB x hx y hy hxy
  have h : Ζem mu (shadow A) ≤ area mu Bᶜ :=
    (innerArea_le_area mu _).trans (measureReal_mono hsub)
  have hc : area mu Bᶜ = 1 - area mu B := probReal_compl_eq_one_sub₀ hB
  rw [hc] at h
  linarith

theorem open_caps_mass (hd : 1 < Module.finrank ℝ E) (a : Sphere E) :
    area mu (cap a (Real.pi/4)) = delta (Module.finrank ℝ E - 2) :=
  cap_area mu hd a _ ⟨Ζbj.1.le,Ζbj.2.le⟩

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]

theorem double_cap_bound (nu : Measure (EuclideanSpace ℝ n)) [nu.IsAddHaarMeasure]
    (hdim : 2 < Module.finrank ℝ (EuclideanSpace ℝ n))
    (A : Set (Sphere (EuclideanSpace ℝ n))) (hA : NullMeasurableSet A (probability nu))
    (hind : Avoids A A) : area nu A ≤ delta (Fintype.card n - 2) := by
  apply budget_implies_bound _ _ ⟨Ζcq nu A,Ζcr nu A⟩
  have hlo := SharpShadow.Ζpc nu hdim A hA
  have hhi := avoiding_inner_budget nu A A hA hind
  linarith



end ShadowVerification.DoubleCap

end

end

section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Topology ENNReal
namespace ShadowVerification.ProjectiveQuotient
open Spherical Antipodal ShadowRegularity CompactInner

variable {E : Type*} [NormedAddCommGroup E]

def Ζli (E : Type*) [NormedAddCommGroup E] : Setoid (Sphere E) where
  r x y := x = y ∨ x = antipode y
  iseqv := by
    constructor
    · intro x; exact Or.inl rfl
    · intro x y h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by rw [h,Ζu])
    · intro x y z hxy hyz
      rcases hxy with rfl | hxy
      · exact hyz
      rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inl (by rw [hxy,hyz,Ζu])

abbrev Space (E : Type*) [NormedAddCommGroup E] := Quotient (Ζli E)

def project (x : Sphere E) : Space E := Quotient.mk _ x

theorem Ζny (x y : Sphere E) : project x = project y ↔ x = y ∨ x = antipode y :=
  Quotient.eq

theorem project_antipode (x : Sphere E) : project (antipode x) = project x :=
  (Ζny _ _).mpr (Or.inr rfl)

theorem project_surjective : Function.Surjective (project (E := E)) := Quotient.mk_surjective

theorem Ζpd : Continuous (project (E := E)) := continuous_quotient_mk'

theorem project_preimage_image (A : Set (Sphere E)) : project ⁻¹' (project '' A) = symmetrize A := by
  ext x
  constructor
  · rintro ⟨y,hy,heq⟩
    rcases (Ζny y x).mp heq with rfl | heq
    · exact Or.inl hy
    · exact Or.inr ⟨y,hy,by rw [heq,Ζu]⟩
  · rintro (hx | ⟨y,hy,rfl⟩)
    · exact ⟨x,hx,rfl⟩
    · exact ⟨y,hy,(project_antipode y).symm⟩

theorem project_isOpenMap : IsOpenMap (project (E := E)) := by
  intro U hU
  apply isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage.mp
  change IsOpen (project ⁻¹' (project '' U))
  rw [project_preimage_image]
  exact hU.union (Ζdt.isOpenMap _ hU)

theorem project_openQuotient : IsOpenQuotientMap (project (E := E)) := by
  exact ⟨project_surjective,Ζpd,project_isOpenMap⟩

instance spaceT2 : T2Space (Space E) := by
  apply (t2Space_iff_of_isOpenQuotientMap project_openQuotient).mpr
  have he : {q : Sphere E × Sphere E | project q.1 = project q.2} =
      {q | q.1 = q.2} ∪ {q | q.1 = antipode q.2} := by
    ext q
    exact Ζny _ _
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (Ζcb.comp continuous_snd))

instance spaceMeasurable : MeasurableSpace (Space E) := borel (Space E)
instance spaceBorel : BorelSpace (Space E) := ⟨rfl⟩


variable [InnerProductSpace ℝ E]





variable [MeasurableSpace E] [BorelSpace E] (mu : Measure E)

def volume : Measure (Space E) := (probability mu).map project





variable [FiniteDimensional ℝ E]



instance volumeProbability [Nontrivial E] [mu.IsAddHaarMeasure] : IsProbabilityMeasure (volume mu) :=
  Measure.isProbabilityMeasure_map Ζpd.measurable.aemeasurable

end ShadowVerification.ProjectiveQuotient

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.CapExtremizers
open Spherical Antipodal ShadowRegularity CapFunctions CapRadius CapModel SphericalCaps DoubleCap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]





variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]




variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]











end ShadowVerification.CapExtremizers

end

end

section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace ShadowVerification.ProjectiveShadow
open Spherical Antipodal CompactInner ShadowRegularity ProjectiveQuotient
open CapFunctions CapRadius CapModel CapExtremizers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]



variable [FiniteDimensional ℝ E]


variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (mu : Measure E) [mu.IsAddHaarMeasure]



variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]




end ShadowVerification.ProjectiveShadow

end

end

section

noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal
namespace LeanShadow.Comparator

universe u

variable {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
  [MeasurableSpace (EuclideanSpace ℝ n)] [BorelSpace (EuclideanSpace ℝ n)]
  (mu : Measure (EuclideanSpace ℝ n)) [mu.IsAddHaarMeasure]
  (hdim : 2 < Module.finrank ℝ (EuclideanSpace ℝ n))

include hdim
















end LeanShadow.Comparator

end

end

namespace OMA.DCapBridge

open MeasureTheory ShadowVerification

theorem Ζke (n : ℕ)
    (A D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (h : Spherical.area (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) A ≤
      Spherical.area (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) D) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere A ≤
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere D := by
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere Set.univ ≠ 0 := by
    intro h0
    exact (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere_ne_zero
      (Measure.measure_univ_eq_zero.mp h0)
  have hnt : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere Set.univ ≠ ⊤ :=
    measure_ne_top _ _
  unfold Spherical.area Measure.real at h
  rw [ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)] at h
  unfold Spherical.probability at h
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.mpr hnt) (ENNReal.inv_ne_top.mpr hne)).mp h

/-- The unit vector `e₀`. -/
noncomputable def e0 (n : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

theorem cap_eq (n : ℕ) :
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
        1 / Real.sqrt 2 < |(x : EuclideanSpace ℝ (Fin (n + 1))) 0|} =
      SphericalCaps.cap (e0 n) (Real.pi / 4) := by
  ext x
  simp only [SphericalCaps.cap, Set.mem_setOf_eq, Real.cos_pi_div_four, e0]
  rw [EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  have h2 : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    rw [Real.mul_self_sqrt (by norm_num)]
    ring
  rw [h2]

theorem quarter_mem : Real.pi / 4 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  constructor <;> linarith [Real.pi_pos]

theorem dim_two_bound (A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hA : MeasurableSet A)
    (hind : ∀ x ∈ A, ∀ y ∈ A, inner ℝ (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) ≠ 0) :
    Spherical.area (volume : Measure (EuclideanSpace ℝ (Fin 2))) A ≤ 1 / 2 := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  let R : OrthogonalHaar.Group (EuclideanSpace ℝ (Fin 2)) :=
    Unitary.linearIsometryEquiv.symm o.rightAngleRotation
  have hR : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((OrthogonalHaar.rotate R x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
        EuclideanSpace ℝ (Fin 2)) = o.rightAngleRotation (x : EuclideanSpace ℝ (Fin 2)) := by
    intro x
    rfl
  have hmp := SphericalRotation.Ζae (volume : Measure (EuclideanSpace ℝ (Fin 2))) R
  have hdisj : Disjoint A (OrthogonalHaar.rotate R ⁻¹' A) := by
    rw [Set.disjoint_left]
    intro x hx hxR
    apply hind x hx _ hxR
    rw [hR, real_inner_comm]
    exact o.inner_rightAngleRotation_self _
  set P := Spherical.probability (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  have hpre : P (OrthogonalHaar.rotate R ⁻¹' A) = P A := hmp.measure_preimage hA.nullMeasurableSet
  have hunion : P (A ∪ OrthogonalHaar.rotate R ⁻¹' A) = P A + P A := by
    rw [measure_union hdisj (hmp.measurable hA), hpre]
  have hle : P A + P A ≤ 1 := by
    rw [← hunion]; exact prob_le_one
  have hfin : P A ≠ ⊤ := measure_ne_top _ _
  unfold Spherical.area Measure.real
  have h2 : 2 * (P A).toReal ≤ 1 := by
    have := ENNReal.toReal_mono (by norm_num) hle
    rw [ENNReal.toReal_add hfin hfin] at this
    simpa [two_mul] using this
  linarith

theorem capMass_zero_quarter : CapFunctions.Ζar 0 (Real.pi / 4) = 1 / 2 := by
  unfold CapFunctions.Ζar CapFunctions.normalizer CapFunctions.Ζz
  simp only [pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  field_simp
  ring

end OMA.DCapBridge

theorem OMA.solution : type_of% @OMA.S_opg_the_double_cap_conjecture.main := by
  intro n A hA hind
  rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | hn
  · apply MeasureTheory.measure_mono
    intro x _
    show 1 / Real.sqrt 2 < |(x : EuclideanSpace ℝ (Fin (0 + 1))) 0|
    have hx : ‖(x : EuclideanSpace ℝ (Fin (0 + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs] at hx
    rw [hx, div_lt_one (by positivity)]
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact this
  · apply OMA.DCapBridge.Ζke
    rw [OMA.DCapBridge.cap_eq, ShadowVerification.SphericalCaps.cap_area _ (by simp) _ _
      OMA.DCapBridge.quarter_mem]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    rw [OMA.DCapBridge.capMass_zero_quarter]
    exact OMA.DCapBridge.dim_two_bound A hA hind
  · apply OMA.DCapBridge.Ζke
    rw [OMA.DCapBridge.cap_eq, ShadowVerification.DoubleCap.open_caps_mass _ (by simp; omega)]
    have h := ShadowVerification.DoubleCap.double_cap_bound
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (n + 1)))) (by simp; omega) A
      hA.nullMeasurableSet hind
    simpa [finrank_euclideanSpace] using h
