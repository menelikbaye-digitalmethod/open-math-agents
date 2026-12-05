import OMAReductions.R_mo_245516_R1
import Mathlib

namespace FiniteCoordinates

open Module

private theorem norm_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

private theorem boundedCoordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    ∃ w : ι → E, (∀ i, ‖w i‖ = 1) ∧
      ∀ i, ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧
        ∀ j, f (w j) = if i = j then 1 else 0 := by
  classical
  let K : Set (ι → E) := Set.pi Set.univ (fun _ => Metric.closedBall 0 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  let u := b.isUnitSMul (w := fun i => ‖b i‖⁻¹)
    (fun i => isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (b.ne_zero i))))
  have hu : (u : ι → E) ∈ K := by
    intro i _
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [show u i = ‖b i‖⁻¹ • b i from Basis.isUnitSMul_apply _ i]
    exact (norm_inv_smul (b.ne_zero i)).le
  have hcont : Continuous (fun w : ι → E => |b.det w|) := by
    have hmat : Continuous (fun w : ι → E => b.toMatrix w) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous (fun w : ι → E => b.coord i (w j))
      exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
    simp only [Basis.det_apply]
    exact hmat.matrix_det.abs
  obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn ⟨u, hu⟩ hcont.continuousOn
  have hpos : 0 < |b.det w| :=
    (abs_pos.mpr (b.isUnit_det u).ne_zero).trans_le (hmax hu)
  obtain ⟨hind, hspan⟩ := (b.is_basis_iff_det).mpr
    (isUnit_iff_ne_zero.mpr (abs_pos.mp hpos))
  let c := Basis.mk hind hspan.ge
  have hc (j : ι) : c j = w j := by simp [c]
  let f (i : ι) : E →L[ℝ] ℝ :=
    ⟨c.coord i, (c.coord i).continuous_of_finiteDimensional⟩
  have hcoeff (i j : ι) : f i (w j) = if i = j then 1 else 0 := by
    change c.coord i (w j) = _
    rw [← hc j]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  have hunit (i : ι) (z : E) (hz : ‖z‖ ≤ 1) : ‖f i z‖ ≤ 1 := by
    have hzK : Function.update w i z ∈ K := by
      intro j hj
      by_cases h : j = i
      · subst j
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      · simpa [Function.update_of_ne h] using hw j hj
    have hbound := hmax hzK
    have he := DFunLike.congr_fun (b.det_smul_mk_coord_eq_det_update hind hspan.ge i) z
    change b.det w * f i z = b.det (Function.update w i z) at he
    change |b.det (Function.update w i z)| ≤ |b.det w| at hbound
    rw [← he, abs_mul] at hbound
    rw [Real.norm_eq_abs]
    exact (mul_le_mul_iff_right₀ hpos).mp (by simpa [mul_comm] using hbound)
  have hf (i : ι) : ‖f i‖ ≤ 1 := by
    apply (f i).opNorm_le_bound zero_le_one
    intro z
    by_cases hz : z = 0
    · simp [hz]
    let u : E := ‖z‖⁻¹ • z
    have hu : ‖u‖ ≤ 1 := (norm_inv_smul hz).le
    have heq : ‖z‖ • u = z := by simp [u, smul_smul, norm_ne_zero_iff.mpr hz]
    calc
      ‖f i z‖ = ‖f i (‖z‖ • u)‖ := congrArg (fun x => ‖f i x‖) heq.symm
      _ = ‖z‖ * ‖f i u‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
      _ ≤ 1 * ‖z‖ := by
        simpa using mul_le_mul_of_nonneg_left (hunit i u hu) (norm_nonneg z)
  refine ⟨w, ?_, fun i => ⟨f i, hf i, hcoeff i⟩⟩
  intro i
  apply le_antisymm
  · simpa [Metric.mem_closedBall, dist_zero_right] using hw i (Set.mem_univ i)
  · have h := (f i).le_opNorm (w i)
    rw [hcoeff i i, if_pos rfl, norm_one] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right (hf i) (norm_nonneg (w i)))

theorem finiteSystem (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ¬ FiniteDimensional ℝ X) (s : Finset ℕ) :
    ∃ y : ℕ → X, (∀ j ∈ s, ‖y j‖ = 1) ∧
      ∀ i ∈ s, ∃ f : X →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧
        ∀ j ∈ s, f (y j) = if i = j then 1 else 0 := by
  classical
  have hr : Cardinal.aleph0 ≤ Module.rank ℝ X := le_of_not_gt (fun h =>
    hX (Module.rank_lt_aleph0_iff.mp h))
  have hn : (Fintype.card ↥s : Cardinal) ≤ Module.rank ℝ X :=
    Cardinal.natCast_lt_aleph0.le.trans hr
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hn
  let e := Fintype.equivFin ↥s
  let z : ↥s → X := v ∘ e
  have hz : LinearIndependent ℝ z := hv.comp _ e.injective
  let P := Submodule.span ℝ (Set.range z)
  let b : Basis ↥s ℝ P := Basis.span hz
  have : FiniteDimensional ℝ P := Module.Finite.of_basis b
  obtain ⟨w, hw, hf⟩ := boundedCoordinates b
  let y (j : ℕ) : X := if hj : j ∈ s then (w ⟨j, hj⟩ : X) else 0
  refine ⟨y, fun j hj => ?_, fun i hi => ?_⟩
  · simpa [y, hj] using hw ⟨j, hj⟩
  · obtain ⟨f, hnorm, he⟩ := hf ⟨i, hi⟩
    obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq P f
    refine ⟨g, hgn.trans_le hnorm, fun j hj => ?_⟩
    rw [show y j = ((w ⟨j, hj⟩ : P) : X) by simp [y, hj], hg, he]
    simp only [Subtype.mk.injEq]

end FiniteCoordinates

theorem OMA.solution : OMA.R_mo_245516_R1.H1 := by
  intro X _ _ _ _ hx s
  exact FiniteCoordinates.finiteSystem X hx s