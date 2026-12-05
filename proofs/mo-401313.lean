import OMAStatements.S_mo_401313
import Mathlib
open OMA.S_mo_401313 MeasureTheory Filter
private theorem noMass {n : ℕ} (a b : ℂ) (u v : U n) (t : ℝ) (ht : t < ‖a‖ - ‖b‖) : fraction a b u v t = 0 := by
  classical
  let A := a • u.toLinearEquiv.toLinearMap + b • v.toLinearEquiv.toLinearMap
  have hempty : A.charpoly.roots.filter (fun z => ‖z‖ < t) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro z hz hzt
    obtain ⟨x, hx, hx0⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly A z).mpr ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz)).exists_hasEigenvector
    have he := Module.End.mem_eigenspace_iff.mp hx
    change a • u x + b • v x = z • x at he
    have eq : a • u x = z • x - b • v x := eq_sub_of_add_eq he
    have h := norm_sub_le (z • x) (b • v x)
    rw [← eq, norm_smul, norm_smul, norm_smul, u.norm_map, v.norm_map] at h
    have hpos := norm_pos_iff.mpr hx0
    nlinarith [mul_pos (show 0 < ‖a‖ - ‖b‖ - ‖z‖ by linarith) hpos]
  unfold fraction
  change ((A.charpoly.roots.filter _).card : ℝ) / _ = 0
  rw [hempty]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_401313.main := by
  intro Ω m μ hp a b hb hab t ht hgap u v
  let q := t^2 / (‖a‖^2 + ‖b‖^2)
  have hq : 0 < q := by
    dsimp [q]
    have h := norm_pos_iff.mpr hb
    positivity
  change ¬ Tendsto (fun n => μ {ω | q / 2 < |fraction a b (u n ω) (v n ω) t - q|}) atTop (nhds 0)
  have hset (n : ℕ) : {ω | q / 2 < |fraction a b (u n ω) (v n ω) t - q|} = Set.univ := by
    ext ω
    simp [noMass a b _ _ t hgap, abs_of_pos hq, show q / 2 < q by linarith]
  simp only [hset, measure_univ]
  intro h
  have he : (1 : ENNReal) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  exact one_ne_zero he
