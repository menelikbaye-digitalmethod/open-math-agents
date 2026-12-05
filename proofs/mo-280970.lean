import OMAStatements.S_mo_280970

open OMA.S_mo_280970
open Real MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_280970.main := by
  intro ν k hν
  let e := ν/2-1-(k:ℝ)
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  have region : ∀ᵐ u ∂μ, u ∈ Set.Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have eq : IntegrableOn (fun u : ℝ => u^e) (Set.Ioo 0 1) ↔ 2*(k:ℝ)<ν := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)]
    dsimp [e]
    constructor <;> intro h <;> linarith
  rw [← eq]
  change Integrable (fun u : ℝ => u^e * exp (-u/2)) μ ↔ Integrable (fun u : ℝ => u^e) μ
  constructor
  · intro h
    have hh := h.mul_bdd (g := fun u : ℝ => exp (u/2)) (c := exp 1) (by fun_prop)
      (region.mono fun u hu => by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr (by linarith [hu.2]))
    apply hh.congr
    filter_upwards with u
    rw [mul_assoc, ← exp_add, show -u/2 + u/2 = 0 by ring, exp_zero, mul_one]
  · intro h
    exact h.mul_bdd (c := 1) (by fun_prop)
      (region.mono fun u hu => by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]; exact exp_le_one_iff.mpr (by linarith [hu.1]))
