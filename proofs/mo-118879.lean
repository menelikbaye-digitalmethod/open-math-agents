import OMAStatements.S_mo_118879

open OMA.S_mo_118879 Set Real Filter Topology

private theorem no_solution (u : ℝ → ℝ) :
    ¬ IsDirichletSolution (Ioo (-4 : ℝ) 4) (fun _ s => exp s) u := by
  rintro ⟨hc, hb, htest⟩
  have hends : (-4 : ℝ) < 4 := by norm_num
  rw [closure_Ioo hends.ne] at hc
  rw [frontier_Ioo hends] at hb
  let score := fun x => exp (-u x) - x^2 / 9
  have hscore : ContinuousOn score (Icc (-4:ℝ) 4) := by
    dsimp [score]
    exact (Real.continuous_exp.comp_continuousOn hc.neg).sub (by fun_prop)
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hends.le) hscore
  let m := score x
  have hm : 0 < m := by
    have h := hmax (show (0:ℝ) ∈ Icc (-4:ℝ) 4 by constructor <;> norm_num)
    change score 0 ≤ m at h
    simpa [score] using (lt_of_lt_of_le (by simpa [score] using exp_pos (-u 0)) h)
  have hxI : x ∈ Ioo (-4:ℝ) 4 := by
    rcases hx with ⟨hl,hr⟩
    constructor
    · refine lt_of_le_of_ne hl ?_
      rintro rfl
      have hz := hb (-4) (by simp)
      dsimp [m,score] at hm
      rw [hz] at hm
      norm_num at hm
    · refine lt_of_le_of_ne hr ?_
      rintro rfl
      have hz := hb 4 (by simp)
      dsimp [m,score] at hm
      rw [hz] at hm
      norm_num at hm
  let P := fun y : ℝ => m + y^2/9
  have hP (y : ℝ) : 0 < P y := by dsimp [P]; positivity
  have hcontact : P x = exp (-u x) := by dsimp [P,m,score]; ring
  let φ := fun y => -log (P y)
  have heq : φ x = u x := by simp [φ, hcontact]
  have htestreg : ContDiffAt ℝ 1 φ x := by
    dsimp [φ,P]
    fun_prop (disch := exact (hP x).ne')
  have hloc : IsLocalMin (fun y => u y - φ y) x := by
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
    have hle := hmax (show y ∈ Icc (-4:ℝ) 4 from ⟨hy.1.le,hy.2.le⟩)
    change score y ≤ m at hle
    have hexp : exp (-u y) ≤ P y := by dsimp [score] at hle; dsimp [P]; linarith
    have hl := log_le_log (exp_pos _) hexp
    rw [log_exp] at hl
    change u x - φ x ≤ u y - φ y
    rw [heq]
    dsimp [φ]; linarith
  have hs := (htest x hxI φ htestreg).2 hloc
  have hp' : HasDerivAt P (2*x/9) x := by
    dsimp [P]
    have hd : HasDerivAt (fun y : ℝ => y^2/9) (2*x/9) x := by
      simpa using (((hasDerivAt_id x).pow 2).div_const 9)
    exact hd.const_add m
  have hφ' := (hp'.log (hP x).ne').neg
  rw [← norm_deriv_eq_norm_fderiv] at hs
  change exp (u x) ≤ |deriv φ x| at hs
  rw [show deriv φ x = -((2*x/9) / P x) from hφ'.deriv, abs_neg, abs_div, abs_of_pos (hP x)] at hs
  have hp := (le_div_iff₀ (hP x)).mp hs
  rw [hcontact, ← exp_add, add_neg_cancel, exp_zero] at hp
  have habs : |2*x/9| < 1 := abs_lt.mpr ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118879.main) := by
  intro h
  obtain ⟨u,hu,_⟩ := h ℝ (Ioo (-4:ℝ) 4) isOpen_Ioo (Metric.isBounded_Ioo _ _)
    (isConnected_Ioo (by norm_num)) (fun _ s => exp s)
    (fun _ _ s => (exp_pos s).le) (fun _ _ => exp_strictMono)
  exact no_solution u hu
