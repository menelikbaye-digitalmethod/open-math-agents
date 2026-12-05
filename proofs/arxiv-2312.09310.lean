import OMAStatements.S_arxiv_2312_09310

open OMA.S_arxiv_2312_09310 Filter
open scoped Topology

private noncomputable def H (_ x p : ℝ) := x * p

private lemma runExp (c : ℝ) : Run H (fun _ _ => (0 : ℝ)) 1 (fun t => c * Real.exp t) (fun _ => (0 : ℝ)) := by
  intro t _
  have hg : gradient (H t (c * Real.exp t)) 0 = c * Real.exp t := by
    rw [gradient_eq_deriv']
    exact (((hasDerivAt_id (0 : ℝ)).const_mul (c * Real.exp t)).deriv).trans (mul_one _)
  change HasDerivAt _ (gradient (H t (c * Real.exp t)) 0) t ∧ _
  rw [hg]
  refine ⟨(Real.hasDerivAt_exp t).const_mul c, 0, by simpa using hasDerivAt_const t (0 : ℝ), fun φ => ?_⟩
  simp [fderiv_const_apply]
  nlinarith [sq_nonneg ‖φ‖]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_09310.main) := by
  intro h
  obtain ⟨b, hb, hs⟩ := h ℝ ℝ ℝ (fun _ x _ => x) (fun _ _ _ => 0) H (fun _ _ => 0) 1 zero_le_one
    (fun _ x p => ⟨⟨0, by simp [H]⟩, by rintro _ ⟨_, rfl⟩; simp [H]⟩)
    (fun _ => by unfold H; fun_prop)
    (fun l => by simpa [map_zero] using (Neuron.const (0 : ℝ) : Neuron (fun (_ _ : ℝ) => (0 : ℝ))))
    0 0 (by simpa using runExp 0) 1 one_pos
  have hc : 0 < b / 2 := half_pos hb
  obtain ⟨t, ht1, ht0⟩ := (((Real.tendsto_exp_atTop.const_mul_atTop hc).eventually_ge_atTop 1).and (eventually_ge_atTop (0 : ℝ))).exists
  have hl := hs _ _ (runExp (b / 2)) (by simp [Real.norm_eq_abs, abs_of_pos hb]; linarith) rfl t ht0
  simp [sub_zero, Real.norm_eq_abs, abs_of_pos hb, abs_of_pos (Real.exp_pos t)] at hl
  linarith
