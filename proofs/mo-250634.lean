import OMAStatements.S_mo_250634

open OMA.S_mo_250634 Real MeasureTheory Filter Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250634.main) := by
  intro h
  let f (t : ℝ) := cos (2*π*t)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have per : Function.Periodic f 1 := by
    intro t; dsimp [f]; rw [mul_add,mul_one,cos_add_two_pi]
  let I := ∫ t in (0:ℝ)..1, f t
  have same (x : ℝ) : f x = I := by
    obtain ⟨b,hb,H⟩ := h f hf per x
    have lower (N : ℕ) (hN : 0<N) : |f x-I| ≤ b N := by
      let g (θ : ℝ) := |rotationAverage f N θ x - I|
      have cg : Continuous g := by dsimp [g,rotationAverage]; fun_prop
      have ae : (fun θ => max (g θ) (b N)) =ᵐ[volume.restrict (Icc 0 1)] fun _ => b N :=
        (H N hN).mono fun θ hθ => max_eq_right hθ
      have eq := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0:ℝ)≠1) ae
        ((cg.max continuous_const).continuousOn) continuousOn_const (x := (0:ℝ)) (by simp)
      have hh := max_eq_right_iff.mp eq
      simpa [g,rotationAverage,hN.ne',show (N:ℝ)≠0 by positivity] using hh
    have e : |f x-I| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hb
      (eventually_atTop.mpr ⟨1,fun n hn => lower n (by omega)⟩)
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm e (abs_nonneg _)))
  have eq := (same 0).trans (same (1/2)).symm
  norm_num [f,show 2*π*(1/2)=π by ring] at eq
