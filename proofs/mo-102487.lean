import OMAStatements.S_mo_102487

open Filter Topology OMA.S_mo_102487

private theorem convolution_iff_zero :
    ∀ {G : Type*} [AddCommGroup G] [Infinite G] {n : ℕ}
        (a b : Fin n → G → ℂ), SquareSummable a → SquareSummable b →
      ((∃ f : G → ℂ, ∀ x y, kernel a b x y = f (x - y)) ↔
        ∀ x y, kernel a b x y = 0) := by
  intro G _ _ n a b ha hb
  have tend (v : G → ℂ) (hv : Summable fun x => ‖v x‖ ^ 2) :
      Tendsto v cofinite (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hv.tendsto_cofinite_zero
  constructor
  · rintro ⟨f, hf⟩ x y
    have hlim : Tendsto (fun t : G => kernel a b (x + t) (y + t)) cofinite (𝓝 0) := by
      unfold kernel
      have hlim := tendsto_finsetSum Finset.univ (fun i _ =>
        ((tend (a i) (ha i)).comp (add_right_injective x).tendsto_cofinite).mul
          ((tend (b i) (hb i)).comp (add_right_injective y).tendsto_cofinite))
      simpa [Function.comp_def] using hlim
    simp_rw [hf, add_sub_add_right_eq_sub] at hlim
    rw [hf]
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  · exact fun h => ⟨0, fun x y => h x y⟩

theorem OMA.solution : type_of% @OMA.S_mo_102487.main := by
  refine ⟨@convolution_iff_zero, ?_⟩
  let a : Fin 1 → ℤ → ℂ := fun _ x => if x = 0 then 1 else 0
  have ha : SquareSummable a := by
    intro i
    simpa [a, apply_ite] using (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine ⟨a, ha, fun h => ?_⟩
  have hz := (convolution_iff_zero a a ha ha).mp h 0 0
  simp [kernel, a] at hz
