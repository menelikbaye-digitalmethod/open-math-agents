import OMAStatements.S_mo_480717

/- References:
John Griesmer, Hartman uniform distribution of means (2024), background (i)–(ii), https://mathoverflow.net/questions/480717
-/

-- Problem: mo-480717 (statement written in this run, statements/mo-480717.lean)
-- Credit: @julianibarz

open Filter MeasureTheory OMA.S_mo_480717

theorem OMA.solution : type_of% @OMA.S_mo_480717.main := by
  intro G _ g
  let : TopologicalSpace (G →* Circle) := charTopSpace G
  let : MeasurableSpace (G →* Circle) := charMeasSpace G
  change (∀ χ : G →* Circle, χ ≠ 1 → _) ↔
    (∀ (σ : Measure (G →* Circle)) [IsFiniteMeasure σ], _)
  let eval : (G →* Circle) → G → ℂ := fun χ x => χ x
  have heval : Continuous eval := continuous_induced_dom
  have hev (x : G) : Continuous (fun χ : G →* Circle => (χ x : ℂ)) :=
    (continuous_apply x).comp heval
  have hinj : Function.Injective eval := by
    intro χ ψ h
    ext x
    exact congrFun h x
  let : T2Space (G →* Circle) := T2Space.of_injective_continuous hinj heval
  let : BorelSpace (G →* Circle) := ⟨rfl⟩
  constructor
  · intro h σ _
    let F (N : ℕ) (χ : G →* Circle) : ℂ :=
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (χ (g n) : ℂ)
    let f : (G →* Circle) → ℂ := ({1} : Set (G →* Circle)).indicator (fun _ => 1)
    have hcont (N : ℕ) : Continuous (F N) :=
      continuous_const.mul (continuous_finsetSum _ fun n _ => hev (g n))
    have hbound (N : ℕ) (χ : G →* Circle) : ‖F N χ‖ ≤ 1 := by
      have hsum : ‖∑ n ∈ Finset.range N, (χ (g n) : ℂ)‖ ≤ (N : ℝ) := by
        calc
          _ ≤ ∑ n ∈ Finset.range N, ‖(χ (g n) : ℂ)‖ := norm_sum_le _ _
          _ = _ := by
            simp only [Circle.norm_coe, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      change ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (χ (g n) : ℂ)‖ ≤ 1
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      by_cases hN : N = 0
      · simp [hN]
      · calc
          _ ≤ (N : ℝ)⁻¹ * N := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 := inv_mul_cancel₀ (by exact_mod_cast hN)
    have hlim (χ : G →* Circle) : Tendsto (fun N => F N χ) atTop (nhds (f χ)) := by
      by_cases hχ : χ = 1
      · subst χ
        have hF : (fun N => F N (1 : G →* Circle)) =ᶠ[atTop] fun _ => (1 : ℂ) := by
          filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
          have hNZ : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
          simp [F, hNZ, MonoidHom.one_apply, Circle.coe_one]
        simpa [f] using tendsto_const_nhds.congr' hF.symm
      · simpa [F, f, hχ] using h χ hχ
    have hInt :
        Tendsto (fun N => ∫ χ, F N χ ∂σ) atTop (nhds (∫ χ, f χ ∂σ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun N => (hcont N).aestronglyMeasurable) (integrable_const 1)
        (fun N => Eventually.of_forall (hbound N)) (Eventually.of_forall hlim)
    have hMass : (∫ χ, f χ ∂σ) = ((σ {1}).toReal : ℂ) := by
      dsimp only [f]
      rw [integral_indicator (MeasurableSet.singleton _), integral_const]
      simp [measureReal_def, Complex.real_smul]
    have hAverage (N : ℕ) : (∫ χ, F N χ ∂σ) =
        ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, ∫ χ : G →* Circle, (χ (g n) : ℂ) ∂σ := by
      dsimp only [F]
      rw [integral_const_mul, integral_finsetSum]
      intro n _
      exact Integrable.of_bound (hev (g n)).aestronglyMeasurable 1
        (Eventually.of_forall fun χ => (Circle.norm_coe (χ (g n))).le)
    simpa only [hMass, hAverage] using hInt
  · intro h χ hχ
    have hMeasure := h (Measure.dirac χ)
    simpa [integral_dirac, Measure.dirac_apply, hχ] using hMeasure
