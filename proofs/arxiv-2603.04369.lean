import OMAStatements.S_arxiv_2603_04369

open OMA.S_arxiv_2603_04369 MeasureTheory Set
open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2603_04369.main) := by
  intro theoremOne
  let w (x : Fin 2 → ℝ) := Real.exp (Real.cos (2 * x 1))
  let Z := ∫ x in cube 2, w x
  let f (x : Fin 2 → ℝ) := w x / Z
  have hc : Continuous w := by dsimp [w]; fun_prop
  have hi : IntegrableOn w (cube 2) := hc.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)
  have hm : 0 < volume (cube 2) := by
    let U : Set (Fin 2 → ℝ) := univ.pi (fun _ => Ioo (-Real.pi) Real.pi)
    have ho : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    have hn : U.Nonempty := ⟨0, fun _ _ => ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩⟩
    exact lt_of_lt_of_le (ho.measure_pos volume hn)
      (measure_mono fun x hx i hi' => Ioo_subset_Icc_self (hx i hi'))
  have hz : 0 < Z := by
    have hs : Function.support w = univ := Set.eq_univ_of_forall fun x => (Real.exp_pos _).ne'
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le) hi).2
    change 0 < volume (Function.support w ∩ cube 2)
    simpa [hs] using hm
  have hper (x : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
      f (fun i => x i + k i * (2 * Real.pi)) = f x := by
    dsimp [f, w]
    rw [show 2 * (x 1 + (k 1 : ℝ) * (2 * Real.pi)) =
      2 * x 1 + ((2 * k 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hsym (x : Fin 2 → ℝ) : f (-x) = f x := by simp [f,w]
  have hd : Differentiable ℝ f := by dsimp [f,w]; fun_prop
  have hp : ∀ᵐ x ∂volume.restrict (cube 2), 0 < f x :=
    Filter.Eventually.of_forall fun x => div_pos (Real.exp_pos _) hz
  have hn : (∫ x in cube 2, f x) = 1 := by
    simpa only [f, integral_div] using div_self hz.ne'
  have hrow (x : Fin 2 → ℝ) : score f x (.inl 0) = 0 := by
    simp [score,f,w]
  have hdet : (fisher f).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (.inl 0)
    intro j
    simp [fisher, hrow]
  obtain ⟨a, g, ha, h⟩ := (theoremOne 2 (by decide) f hper hsym hd hp hn).mp hdet
  let t := (Real.pi / 2) / a 1
  have ht : t * a 1 = Real.pi / 2 := div_mul_cancel₀ _ (ha 1)
  have he (x : Fin 2 → ℝ) :
      Real.cos (2 * (x 1 + t * a 1)) + (∑ i, g i * Real.cos (x i + t * a i)) =
      Real.cos (2 * x 1) + (∑ i, g i * Real.cos (x i)) := by
    have e := h x t
    simp only [tilted,f,w,div_mul_eq_mul_div, ← Real.exp_add] at e
    exact Real.exp_injective ((div_left_inj' hz.ne').mp e)
  have h₀ := he 0
  have hπ := he (fun _ => Real.pi)
  simp [Fin.sum_univ_two, ht, Real.cos_add, Real.cos_two_mul] at h₀ hπ
  linarith
