import OMAStatements.S_mo_9551

open MeasureTheory ProbabilityTheory

private lemma inv_sqrt_one_sub_le_exp {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (Real.sqrt (1 - u))⁻¹ ≤ Real.exp u := by
  have hmono : MonotoneOn (fun x : ℝ => (1 - x) * Real.exp (2 * x)) (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) (by fun_prop) (by fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun t : ℝ => (1 - t) * Real.exp (2 * t))
        ((-1) * Real.exp (2 * x) + (1 - x) * (Real.exp (2 * x) * 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
        (hasDerivAt_id x).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * x) * 2) x := by
        simpa using ((hasDerivAt_id x).const_mul 2).exp
      exact h1.mul h2
    rw [hd.deriv]
    have hexp : 0 ≤ Real.exp (2 * x) := (Real.exp_pos _).le
    nlinarith [hx.2]
  have h1 : (1 : ℝ) ≤ (1 - u) * Real.exp (2 * u) := by
    have h0 := hmono (Set.left_mem_Icc.mpr (by norm_num)) ⟨hu0, hu1⟩ hu0
    simpa using h0
  have hsq : (1 : ℝ) ≤ (Real.sqrt (1 - u) * Real.exp u) ^ 2 := by
    calc (1 : ℝ) ≤ (1 - u) * Real.exp (2 * u) := h1
      _ = (Real.sqrt (1 - u)) ^ 2 * (Real.exp u) ^ 2 := by
        rw [Real.sq_sqrt (by linarith), ← Real.exp_nat_mul]; ring_nf
      _ = (Real.sqrt (1 - u) * Real.exp u) ^ 2 := by ring
  have hprod : 1 ≤ Real.sqrt (1 - u) * Real.exp u := by
    have hpos : 0 < Real.sqrt (1 - u) * Real.exp u :=
      mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.exp_pos u)
    nlinarith
  rw [← one_div, div_le_iff₀' (Real.sqrt_pos.mpr (by linarith))]
  exact hprod

private lemma outer_gaussian_integrable_and_integral {a : ℝ} (ha : a ^ 2 < 1) :
    Integrable (fun x : ℝ => Real.exp ((a * x) ^ 2 / 2)) (gaussianReal 0 1) ∧
      ∫ x : ℝ, Real.exp ((a * x) ^ 2 / 2) ∂gaussianReal 0 1 = (Real.sqrt (1 - a ^ 2))⁻¹ := by
  have hb : 0 < (1 - a ^ 2) / 2 := by linarith
  have hfn : ∀ x : ℝ, Real.exp ((a * x) ^ 2 / 2) * gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - a ^ 2) / 2) * x ^ 2) := by
    intro x
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_comm, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hint_vol : Integrable (fun x : ℝ => Real.exp ((a * x) ^ 2 / 2) * gaussianPDFReal 0 1 x) volume := by
    simp_rw [hfn]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  have hint : Integrable (fun x : ℝ => Real.exp ((a * x) ^ 2 / 2)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    rw [integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simpa [toReal_gaussianPDF] using hint_vol
  refine ⟨hint, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _), hfn, integral_const_mul, integral_gaussian]
  have hdiv : Real.pi / ((1 - a ^ 2) / 2) = (2 * Real.pi) / (1 - a ^ 2) := by field_simp
  rw [hdiv, Real.sqrt_div (by positivity)]
  field_simp

private lemma prod_gaussian_mgf {a : ℝ} (ha : a ^ 2 ≤ 1 / 2) :
    Integrable (fun p : ℝ × ℝ => Real.exp (a * p.1 * p.2)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) ∧
      ∫ p : ℝ × ℝ, Real.exp (a * p.1 * p.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) ≤ Real.exp (a ^ 2) := by
  have ha1 : a ^ 2 < 1 := by linarith
  obtain ⟨houter_int, houter_val⟩ := outer_gaussian_integrable_and_integral ha1
  have hinner : ∀ x : ℝ, ∫ y : ℝ, Real.exp (a * x * y) ∂gaussianReal 0 1 = Real.exp ((a * x) ^ 2 / 2) := by
    intro x
    have hmgf := mgf_gaussianReal (μ := (0 : ℝ)) (v := 1) (X := id) (p := gaussianReal 0 1) (by simp) (a * x)
    simpa [mgf, mul_assoc] using hmgf
  have hint : Integrable (fun p : ℝ × ℝ => Real.exp (a * p.1 * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [integrable_prod_iff (by fun_prop)]
    refine ⟨ae_of_all _ fun x => ?_, ?_⟩
    · simpa [mul_assoc] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (a * x)
    · have hnorm : (fun x : ℝ => ∫ y : ℝ, ‖Real.exp (a * x * y)‖ ∂gaussianReal 0 1) =
          fun x : ℝ => Real.exp ((a * x) ^ 2 / 2) := by
        ext x
        simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hinner x
      rwa [hnorm]
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  simp_rw [hinner, houter_val]
  exact inv_sqrt_one_sub_le_exp (sq_nonneg a) ha

private lemma upper_tail_bound {n : ℕ} (hn : 1 ≤ n)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Fin n → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (h_indep : iIndepFun (Sum.elim X Y) P)
    (hPX : ∀ i, P.map (X i) = gaussianReal 0 1)
    (hPY : ∀ i, P.map (Y i) = gaussianReal 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (P {ω | t ≤ ∑ i : Fin n, X i ω * Y i ω}).toReal ≤
      Real.exp (-min (t ^ 2 / (4 * (n : ℝ))) (t / (2 * Real.sqrt 2))) := by
  let a : ℝ := min (t / (2 * (n : ℝ))) (1 / Real.sqrt 2)
  have hn_pos : (0 : ℝ) < n := by positivity
  have ha0 : 0 ≤ a := le_min (by positivity) (by positivity)
  have ha_sq : a ^ 2 ≤ 1 / 2 := by
    have ha_le : a ≤ 1 / Real.sqrt 2 := min_le_right _ _
    have hsq : a ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]) ha_le
    simpa [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hsq
  obtain ⟨hprod_int, hprod_le⟩ := prod_gaussian_mgf ha_sq
  have h1d : ∀ i : Fin n, Integrable (fun ω => Real.exp (a * (X i ω * Y i ω))) P ∧
      ∫ ω, Real.exp (a * (X i ω * Y i ω)) ∂P ≤ Real.exp (a ^ 2) := by
    intro i
    have hXY_indep : X i ⟂ᵢ[P] Y i :=
      h_indep.indepFun (by simp : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr i)
    have hmap : P.map (fun ω => (X i ω, Y i ω)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
      rw [hXY_indep.map_prod_eq_prod_map_map (hX i).aemeasurable (hY i).aemeasurable, hPX i, hPY i]
    have hmeas_pair : AEMeasurable (fun ω => (X i ω, Y i ω)) P :=
      ((hX i).prodMk (hY i)).aemeasurable
    have hint_i : Integrable (fun ω => Real.exp (a * (X i ω * Y i ω))) P := by
      have hi' : Integrable (fun p : ℝ × ℝ => Real.exp (a * (p.1 * p.2)))
          (P.map (fun ω => (X i ω, Y i ω))) := by
        rw [hmap]
        simpa [mul_assoc] using hprod_int
      exact (integrable_map_measure (by fun_prop) hmeas_pair).mp hi'
    refine ⟨hint_i, ?_⟩
    have heq : ∫ ω, Real.exp (a * (X i ω * Y i ω)) ∂P =
        ∫ p : ℝ × ℝ, Real.exp (a * p.1 * p.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [← hmap, integral_map hmeas_pair (by fun_prop)]
      simp [mul_assoc]
    linarith
  have hsum_prod : ∀ s : Finset (Fin n),
      Integrable (fun ω => ∏ i ∈ s, Real.exp (a * (X i ω * Y i ω))) P ∧
      ∫ ω, (∏ i ∈ s, Real.exp (a * (X i ω * Y i ω))) ∂P =
        ∏ i ∈ s, ∫ ω, Real.exp (a * (X i ω * Y i ω)) ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let S : Finset (Fin n ⊕ Fin n) := {Sum.inl i, Sum.inr i}
      let T : Finset (Fin n ⊕ Fin n) := s.image Sum.inl ∪ s.image Sum.inr
      have hdisj : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro x hx
        simp only [S, T, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
          Finset.mem_image] at hx ⊢
        rcases hx with rfl | rfl <;> rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩) <;> simp_all
      have hblocks := h_indep.indepFun_finset S T hdisj
        (fun k => by cases k <;> [exact hX _; exact hY _])
      let g1 : (S → ℝ) → ℝ := fun f =>
        Real.exp (a * (f ⟨Sum.inl i, by simp [S]⟩ * f ⟨Sum.inr i, by simp [S]⟩))
      let g2 : (T → ℝ) → ℝ := fun f =>
        ∏ j : s, Real.exp (a * (f ⟨Sum.inl j.1, by simp [T, j.2]⟩ * f ⟨Sum.inr j.1, by simp [T, j.2]⟩))
      have hind_step : (fun ω => Real.exp (a * (X i ω * Y i ω))) ⟂ᵢ[P]
          (fun ω => ∏ j ∈ s, Real.exp (a * (X j ω * Y j ω))) := by
        have h1 : (fun ω => Real.exp (a * (X i ω * Y i ω))) =
            g1 ∘ fun ω (k : S) => Sum.elim X Y k.1 ω := rfl
        have h2 : (fun ω => ∏ j ∈ s, Real.exp (a * (X j ω * Y j ω))) =
            g2 ∘ fun ω (k : T) => Sum.elim X Y k.1 ω := by
          ext ω
          exact (Finset.prod_attach s (fun j => Real.exp (a * (X j ω * Y j ω)))).symm
        rw [h1, h2]
        exact hblocks.comp (φ := g1) (ψ := g2) (by fun_prop) (by fun_prop)
      have hint_mul : Integrable (fun ω => Real.exp (a * (X i ω * Y i ω)) *
          ∏ j ∈ s, Real.exp (a * (X j ω * Y j ω))) P :=
        hind_step.integrable_mul (h1d i).1 ih.1
      have hint_eq : ∫ ω, (Real.exp (a * (X i ω * Y i ω)) *
          ∏ j ∈ s, Real.exp (a * (X j ω * Y j ω))) ∂P =
          (∫ ω, Real.exp (a * (X i ω * Y i ω)) ∂P) *
            ∫ ω, (∏ j ∈ s, Real.exp (a * (X j ω * Y j ω))) ∂P :=
        hind_step.integral_mul_eq_mul_integral (h1d i).1.aestronglyMeasurable ih.1.aestronglyMeasurable
      simp only [Finset.prod_insert hi]
      refine ⟨hint_mul, ?_⟩
      rw [hint_eq, ih.2]
  have hS_int : Integrable (fun ω => Real.exp (a * ∑ i : Fin n, X i ω * Y i ω)) P := by
    have heq : (fun ω => Real.exp (a * ∑ i : Fin n, X i ω * Y i ω)) =
        fun ω => ∏ i ∈ Finset.univ, Real.exp (a * (X i ω * Y i ω)) := by
      ext ω; rw [Finset.mul_sum, Real.exp_sum]
    rw [heq]
    exact (hsum_prod Finset.univ).1
  have hmgf_le : mgf (fun ω => ∑ i : Fin n, X i ω * Y i ω) P a ≤ Real.exp ((n : ℝ) * a ^ 2) := by
    rw [mgf]
    have heq : (fun ω => Real.exp (a * ∑ i : Fin n, X i ω * Y i ω)) =
        fun ω => ∏ i ∈ Finset.univ, Real.exp (a * (X i ω * Y i ω)) := by
      ext ω; rw [Finset.mul_sum, Real.exp_sum]
    rw [heq, (hsum_prod Finset.univ).2]
    calc ∏ i : Fin n, ∫ ω, Real.exp (a * (X i ω * Y i ω)) ∂P
      _ ≤ ∏ _i : Fin n, Real.exp (a ^ 2) :=
        Finset.prod_le_prod (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
          (fun i _ => (h1d i).2)
      _ = (Real.exp (a ^ 2)) ^ n := by simp
      _ = Real.exp ((n : ℝ) * a ^ 2) := by rw [← Real.exp_nat_mul]
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ i : Fin n, X i ω * Y i ω) t ha0 hS_int
  change (P {ω | t ≤ ∑ i : Fin n, X i ω * Y i ω}).toReal ≤ _ at hchernoff
  have hexp_le : (n : ℝ) * a ^ 2 - a * t ≤ -min (t ^ 2 / (4 * (n : ℝ))) (t / (2 * Real.sqrt 2)) := by
    by_cases hcase : t / (2 * (n : ℝ)) ≤ 1 / Real.sqrt 2
    · have ha_eq : a = t / (2 * (n : ℝ)) := min_eq_left hcase
      rw [ha_eq]
      have hval : (n : ℝ) * (t / (2 * (n : ℝ))) ^ 2 - t / (2 * (n : ℝ)) * t = -(t ^ 2 / (4 * (n : ℝ))) := by
        field_simp; ring
      rw [hval]
      exact neg_le_neg (min_le_left _ _)
    · have hle : 1 / Real.sqrt 2 ≤ t / (2 * (n : ℝ)) := le_of_not_ge hcase
      have ha_eq : a = 1 / Real.sqrt 2 := min_eq_right hle
      have hna : (n : ℝ) * a ≤ t / 2 := by
        rw [ha_eq]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp hle
        linarith
      have h1 : (n : ℝ) * a ^ 2 - a * t ≤ -(a * t / 2) := by
        nlinarith [ha0]
      have h2 : a * t / 2 = t / (2 * Real.sqrt 2) := by
        rw [ha_eq]; ring
      linarith [neg_le_neg (min_le_right (t ^ 2 / (4 * (n : ℝ))) (t / (2 * Real.sqrt 2)))]
  calc (P {ω | t ≤ ∑ i : Fin n, X i ω * Y i ω}).toReal
    _ ≤ Real.exp (-a * t) * mgf (fun ω => ∑ i : Fin n, X i ω * Y i ω) P a := hchernoff
    _ ≤ Real.exp (-a * t) * Real.exp ((n : ℝ) * a ^ 2) := by gcongr
    _ = Real.exp ((n : ℝ) * a ^ 2 - a * t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-min (t ^ 2 / (4 * (n : ℝ))) (t / (2 * Real.sqrt 2))) := Real.exp_le_exp.mpr hexp_le

theorem OMA.solution : type_of% @OMA.S_mo_9551.main := by
  intro n hn Ω _ P _ X Y hX hY h_indep hPX hPY t ht
  have hup := upper_tail_bound hn P X Y hX hY h_indep hPX hPY ht
  have hnegX : ∀ i, Measurable (fun ω => -X i ω) := fun i => (hX i).neg
  have hneg_indep : iIndepFun (Sum.elim (fun i ω => -X i ω) Y) P := by
    let g : Fin n ⊕ Fin n → ℝ → ℝ := fun s => match s with
      | Sum.inl _ => fun x => -x
      | Sum.inr _ => id
    have hg : ∀ s, Measurable (g s) := fun s => by
      cases s <;> [exact measurable_neg; exact measurable_id]
    have hcomp := h_indep.comp g hg
    convert hcomp using 1
    ext s ω
    cases s <;> rfl
  have hPnegX : ∀ i, P.map (fun ω => -X i ω) = gaussianReal 0 1 := by
    intro i
    have heq : (fun ω => -X i ω) = (fun x : ℝ => -x) ∘ X i := rfl
    rw [heq, ← Measure.map_map measurable_neg (hX i), hPX i, gaussianReal_map_neg, neg_zero]
  have hlo := upper_tail_bound hn P (fun i ω => -X i ω) Y hnegX hY hneg_indep hPnegX hPY ht
  have hlo' : (P {ω | t ≤ -(∑ i : Fin n, X i ω * Y i ω)}).toReal ≤
      Real.exp (-min (t ^ 2 / (4 * (n : ℝ))) (t / (2 * Real.sqrt 2))) := by
    convert hlo using 3
    ext ω
    simp [Finset.sum_neg_distrib]
  have hsub : {ω | t ≤ |∑ i : Fin n, X i ω * Y i ω|} ⊆
      {ω | t ≤ ∑ i : Fin n, X i ω * Y i ω} ∪ {ω | t ≤ -(∑ i : Fin n, X i ω * Y i ω)} := by
    intro ω hω
    change t ≤ |∑ i : Fin n, X i ω * Y i ω| at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases le_abs'.mp hω with h | h
    · right; linarith
    · left; exact h
  have hunion : (P {ω | t ≤ |∑ i : Fin n, X i ω * Y i ω|}).toReal ≤
      (P {ω | t ≤ ∑ i : Fin n, X i ω * Y i ω}).toReal +
        (P {ω | t ≤ -(∑ i : Fin n, X i ω * Y i ω)}).toReal := by
    calc (P {ω | t ≤ |∑ i : Fin n, X i ω * Y i ω|}).toReal
      _ ≤ (P ({ω | t ≤ ∑ i : Fin n, X i ω * Y i ω} ∪ {ω | t ≤ -(∑ i : Fin n, X i ω * Y i ω)})).toReal :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
      _ ≤ (P {ω | t ≤ ∑ i : Fin n, X i ω * Y i ω} + P {ω | t ≤ -(∑ i : Fin n, X i ω * Y i ω)}).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
          (measure_union_le _ _)
      _ = _ := ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)
  linarith
