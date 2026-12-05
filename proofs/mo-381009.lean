import OMAStatements.S_mo_381009

open OMA.S_mo_381009 MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_381009.main := by
  classical
  intro d n k _ _ _ t ht
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have signSq (s : Fin n → Bool) (i : Fin n) : sign s i * sign s i = 1 := by
    cases h : s i <;> norm_num [sign, h]
  have cov (i a : Fin n) :
      (∑ s : Fin n → Bool, sign s i * sign s a) = if i = a then (2 : ℝ)^n else 0 := by
    by_cases h : i = a
    · subst a; simp [signSq, Fintype.card_pi]
    rw [if_neg h]
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      Equiv.piCongrRight fun j => if j = i then Equiv.boolNot else Equiv.refl Bool
    have change (s : Fin n → Bool) : sign (flip s) i * sign (flip s) a = -(sign s i * sign s a) := by
      cases e : s i <;> cases ea : s a <;> norm_num [flip, sign, Equiv.piCongrRight, e, ea, Ne.symm h]
    have sum := flip.sum_comp (fun s => sign s i * sign s a)
    simp only [change, Finset.sum_neg_distrib] at sum
    linarith
  have isometry (u : Fin n → ℝ) :
      (∑ s : Fin n → Bool, (∑ i, sign s i * u i)^2) = (2 : ℝ)^n * ∑ i, u i^2 := by
    have pair (i a : Fin n) :
        (∑ s : Fin n → Bool, (sign s i * u i) * (sign s a * u a)) =
          (if i = a then (2 : ℝ)^n else 0) * (u i * u a) := by
      rw [← cov, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro s _; ring
    simp only [pow_two (∑ _, _), Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp_rw [pair]
    simp [ite_mul, pow_two]
  have nonnegTail (Z : Fin n → Fin k → ℝ) : 0 ≤ tail Z t := by
    unfold tail
    positivity
  have markov (Z : Fin n → Fin k → ℝ) : tail Z t ≤ (∑ j, ∑ i, Z i j ^ 2) / t := by
    have indicator (s : Fin n → Bool) : (if t ≤ energy Z s then t else 0) ≤ energy Z s := by
      split_ifs with h
      · exact h
      · unfold energy; positivity
    have b := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => indicator s)
    have allenergy : (∑ s, energy Z s) = (2 : ℝ)^n * ∑ j, ∑ i, Z i j^2 := by
      unfold energy
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => isometry (fun i => Z i j)
    rw [allenergy] at b
    unfold tail
    apply (div_le_div_iff₀ (by positivity) ht).2
    simpa only [Finset.sum_mul, ite_mul, one_mul, zero_mul, mul_comm ((2 : ℝ)^n)] using b
  constructor
  · let μ := Measure.pi (fun _ : Fin k => stdGaussian (Space d))
    have conditional (x : Fin n → Sphere d) :
        (∫ w, tail (design x w) t ∂μ) ≤ (n : ℝ) * k / (d * t) := by
      let L (i : Fin n) := innerSL ℝ (x i).val
      have integr (i : Fin n) : Integrable (fun z => (L i z)^2) (stdGaussian (Space d)) :=
        (IsGaussian.memLp_dual _ (L i) 2 (by simp)).integrable_sq
      have normL (i : Fin n) : ‖L i‖ = 1 := by
        rw [show ‖L i‖ = ‖(x i).val‖ from innerSL_apply_norm ..]
        simpa [Metric.mem_sphere, dist_zero_right] using (x i).property
      have second (i : Fin n) : (∫ z, (L i z)^2 ∂stdGaussian (Space d)) = 1 := by
        have h := variance_dual_stdGaussian (L i)
        simpa [variance_eq_integral (L i).continuous.aemeasurable,
          integral_strongDual_stdGaussian, normL] using h
      let upper (w : Fin k → Space d) := ∑ j, ∑ i, (L i (w j))^2
      have term (i : Fin n) (j : Fin k) : Integrable (fun w => (L i (w j))^2) μ :=
        integrable_comp_eval (μ := fun _ : Fin k => stdGaussian (Space d)) (i := j)
          (f := fun z => (L i z)^2) (integr i)
      have hu : Integrable upper μ :=
        integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => term i j
      have entry (i : Fin n) (j : Fin k) : (∫ w, (L i (w j))^2 ∂μ) = 1 :=
        (integral_comp_eval (μ := fun _ : Fin k => stdGaussian (Space d)) (i := j)
          (f := fun z => (L i z)^2) (integr i).aestronglyMeasurable).trans (second i)
      have rowmean (j : Fin k) : (∫ w, ∑ i, (L i (w j))^2 ∂μ) = n := by
        rw [integral_finsetSum _ (fun i _ => term i j)]
        simp [entry]
      have meanU : (∫ w, upper w ∂μ) = (n : ℝ)*k := by
        unfold upper
        rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => term i j)]
        simp [rowmean, mul_comm]
      have cmp (w : Fin k → Space d) : tail (design x w) t ≤ upper w / (d*t) := by
        apply (markov _).trans
        rw [← div_div]
        apply div_le_div_of_nonneg_right _ ht.le
        simp only [upper, Finset.sum_div]
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro i _
        change (max 0 (L i (w j)) / Real.sqrt d)^2 ≤ _
        rw [div_pow, Real.sq_sqrt hd.le]
        apply div_le_div_of_nonneg_right _ hd.le
        rcases le_total 0 (L i (w j)) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h]; simpa using sq_nonneg (L i (w j))
      calc
        _ ≤ ∫ w, upper w / (d*t) ∂μ := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun w => nonnegTail _) (hu.div_const _) (Filter.Eventually.of_forall cmp)
        _ = _ := by rw [integral_div, meanU]
    calc
      _ ≤ ∫ _ : Fin n → Sphere d, (n : ℝ) * k / (d * t)
          ∂Measure.pi (fun _ => ((inputs d : ProbabilityMeasure _) : Measure _)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => nonnegTail _)
          (integrable_const _) (Filter.Eventually.of_forall conditional)
      _ = _ := by simp
  · intro x w s v solve small
    let Z := design x w
    have identity : (∑ j, (∑ i, sign s i * Z i j) * v j) = n := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have row (i : Fin n) : (∑ j, sign s i * Z i j * v j) = 1 := by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, show (∑ j, Z i j * v j) = _ from solve i, signSq]
      simp [row]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ∑ i, sign s i * Z i j) v
    rw [identity] at cs
    exact cs.trans (mul_le_mul_of_nonneg_right small.le (by positivity))
