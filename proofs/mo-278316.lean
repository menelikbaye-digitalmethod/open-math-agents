import OMAStatements.S_mo_278316

open OMA.S_mo_278316 MeasureTheory Set
open scoped BigOperators

private theorem divergence_zero (d : ℕ) (F : Point d → Point d) (hF : ContDiff ℝ 1 F)
    (hK : HasCompactSupport F) : (∫ x, fieldDiv F x) = 0 := by
  cases d with
  | zero => simp [fieldDiv]
  | succ n =>
    obtain ⟨r, hr⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : Point (n+1))).mp hK.isBounded
    let R := |r|+1
    let a : Point (n+1) := fun _ => -R
    let b : Point (n+1) := fun _ => R
    have hR : 0 < R := by dsimp [R]; positivity
    have hrR : r < R := by dsimp [R]; linarith [le_abs_self r]
    have hval (x : Point (n+1)) (hx : x ∈ tsupport F) (i : Fin (n+1)) : |x i| ≤ r := by
      have hh := Metric.mem_closedBall.mp (hr hx)
      rw [dist_zero_right] at hh
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans hh
    have hsub : tsupport F ⊆ Icc a b := by
      intro x hx
      exact ⟨fun i => (abs_le.mp ((hval x hx i).trans hrR.le)).1,
        fun i => (abs_le.mp ((hval x hx i).trans hrR.le)).2⟩
    have hbnd (i : Fin (n+1)) (x : Point (n+1)) (he : |x i| = R) : F x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hx
      exact (not_le_of_gt hrR) (he ▸ hval x hx i)
    have hcont : Continuous (fieldDiv F) := by
      unfold fieldDiv
      apply continuous_finsetSum
      intro i _
      exact (continuous_apply i).comp
        ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hab : a ≤ b := fun _ => by dsimp [a,b]; linarith
    have hh := integral_divergence_of_hasFDerivAt_off_countable a b hab F (fderiv ℝ F)
      ∅ Set.countable_empty hF.continuous.continuousOn
      (fun x _ => (hF.differentiable (by simp) x).hasFDerivAt)
      (hcont.continuousOn.integrableOn_compact isCompact_Icc)
    have hfront (i : Fin (n+1)) (x : Fin n → ℝ) : F (i.insertNth (b i) x) i = 0 := by
      rw [hbnd i _ (by simp [b, abs_of_pos hR])]
      rfl
    have hback (i : Fin (n+1)) (x : Fin n → ℝ) : F (i.insertNth (a i) x) i = 0 := by
      rw [hbnd i _ (by simp [a, abs_of_pos hR])]
      rfl
    simp only [hfront, hback, integral_zero, sub_self, Finset.sum_const_zero] at hh
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b) (f := fieldDiv F)]
    · exact hh
    · intro x hx
      have hzero : fderiv ℝ F x = 0 := fderiv_of_notMem_tsupport ℝ (fun hm => hx (hsub hm))
      simp [fieldDiv, hzero]

private theorem weighted_divergence (d : ℕ) (p : Point d → ℝ) (g : Point d → Point d)
    (hp : ContDiff ℝ 1 p) (hg : ContDiff ℝ 1 g) (hK : HasCompactSupport g)
    (hpos : ∀ x, 0 < p x) :
    (∫ x, p x * (fieldDiv g x + ∑ j, score p x j * g x j)) = 0 := by
  let F : Point d → Point d := fun x => p x • g x
  have hFg : ContDiff ℝ 1 F := hp.smul hg
  have hFs : HasCompactSupport F := hK.smul_left (f := p)
  have hpoint (x : Point d) :
      p x * (fieldDiv g x + ∑ j, score p x j * g x j) = fieldDiv F x := by
    have hFder : fderiv ℝ F x = p x • fderiv ℝ g x + (fderiv ℝ p x).smulRight (g x) :=
      fderiv_fun_smul (hp.differentiable (by simp) x) (hg.differentiable (by simp) x)
    unfold fieldDiv
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hFder]
    change p x * fderiv ℝ g x (Pi.single i 1) i + p x * (score p x i * g x i) =
      p x * fderiv ℝ g x (Pi.single i 1) i + coordinateDeriv p x i * g x i
    congr 1
    unfold score
    field_simp [(hpos x).ne']
  calc
    _ = ∫ x, fieldDiv F x := integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = 0 := divergence_zero d F hFg hFs

private theorem tanh_score (d : ℕ) (m : Point d) (b : ℝ) (x : Point d) (j : Fin d) :
    score (symmetricDensity m b) x j = -x j + m j * Real.tanh ((∑ i, m i*x i)+b) := by
  classical
  let u : Point d := Pi.single j 1
  let r : ℝ := -(∑ i, (x i)^2)/2
  let s : ℝ := (∑ i, m i*x i)+b
  have hquadratic (t : ℝ) :
      (∑ i, ((x + t • u) i)^2) = (∑ i, (x i)^2) + (2*x j*t+t^2) := by
    calc
      _ = ∑ i, ((x i)^2 + if i = j then 2*x j*t + t^2 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hij : i = j
        · subst i
          simp [u]
          ring
        · simp [u, hij]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hlin (t : ℝ) : (∑ i, m i * (x+t•u) i) + b = s+m j*t := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have h : (∑ i, m i * (t*u i)) = m j*t := by
      calc
        _ = ∑ i, if i = j then m j*t else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hij : i = j
          · subst i
            simp [u]
          · simp [u, hij]
        _ = _ := by simp
    rw [h]
    dsimp [s]
    ring
  have hform (t : ℝ) :
      symmetricDensity m b (x+t•u) = Real.exp (r-x j*t-t^2/2) * Real.cosh (s+m j*t) := by
    unfold symmetricDensity
    rw [hlin, hquadratic]
    congr 2
    dsimp [r]
    ring
  have hr : HasDerivAt (fun t : ℝ => r-x j*t-t^2/2) (-x j) 0 := by
    let P : Polynomial ℝ := Polynomial.C r - Polynomial.C (x j) * Polynomial.X -
      Polynomial.C (1/2) * Polynomial.X^2
    have hP (t : ℝ) : P.eval t = r-x j*t-t^2/2 := by simp [P]; ring
    have hPd : P.derivative.eval 0 = -x j := by simp [P]
    simpa only [hP, hPd] using P.hasDerivAt (0 : ℝ)
  have hs : HasDerivAt (fun t : ℝ => s+m j*t) (m j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (m j)).const_add s
  have hline : HasDerivAt (fun t : ℝ => symmetricDensity m b (x+t•u))
      (Real.exp r * (-x j*Real.cosh s + m j * Real.sinh s)) 0 := by
    simp_rw [hform]
    convert hr.exp.mul hs.cosh using 1 <;>
      first | rfl | (simp; ring)
  have hbase : HasDerivAt (fun t : ℝ => x+t•u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hd : DifferentiableAt ℝ (symmetricDensity m b) (x + (0 : ℝ) • u) := by
    unfold symmetricDensity
    fun_prop
  have H := hd.hasFDerivAt.comp_hasDerivAt 0 hbase
  have hdx : coordinateDeriv (symmetricDensity m b) x j =
      Real.exp r * (-x j*Real.cosh s + m j * Real.sinh s) := by
    simpa only [coordinateDeriv, zero_smul, add_zero, u, Function.comp_def] using H.unique hline
  rw [score, hdx]
  change Real.exp r * (-x j * Real.cosh s + m j * Real.sinh s) /
    (Real.exp r * Real.cosh s) = -x j + m j * Real.tanh s
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [Real.exp_ne_zero r, (Real.cosh_pos s).ne']

private theorem mixture_score (d n : ℕ) (w : Fin n → ℝ) (p : Fin n → Point d → ℝ)
    (x : Point d) (hd : ∀ i, DifferentiableAt ℝ (p i) x) (hp : ∀ i, 0 < p i x)
    (hm : 0 < mixture w p x) (j : Fin d) :
    score (mixture w p) x j = ∑ i, (w i * p i x / mixture w p x) * score (p i) x j := by
  have he : coordinateDeriv (mixture w p) x j = ∑ i, w i * coordinateDeriv (p i) x j := by
    unfold coordinateDeriv mixture
    rw [fderiv_fun_sum (fun i _ => (hd i).const_mul (w i))]
    simp_rw [fderiv_const_mul (hd _), sum_apply,
      smul_apply, smul_eq_mul]
  rw [score, he, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold score
  field_simp [(hp i).ne', hm.ne']

theorem OMA.solution : type_of% @OMA.S_mo_278316.main :=
  ⟨weighted_divergence, tanh_score, mixture_score⟩
