import OMAStatements.S_arxiv_2609_16677

open OMA.S_arxiv_2609_16677

private theorem quadratic_derivative (m x : ℝ) :
    HasDerivAt (fun u : ℝ => (1 - m) / 2 * u ^ 2) ((1 - m) * x) x := by
  convert ((hasDerivAt_id x).pow 2).const_mul ((1 - m) / 2) using 1 <;> first | rfl | (simp only [id_eq]; ring)

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_16677.main := by
  intro m Φ hΦ
  have hdiv (x y : ℝ) (hy : 0 < y) :
      weightedDivergence m Φ x y = (deriv (fun u => Φ u y) x - (1 - m) * x) / y ^ m := by
    have hpow := (Real.hasDerivAt_rpow_const (x := y) (p := 1 - m) (Or.inl hy.ne')).const_mul (-x)
    have hpow' : HasDerivAt (fun v : ℝ => -x * v / v ^ m)
        (-x * ((1 - m) * y ^ ((1 - m) - 1))) y := by
      apply hpow.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hy] with v hv
      rw [Real.rpow_sub hv, Real.rpow_one, mul_div_assoc]
    rw [weightedDivergence, ((hΦ y hy x).hasDerivAt.div_const _).deriv, hpow'.deriv]
    rw [show 1 - m - 1 = -m by ring, Real.rpow_neg hy.le]
    ring
  constructor
  · constructor
    · intro hd
      refine ⟨fun y => Φ 0 y, ?_⟩
      intro x y hy
      have hp (u : ℝ) : deriv (fun w => Φ w y) u = (1 - m) * u := by
        have h := hd u y hy
        rw [hdiv u y hy, div_eq_zero_iff, or_iff_left (Real.rpow_pos_of_pos hy m).ne'] at h
        exact sub_eq_zero.mp h
      let g (u : ℝ) := Φ u y - (1 - m) / 2 * u ^ 2
      have hg (u : ℝ) : HasDerivAt g 0 u := by
        have h := (hΦ y hy u).hasDerivAt.sub (quadratic_derivative m u)
        rw [hp u, sub_self] at h
        exact h
      have h := is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt)
        (fun u => (hg u).deriv) x 0
      dsimp [g] at h
      rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at h
      linarith
    · rintro ⟨ψ, hψ⟩ x y hy
      have e : (fun u => Φ u y) = fun u => (1 - m) / 2 * u ^ 2 + ψ y :=
        funext fun u => hψ u y hy
      rw [hdiv x y hy, e, ((quadratic_derivative m x).add_const (ψ y)).deriv, sub_self, zero_div]
  · intro ψ hψ x y hy
    have hpw : y ^ (1 - m) = y / y ^ m := by rw [Real.rpow_sub hy, Real.rpow_one]
    constructor
    · convert ((((hasDerivAt_id x).pow 2).div_const 2).mul_const (y ^ (1 - m))).add_const
          (∫ s in (1 : ℝ)..y, ψ s * s ^ (-m)) using 1 <;> try rfl
      simp only [id_eq]
      rw [hpw]
      ring
    · let f (s : ℝ) := ψ s * s ^ (-m)
      have hcont : ContinuousOn f (Set.Ioi 0) :=
        hψ.mul (fun s hs => (Real.continuousAt_rpow_const s (-m) (Or.inl (ne_of_gt hs))).continuousWithinAt)
      have hsub : Set.uIcc (1 : ℝ) y ⊆ Set.Ioi 0 := by
        intro s hs
        exact (lt_min (by norm_num) hy).trans_le hs.1
      have hint := intervalIntegral.integral_hasDerivAt_right
        (hcont.mono hsub |>.intervalIntegrable)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hcont y hy)
        (hcont.continuousAt (Ioi_mem_nhds hy))
      have hp := (Real.hasDerivAt_rpow_const (x := y) (p := 1 - m) (Or.inl hy.ne')).const_mul
        (x ^ 2 / 2)
      convert hp.add hint using 1 <;> try rfl
      change _ = x ^ 2 / 2 * ((1 - m) * y ^ (1 - m - 1)) + ψ y * y ^ (-m)
      rw [show 1 - m - 1 = -m by ring, Real.rpow_neg hy.le]
      ring
