import OMAStatements.S_mo_491527

/-!
Proof for mo-491527.
* The reformulation: put `v i = (g i (x) * r i)⁻¹` and `z i = √(r i)` for square roots; conversely
  `g r v = 1` forces `g r ≠ 0` and `v = (g r)⁻¹`, and `r = z²` forces `r ≥ 0`.
* The example: `f = X`, `g = 1`, `h = X²`, `φ = 1`. Then `x / √(x²) = 1` holds for every `x > 0`
  but fails at `x = -1`; a polynomial vanishing on `(0, ∞)` has infinitely many roots, so it is `0`.
-/

open OMA.S_mo_491527 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_491527.main := by
  refine ⟨?_, ?_⟩
  · intro n cube f g h φ x
    constructor
    · rintro ⟨r, hr, hsum⟩
      refine ⟨r, fun i => ((g i).eval x * r i)⁻¹, fun i => Real.sqrt (r i), fun i => ?_,
        fun i => mul_inv_cancel₀ (hr i).2, ?_⟩
      · have h1 := (hr i).1
        unfold OMA.S_mo_491527.IsRadical at h1
        split_ifs at h1 ⊢ with hc
        · exact h1
        · exact ⟨h1.2, (Real.sq_sqrt h1.1).symm⟩
      · rw [← hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_eq_mul_inv]
    · rintro ⟨r, v, z, hr, hv, hsum⟩
      have hne : ∀ i, (g i).eval x * r i ≠ 0 := fun i h0 => by
        have := hv i; rw [h0, zero_mul] at this; exact zero_ne_one this
      refine ⟨r, fun i => ⟨?_, hne i⟩, ?_⟩
      · have h1 := hr i
        unfold OMA.S_mo_491527.IsRadical
        split_ifs at h1 ⊢ with hc
        · exact h1
        · exact ⟨by rw [h1.2]; positivity, h1.1⟩
      · rw [← hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : v i = ((g i).eval x * r i)⁻¹ := (eq_inv_of_mul_eq_one_right (hv i))
        rw [this, div_eq_mul_inv]
  · refine ⟨X, 1, X ^ 2, 1, ⟨-1, by norm_num, by norm_num, ?_⟩, ?_⟩
    · simp only [eval_X, eval_one, eval_pow, one_mul]
      rw [show ((-1 : ℝ)) ^ 2 = 1 by norm_num, Real.sqrt_one]
      norm_num
    · intro P hP
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ (Set.Ioi_infinite (0 : ℝ))
      intro x hx
      have hx' : (0 : ℝ) < x := hx
      apply hP x (by simp; positivity) (by simp)
      simp only [eval_X, eval_one, eval_pow, one_mul]
      rw [Real.sqrt_sq hx'.le, div_self hx'.ne']
