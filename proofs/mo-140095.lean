import OMAStatements.S_mo_140095
import Mathlib
open OMA.S_mo_140095 Filter
private lemma unitphase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
private lemma chord (x : ℝ) : 4 * d x ≤ ‖phase x - 1‖ := by
  let y := x - (round x : ℝ)
  have hy : |y| ≤ 1 / 2 := abs_sub_round x
  have hs : 2 * |y| ≤ Real.sin (Real.pi * |y|) := by
    have h : 0 ≤ Real.pi * |y| := by positivity
    have h' : Real.pi * |y| ≤ Real.pi / 2 := by nlinarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
    convert Real.mul_le_sin h h' using 1 <;> field_simp
  have hp : phase x = phase y := by
    have he : ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I + (round x : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [y]; push_cast; ring
    unfold phase
    rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let a : ℂ := ((Real.pi * y : ℝ) : ℂ) * Complex.I
  have ha : ‖Complex.exp a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he : phase y - 1 = Complex.exp a * (Complex.exp a - Complex.exp (-a)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    unfold phase; congr 2; dsimp [a]; push_cast; ring
  have hi : Complex.exp a - Complex.exp (-a) = (2 * Complex.sin ((Real.pi * y : ℝ) : ℂ)) * Complex.I := by
    rw [Complex.two_sin, mul_assoc, Complex.I_mul_I, neg_mul]; dsimp [a]; ring
  rw [hp, he, norm_mul, ha, one_mul, hi]; simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_two, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
  change 4 * |y| ≤ _
  rcases le_total 0 y with h|h
  · rw [abs_of_nonneg h] at hs ⊢; linarith [le_abs_self (Real.sin (Real.pi*y))]
  · simp only [abs_of_nonpos h, mul_neg, Real.sin_neg] at hs; rw [abs_of_nonpos h]; linarith [neg_le_abs (Real.sin (Real.pi*y))]
private lemma bound (R : ℕ) (hR : 0 < R) (x : ℝ) : ‖avg R x‖ ≤ 2 / (R * d x + 1) := by
  let z := phase x
  have hz : ‖z‖ = 1 := unitphase x
  let S := ∑ j ∈ Finset.range R, z ^ (j+1)
  have h1 : ‖S‖ ≤ R := by simpa [S, norm_pow, hz] using (norm_sum_le (Finset.range R) (fun j => z ^ (j+1)))
  have he : S * (z-1) = (z^R-1)*z := by dsimp [S]; simp_rw [pow_succ]; rw [← Finset.sum_mul, mul_right_comm, geom_sum_mul]
  have h2 := congrArg norm he
  simp only [norm_mul, hz, mul_one] at h2
  have h3 : ‖S‖ * (4 * d x) ≤ 2 := calc
    _ ≤ ‖S‖ * ‖z-1‖ := mul_le_mul_of_nonneg_left (chord x) (norm_nonneg _)
    _ = _ := h2
    _ ≤ _ := by have h := norm_sub_le (z^R) (1:ℂ); norm_num [norm_pow,hz] at h; exact h
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hd : 0 ≤ d x := abs_nonneg _
  have hd' : 0 < (R:ℝ) * d x + 1 := by positivity
  change ‖S / (R:ℂ)‖ ≤ _
  rw [norm_div, Complex.norm_natCast, le_div_iff₀ hd', div_mul_eq_mul_div, div_le_iff₀ hr]
  nlinarith [mul_le_mul_of_nonneg_right h3 hr.le, mul_nonneg (norm_nonneg S) (mul_nonneg hr.le hd)]
theorem OMA.solution : type_of% @OMA.S_mo_140095.main := by
  intro φ A hA hφ
  refine ⟨A*2, by positivity, ?_⟩
  intro R K hR _ ω θ s t hs ht
  let f := term φ R ω θ
  have he : s = (∑ k ∈ band K, f k) + t := by
    apply tendsto_nhds_unique hs
    apply (tendsto_const_nhds.add ht).congr'
    filter_upwards [eventually_ge_atTop K] with N hN
    change (∑ k ∈ band K, f k) + (∑ k ∈ band N \ band K, f k) = _
    rw [add_comm, Finset.sum_sdiff]
    intro k hk; simp [band] at hk ⊢; omega
  rw [he]; apply (norm_add_le _ _).trans; apply add_le_add_left
  rw [Finset.mul_sum]; apply (norm_sum_le _ _).trans; apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≠ 0 := (Finset.mem_erase.mp hk).1
  simp only [f, term, norm_mul, unitphase, mul_one]
  calc
    _ ≤ _ := mul_le_mul (hφ k hk') (bound R hR (k*ω)) (norm_nonneg _) (by positivity)
    _ = _ := by ring
