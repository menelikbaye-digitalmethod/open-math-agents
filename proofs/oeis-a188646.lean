import OMAStatements.S_oeis_a188646

open OMA.S_oeis_a188646

/-- The characteristic polynomial of the recurrence has integer trace and unit determinant. -/
private theorem characteristic (x : ℕ) (hx : 1 ≤ x) (y : ℤ) (hy : y = 1 ∨ y = -1) :
    k x y ^ 2 + 1 = (4 * (x : ℝ)^2 + 2 * y) * k x y := by
  let s := Real.sqrt ((x : ℝ)^2 + y)
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy' : (-1 : ℝ) ≤ y := by rcases hy with rfl | rfl <;> norm_num
  have hy2 : (y : ℝ)^2 = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hs : s^2 = (x : ℝ)^2 + y := Real.sq_sqrt (by nlinarith)
  change ((s + x)^2)^2 + 1 = (4 * (x : ℝ)^2 + 2*y) * (s + x)^2
  linear_combination (s^2 + 4*s*x + 3*(x : ℝ)^2 - y) * hs - hy2

theorem OMA.solution : type_of% @OMA.S_oeis_a188646.main := by
  intro x hx y hy n
  let t : ℤ := 4 * (x : ℤ)^2 + 2*y
  have hc : k x y ^ 2 + 1 = (t : ℝ) * k x y := by
    simpa [t] using characteristic x hx y hy
  have hk : k x y ≠ 0 := by intro h; simp [h] at hc
  have trace : k x y + (k x y)⁻¹ = (t : ℝ) := by
    field_simp [hk]
    nlinarith [hc]
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, by simp [a]⟩
  | one =>
    refine ⟨t - 1, ?_⟩
    push_cast
    rw [← trace]
    simp [a]
    field_simp [hk]
    ring
  | more n h₀ h₁ =>
    obtain ⟨u, hu⟩ := h₀
    obtain ⟨v, hv⟩ := h₁
    refine ⟨t*v-u, ?_⟩
    push_cast
    rw [← hu, ← hv, ← trace]
    simp only [a, pow_succ (k x y) (n+1)]
    field_simp [hk]
    ring
