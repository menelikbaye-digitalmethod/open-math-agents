import FormalConjectures.Wikipedia.DirichletDivisorProblem

-- Problem: Dirichlet divisor problem — divisor error dirichlet (shorter proof)
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/DirichletDivisorProblem.lean:70 (declaration DirichletDivisorProblem.divisor_error_dirichlet)
-- Credit: @mariabitsch, proof written by Claude Opus 5.5 (first solve: @jlgmaarav)

/-!
# Dirichlet's bound `Δ(x) = O(√x)`

With `N = ⌊x⌋` and `y = ⌊√N⌋`, Mathlib's `sum_Ioc_sigma0_eq_sum_div` gives `D(x) = ∑_{a ≤ N} ⌊N/a⌋`,
and the hyperbola identity `OMA.hyp` turns this into `2 ∑_{a ≤ y} ⌊N/a⌋ - y²`. The floors cost at
most `y`, and the Euler–Mascheroni bounds `H_y - log (y+1) < γ < H_y - log y` together with
`log (y+1) - log y ≤ 1/y` and `y² ≤ x < (y+1)²` leave an error of at most `13 √x`.
-/

open Finset Real DirichletDivisorProblem

lemma OMA.hyp (N : ℕ) : 2 * ∑ a ∈ Icc 1 N.sqrt, N / a = ∑ a ∈ Ioc 0 N, N / a + N.sqrt * N.sqrt := by
  have F k (h : k ≤ N) : (Ioc 0 N).filter (· ≤ k) = Icc 1 k := by ext; simp; omega
  have c a : ∑ b ∈ Ioc 0 N, (if b ≤ N / a then 1 else 0) = N / a := by
    rw [sum_boole, F _ (Nat.div_le_self _ _)]; simp
  have := sum_congr rfl fun a (ha : a ∈ Ioc 0 N) => sum_congr rfl fun b (hb : b ∈ Ioc 0 N) =>
    show (if a ≤ N / b then 1 else 0) * (if b ≤ N.sqrt then 1 else 0) + (if b ≤ N / a then 1 else 0) * (if a ≤ N.sqrt then 1 else 0) =
      (if b ≤ N / a then 1 else 0) + (if a ≤ N.sqrt then 1 else 0) * (if b ≤ N.sqrt then 1 else 0) by
    simp only [Nat.le_div_iff_mul_le (mem_Ioc.1 ha).1, Nat.le_div_iff_mul_le (mem_Ioc.1 hb).1]
    have := Nat.sqrt_le N; have := Nat.lt_succ_sqrt N
    split_ifs <;> nlinarith
  simp only [sum_add_distrib] at this; rw [sum_comm, ← two_mul] at this
  simp only [← sum_mul_sum, ← sum_mul, c] at this
  simpa [← sum_filter, F _ (Nat.sqrt_le_self N)] using this

theorem OMA.solution : type_of% @DirichletDivisorProblem.divisor_error_dirichlet := by
  refine .of_bound 13 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with x hx
  have hx0 : 0 ≤ x := by linarith
  have h0 := Nat.floor_le hx0
  have h1 := Nat.lt_floor_add_one x
  set N := ⌊x⌋₊
  set y := N.sqrt
  have hy : 1 ≤ y := Nat.le_sqrt.2 (Nat.le_floor (by simpa))
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have h3 : (0 : ℝ) < y := by linarith
  have e1 : (y : ℝ) * y ≤ N := by exact_mod_cast Nat.sqrt_le N
  have e2 : (N : ℝ) + 1 ≤ (y + 1) * (y + 1) := by exact_mod_cast Nat.lt_succ_sqrt N
  have hD : divisorSummatory x = 2 * ∑ a ∈ Icc 1 y, ((N / a : ℕ) : ℝ) - y * y := by
    have := OMA.hyp N
    rw [← ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div] at this
    simp only [divisorSummatory, ← ArithmeticFunction.sigma_zero_apply]
    rw [eq_sub_iff_add_eq]; exact_mod_cast this.symm
  have t (a : ℕ) : x * (a : ℝ)⁻¹ - 1 ≤ ((N / a : ℕ) : ℝ) ∧ ((N / a : ℕ) : ℝ) ≤ x * (a : ℝ)⁻¹ := by
    rw [← Nat.floor_div_natCast, ← div_eq_mul_inv]
    exact ⟨by linarith [Nat.lt_floor_add_one (x / a)], Nat.floor_le (by positivity)⟩
  have hS : x * harmonic y - y ≤ ∑ a ∈ Icc 1 y, ((N / a : ℕ) : ℝ) ∧ ∑ a ∈ Icc 1 y, ((N / a : ℕ) : ℝ) ≤ x * harmonic y := by
    simp only [harmonic_eq_sum_Icc]; push_cast; rw [mul_sum]
    exact ⟨by simpa using sum_le_sum fun a (_ : a ∈ Icc 1 y) => (t a).1, sum_le_sum fun a _ => (t a).2⟩
  have g1 := eulerMascheroniSeq_lt_eulerMascheroniConstant y
  have g2 := eulerMascheroniConstant_lt_eulerMascheroniSeq' y
  rw [eulerMascheroniSeq', if_neg (by omega)] at g2
  rw [eulerMascheroniSeq] at g1
  have l1 := log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < y + 1) h3)
  rw [log_div (by positivity) h3.ne', add_div, div_self h3.ne'] at l1
  have l2 := log_le_log (mul_pos h3 h3) (show (y : ℝ) * y ≤ x by linarith)
  have l3 := log_le_log (by linarith) (show x ≤ (y + 1) * (y + 1) by linarith)
  rw [log_mul h3.ne' h3.ne'] at l2
  rw [log_mul (by positivity) (by positivity)] at l3
  have k : x * (log (y + 1) - log y) ≤ 4 * y := by
    calc _ ≤ x * (1 / y) := by gcongr; linarith
      _ ≤ 4 * y := by rw [mul_one_div, div_le_iff₀ h3]; nlinarith
  have := le_sqrt_of_sq_le (show (y : ℝ) ^ 2 ≤ x by nlinarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg x), abs_le, divisorError, hD]
  constructor <;> nlinarith
