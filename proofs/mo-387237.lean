import OMAStatements.S_mo_387237
import Mathlib

open OMA.S_mo_387237

open Polynomial in
theorem key387 (n : ℕ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun t => (P n).eval t / t ^ (3 * n) * Real.exp (-1 / t ^ 2))
      ((P (n + 1)).eval x / x ^ (3 * (n + 1)) * Real.exp (-1 / x ^ 2)) x := by
  have h1 : HasDerivAt (fun t => (P n).eval t) ((derivative (P n)).eval x) x := Polynomial.hasDerivAt _ _
  have h2 : HasDerivAt (fun t : ℝ => t ^ (3 * n)) (((3 * n : ℕ) : ℝ) * x ^ (3 * n - 1)) x :=
    hasDerivAt_pow _ _
  have h4 : HasDerivAt (fun t : ℝ => -1 / t ^ 2)
      ((0 * x ^ 2 - (-1) * (((2 : ℕ) : ℝ) * x ^ (2 - 1))) / (x ^ 2) ^ 2) x :=
    (hasDerivAt_const x (-1 : ℝ)).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx)
  have h3 := h4.exp
  refine HasDerivAt.congr_deriv ((h1.div h2 (pow_ne_zero _ hx)).mul h3) ?_
  symm
  have hp : ((3 * n : ℕ) : ℝ) * x ^ (3 * n - 1) = 3 * n * x ^ (3 * n) / x := by
    rcases n with _ | m
    · simp
    · have e : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
      have e2 : 3 * (m + 1) = 3 * m + 2 + 1 := by omega
      rw [e, e2, eq_div_iff hx, pow_succ]
      push_cast
      ring
  rw [hp]
  simp only [Pi.div_apply]
  have e3 : x ^ (3 * (n + 1)) = x ^ (3 * n) * x ^ 3 := by ring
  rw [e3]
  simp only [P, eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_C]
  have hxn : x ^ (3 * n) ≠ 0 := pow_ne_zero _ hx
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_387237.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp [P]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun t : ℝ => Real.exp (-1 / t ^ 2)) =ᶠ[nhds x]
        (fun t => (P n).eval t / t ^ (3 * n) * Real.exp (-1 / t ^ 2)) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      exact ih t ht
    rw [heq.deriv_eq]
    exact (key387 n x hx).deriv
