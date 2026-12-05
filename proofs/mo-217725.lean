import OMAStatements.S_mo_217725
import Mathlib

/-!
Proof of mo-217725. With `P = P_{2n+1}`, induction on the recurrence gives `P(0) = 1` and
`P(1) = (2n+1)!`. Comparing the coefficients of `X` in the factorization gives
`-(2n+2) - x² = -∑ (ζ_j + ζ_j⁻¹)`; evaluating at `X = 1` gives
`-x² (2n+1)! = ∏ (2 - ζ_j - ζ_j⁻¹)`; evaluating at `X = ζ_j` gives `(1 - ζ_j)^{2n+2} = x² ζ_j P(ζ_j)`,
and `ζ_j P(ζ_j) ≠ 0` since otherwise `ζ_j = 1` and `P(1) ≠ 0`.
Credit: @yhay81
-/

open Polynomial OMA.S_mo_217725

private theorem eval_zero_eulerian (r : ℕ) : (eulerian r).eval 0 = 1 := by
  induction r with
  | zero => simp [eulerian]
  | succ r ih => simp [eulerian, ih]

private theorem eval_one_eulerian (r : ℕ) : (eulerian r).eval 1 = (r.factorial : ℂ) := by
  induction r with
  | zero => simp [eulerian]
  | succ r ih =>
    simp only [eulerian, eval_add, eval_sub, eval_mul, eval_one, eval_C, eval_X, sub_self, mul_zero,
      zero_mul, add_zero, ih, Nat.factorial_succ]
    push_cast; ring

private theorem coeff_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (h0 : ∀ i ∈ s, (f i).coeff 0 = 1) :
    (∏ i ∈ s, f i).coeff 0 = 1 ∧ (∏ i ∈ s, f i).coeff 1 = ∑ i ∈ s, (f i).coeff 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    obtain ⟨ih0, ih1⟩ := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have ha0 := h0 a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    constructor
    · rw [Polynomial.mul_coeff_zero, ha0, ih0, one_mul]
    · rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
      simp [ha0, ih0, ih1]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_217725.main := by
  intro n x ζ hζ hfac
  set P := eulerian (2 * n + 1)
  have hP0 := eval_zero_eulerian (2 * n + 1)
  have hP1 := eval_one_eulerian (2 * n + 1)
  refine ⟨?_, ?_, ?_⟩
  · -- coefficient of X
    have h := congrArg (fun p : ℂ[X] => p.coeff 1) hfac
    have hq := (coeff_prod Finset.univ (fun j => (1 - C (ζ j) * X) * (1 - C (ζ j)⁻¹ * X))
      (fun j _ => by simp [Polynomial.mul_coeff_zero])).2
    have hl := (coeff_prod (Finset.range (2 * n + 2)) (fun _ => (1 - X : ℂ[X]))
      (fun _ _ => by simp)).2
    rw [Finset.prod_const, Finset.card_range] at hl
    rw [hq, coeff_sub, hl, mul_comm (C (x ^ 2)), mul_assoc, coeff_X_mul, coeff_C_mul,
      coeff_zero_eq_eval_zero, show P.eval 0 = 1 from hP0] at h
    have hj : ∀ j, ((1 - C (ζ j) * X) * (1 - C (ζ j)⁻¹ * X)).coeff 1 = -(ζ j + (ζ j)⁻¹) := by
      intro j
      rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
      simp [Polynomial.coeff_one]
    simp only [hj, Finset.sum_const, Finset.card_range, coeff_sub, coeff_one, coeff_X] at h
    simp at h
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h
    rw [nsmul_eq_mul]
    push_cast at h ⊢
    linear_combination -h
  · have h := congrArg (fun p : ℂ[X] => p.eval 1) hfac
    simp only [eval_sub, eval_pow, eval_one, eval_X, sub_self, eval_mul, eval_C, eval_prod,
      zero_pow (by omega : 2 * n + 2 ≠ 0), zero_sub, mul_one] at h
    rw [hP1] at h
    have hfact : ((2 * n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have hprod : ∏ j, (1 - ζ j) * (1 - (ζ j)⁻¹) = (-1) ^ (n + 1) * ∏ j, (ζ j + (ζ j)⁻¹ - 2) := by
      rw [show (-1 : ℂ) ^ (n + 1) = ∏ _j : Fin (n + 1), (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      have := hζ j
      field_simp
      ring
    rw [hprod] at h
    rw [eq_div_iff hfact]
    linear_combination -h
  · intro j
    have h := congrArg (fun p : ℂ[X] => p.eval (ζ j)) hfac
    simp only [eval_sub, eval_pow, eval_one, eval_X, eval_mul, eval_C, eval_prod] at h
    have hz : ∏ i, (1 - ζ i * ζ j) * (1 - (ζ i)⁻¹ * ζ j) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [inv_mul_cancel₀ (hζ j), sub_self, mul_zero]
    rw [hz] at h
    have hne : ζ j * P.eval (ζ j) ≠ 0 := by
      intro h0
      have : (1 - ζ j) ^ (2 * n + 2) = 0 := by linear_combination h + x ^ 2 * h0
      have h1 : ζ j = 1 := by
        have := pow_eq_zero_iff (n := 2 * n + 2) (by omega) |>.1 this
        linear_combination -this
      rw [h1, one_mul, show P.eval 1 = _ from hP1] at h0
      exact (Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne') h0
    refine ⟨hne, ?_⟩
    rw [eq_div_iff hne]
    linear_combination -h
