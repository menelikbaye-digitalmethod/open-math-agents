import OMAReductions.R_OeisA69191_conjecture_2_R1
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Polynomial
open scoped BigOperators

namespace OMA.R_OeisA69191_conjecture_2_R1_H1_R1

open OeisA69191

/-- The prime-sum matrix is nonsingular. -/
def H1 : Prop :=
  ∀ n : ℕ, 24 ≤ n → (primeMatrix ℚ n).det ≠ 0

/-- The even and odd coefficient polynomials are coprime over the rationals. -/
def H2 : Prop :=
  ∀ n : ℕ, 24 ≤ n →
    let p := (primeMatrix ℚ n).charpoly
    IsCoprime
      (∑ k ∈ Finset.range (p.natDegree / 2 + 1), C (p.coeff (2 * k)) * X ^ k)
      (∑ k ∈ Finset.range (p.natDegree / 2 + 1), C (p.coeff (2 * k + 1)) * X ^ k)

private theorem sum_parity {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    (∑ j ∈ Finset.range (2 * n), f j) =
      (∑ j ∈ Finset.range n, f (2 * j)) + ∑ j ∈ Finset.range n, f (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ac_rfl

private theorem aeval_parity (p : ℚ[X]) (x : ℝ) :
    let even := ∑ k ∈ Finset.range (p.natDegree / 2 + 1), C (p.coeff (2 * k)) * X ^ k
    let odd := ∑ k ∈ Finset.range (p.natDegree / 2 + 1), C (p.coeff (2 * k + 1)) * X ^ k
    aeval x p = aeval (x ^ 2) even + x * aeval (x ^ 2) odd := by
  dsimp only
  let m := p.natDegree / 2 + 1
  have hdeg : p.natDegree < 2 * m := by dsimp [m]; omega
  calc
    aeval x p =
        ∑ j ∈ Finset.range (2 * m), (algebraMap ℚ ℝ) (p.coeff j) * x ^ j := by
      conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hdeg]
      simp
    _ = (∑ j ∈ Finset.range m, (algebraMap ℚ ℝ) (p.coeff (2 * j)) * x ^ (2 * j)) +
        ∑ j ∈ Finset.range m, (algebraMap ℚ ℝ) (p.coeff (2 * j + 1)) * x ^ (2 * j + 1) :=
      sum_parity _ _
    _ = _ := by
      simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Finset.mul_sum, pow_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ, pow_mul]
      ring

theorem main : H1 → H2 → OMA.R_OeisA69191_conjecture_2_R1.H1 := by
  intro hdet hcop n hn x hplus hminus
  let A := primeMatrix ℚ n
  let p := A.charpoly
  let even := ∑ k ∈ Finset.range (p.natDegree / 2 + 1), C (p.coeff (2 * k)) * X ^ k
  let odd := ∑ k ∈ Finset.range (p.natDegree / 2 + 1), C (p.coeff (2 * k + 1)) * X ^ k
  have hmap : A.map (algebraMap ℚ ℝ) = primeMatrix ℝ n := by
    ext i j
    by_cases hp : Nat.Prime (i.val + j.val + 2) <;> simp [A, primeMatrix, hp]
  have heval (y : ℝ) : aeval y p = (primeMatrix ℝ n).charpoly.eval y := by
    rw [aeval_def, eval₂_eq_eval_map]
    simp only [p, ← Matrix.charpoly_map, hmap]
  have hx := (heval x).trans hplus.eq_zero
  have hneg := (heval (-x)).trans hminus.eq_zero
  have hx0 : x ≠ 0 := by
    intro h
    subst x
    have hc : (p.coeff 0 : ℝ) = 0 := by simpa [aeval_def] using hx
    have hc' : A.charpoly.coeff 0 = 0 := by exact_mod_cast hc
    exact hdet n hn (by rw [Matrix.det_eq_sign_charpoly_coeff A, hc', mul_zero])
  rw [aeval_parity] at hx hneg
  rw [neg_sq] at hneg
  change aeval (x ^ 2) even + x * aeval (x ^ 2) odd = 0 at hx
  change aeval (x ^ 2) even + (-x) * aeval (x ^ 2) odd = 0 at hneg
  have he : aeval (x ^ 2) even = 0 := by linarith
  have ho : aeval (x ^ 2) odd = 0 := by
    have h : x * aeval (x ^ 2) odd = 0 := by linarith
    exact (mul_eq_zero.mp h).resolve_left hx0
  obtain ⟨a, b, hab⟩ := hcop n hn
  change a * even + b * odd = 1 at hab
  have h := congrArg (aeval (x ^ 2) : ℚ[X] →ₐ[ℚ] ℝ) hab
  simp only [map_add, map_mul, he, ho, mul_zero, add_zero, map_one, zero_ne_one] at h

end OMA.R_OeisA69191_conjecture_2_R1_H1_R1
