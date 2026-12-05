import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# MathOverflow 509799: On two conditions on a bilinear form over F_2

Let k be a positive integer. Let n and m be positive integers with m roughly log_2 n,
let V be an n-dimensional vector space over F_2, let W be an m-dimensional vector space
over F_2. Let q : V -> W be a quadratic map with associated alternating bilinear form
B(v, w) = q(v + w) + q(v) + q(w). Assume:
1. For every subspace U of V with dim U >= n / k, dim(span(B(U, U))) >= m * (1 - 1 / k).
2. For every basis v_1, ..., v_n of V, there exist i != j with q(v_i + v_j) = 0.

Does such (V, W, q) exist for every k and arbitrarily large n?
-/

namespace OMA.S_mo_509799

theorem main :
    ∀ k : ℕ, 1 ≤ k →
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
        ∀ N : ℕ, ∃ (n m : ℕ), N ≤ n ∧ 1 ≤ m ∧
          c * Real.logb 2 n ≤ m ∧ (m : ℝ) ≤ C * Real.logb 2 n ∧
          ∃ (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
            (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)),
            (∀ v w, B v w = q (v + w) + q v + q w) ∧
            (∀ U : Submodule (ZMod 2) (Fin n → ZMod 2),
              (n : ℝ) / k ≤ Module.finrank (ZMod 2) U →
              (m : ℝ) * (1 - 1 / (k : ℝ)) ≤
                Module.finrank (ZMod 2)
                  (Submodule.span (ZMod 2) {z | ∃ u ∈ U, ∃ w ∈ U, B u w = z})) ∧
            (∀ b : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2),
              ∃ i j : Fin n, i ≠ j ∧ q (b i + b j) = 0) := by
  sorry

end OMA.S_mo_509799
