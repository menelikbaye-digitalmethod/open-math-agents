import Mathlib

/-!
# Lattice points of an affine lattice in a dyadic box

Source: https://mathoverflow.net/questions/361379
Credit: @petepp2

Let `A` be a nonsingular `n × n` integer matrix with entries bounded by `C` in absolute value, let
`b ∈ ℝⁿ`, and let `r₁, …, r_n` be integers with `r_i ≥ M ≥ 1`. Let
`L = {v ∈ ℝⁿ : (Av + b)_i ∈ r_i ℤ for all i}` and `S = ∏_i (N_i, 2N_i]` with `N_i ≥ M`. The poser
proves `|S ∩ L| ≤ (4Cn)^n ∏_i N_i / M` and asks whether `(4n)^n` can be replaced by `2^n n!`.

We state the improved bound `|S ∩ L| ≤ 2^n n! Cⁿ ∏_i N_i / M`.
-/

namespace OMA.S_mo_361379

/-- MathOverflow 361379: the improved bound holds. -/
theorem main : ∀ (n : ℕ) (M C : ℝ) (N : Fin n → ℝ) (r : Fin n → ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℝ),
    1 ≤ n → 1 ≤ M → (∀ i, M ≤ N i) → (∀ i, M ≤ r i) → (∀ i j, (|A i j| : ℝ) ≤ C) → A.det ≠ 0 →
    (({v : Fin n → ℝ | (∀ i, N i < v i ∧ v i ≤ 2 * N i) ∧
        ∀ i, ∃ z : ℤ, ((A.map (Int.cast : ℤ → ℝ)).mulVec v + b) i = r i * z}.ncard : ℕ) : ℝ) ≤
      2 ^ n * n.factorial * C ^ n * ∏ i, N i / M := by
  sorry

end OMA.S_mo_361379
