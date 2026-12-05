import Mathlib

/-!
# OEIS A071900: orthogonal n X n matrices modulo 8 (one quarter of their number)

Source: https://oeis.org/A071900
Credit: Sudharsan Rajendiran

A071900(n) is 1/4 times the number of `n X n` matrices `M` with entries in `0..7` such that
`M M' mod 8 = I`, where `M'` is the transpose of `M` and `I` is the `n X n` identity matrix.
A071303(n) is 1/2 times the number of `n X n` matrices `M` with entries in `0..3` such that
`M M' mod 4 = I`. Michel Marcus conjectured (Nov 2022) that
`A071900(n) = 2^(n(n-1)/2) * A071303(n)` for `n ≥ 1`.

Conventions: a matrix with entries in `0..k-1` taken modulo `k` is a `Matrix (Fin n) (Fin n) (ZMod k)`,
and `M M' mod k = I` becomes `M * Mᵀ = 1` in `ZMod k`. Both sequences are defined as rationals
(the count divided by 4, resp. 2), so no integrality is presupposed.
-/

namespace OMA.S_oeis_a071900

/-- The number of `n X n` matrices `M` over `ZMod k` with `M * Mᵀ = 1`. -/
def orthCount (k n : ℕ) [NeZero k] : ℕ :=
  (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod k) => M * M.transpose = 1).card

/-- A071900(n): 1/4 times the number of `n X n` matrices over `ZMod 8` with `M * Mᵀ = 1`. -/
def a (n : ℕ) : ℚ := (orthCount 8 n : ℚ) / 4

/-- A071303(n): 1/2 times the number of `n X n` matrices over `ZMod 4` with `M * Mᵀ = 1`. -/
def b (n : ℕ) : ℚ := (orthCount 4 n : ℚ) / 2

theorem main : ∀ n : ℕ, 1 ≤ n → a n = 2 ^ (n * (n - 1) / 2) * b n := by
  sorry

end OMA.S_oeis_a071900
