import Mathlib

/-!
# Christoffel-Darboux identity for the Hermite polynomials

The question quotes the Christoffel-Darboux identity for the (physicists')
Hermite polynomials,
`sum_{k=0}^n H_k(x) H_k(y) / (2^k k!) = (H_{n+1}(x) H_n(y) - H_n(x) H_{n+1}(y)) / (2^{n+1} n! (x - y))`,
and asks for an extension with phases `i^k`.

Formalized here: only the identity quoted in the question (for all `n` and all real
`x ≠ y`), not the requested generalization with phases `i^k`.
The Hermite polynomials are defined by the standard recurrence
`H_0 = 1`, `H_1 = 2x`, `H_{k+2} = 2x H_{k+1} - 2(k+1) H_k`.

Source: https://mathoverflow.net/questions/91232

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_91232

/-- Physicists' Hermite polynomials evaluated at a real point, via the three-term recurrence. -/
def hermiteH : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | (n + 2), x => 2 * x * hermiteH (n + 1) x - 2 * ((n : ℝ) + 1) * hermiteH n x

/-- Sanity controls: `H_2 = 4x^2 - 2`, `H_3 = 8x^3 - 12x`. -/
example (x : ℝ) : hermiteH 2 x = 4 * x ^ 2 - 2 := by
  simp [hermiteH]; ring

example (x : ℝ) : hermiteH 3 x = 8 * x ^ 3 - 12 * x := by
  simp [hermiteH]; ring

theorem main : ∀ (n : ℕ) (x y : ℝ), x ≠ y →
    ∑ k ∈ Finset.range (n + 1),
        hermiteH k x * hermiteH k y / (2 ^ k * (Nat.factorial k : ℝ)) =
      (hermiteH (n + 1) x * hermiteH n y - hermiteH n x * hermiteH (n + 1) y) /
        (2 ^ (n + 1) * (Nat.factorial n : ℝ) * (x - y)) := by sorry

end OMA.S_mo_91232
