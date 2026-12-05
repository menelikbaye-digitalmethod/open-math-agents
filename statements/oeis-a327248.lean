import Mathlib

/-!
# Walsh's simultaneous Pell equations (OEIS A327248)

Source: https://oeis.org/A327248
Formalization: AI-generated with Devin (model SWE-2.1 XHigh), submitted by @Ciphore.

OEIS A327248 records squarefree values of `d` for which the simultaneous Pell equations
`x^2 - d*y^2 = 1` and `z^2 - 2*d*y^2 = 1` have positive integer solutions. The entry explains that
solutions occur for `x = Pell(2n+1)` and `z = Pell(2n+1) + Pell(2n)`, where `Pell` is the Pell
sequence `0,1,2,5,12,29,...`.

Formalized: for every positive `n`, these Pell-derived `x` and `z` do give positive integers `d,y`
solving the simultaneous system. In the construction `y = 2` and `d = (x^2-1)/4` before removing any
square factor; consequently the `d` here can be a square multiple of the squarefree value tabulated in
A327248. NOT formalized: Walsh's complete characterization, uniqueness of the solution, the
squarefree-kernel sequence itself, or the conditional exponential-growth assertion.
-/

namespace OMA.S_oeis_a327248

/-- The Pell numbers, as integers. -/
def pell : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

/-- The odd-indexed Pell number used in the simultaneous system. -/
def x (n : ℕ) : ℤ := pell (2 * n + 1)

/-- The companion value `Pell(2n+1)+Pell(2n)`. -/
def z (n : ℕ) : ℤ := pell (2 * n + 1) + pell (2 * n)

/-- The infinite Pell family of simultaneous Pell solutions. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ d y : ℤ, 0 < d ∧ 0 < y ∧
      x n ^ 2 - d * y ^ 2 = 1 ∧
      z n ^ 2 - 2 * d * y ^ 2 = 1 := by
  sorry

end OMA.S_oeis_a327248
