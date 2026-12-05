import Mathlib

/-!
# More identities for the Lambert $W$ function

Source: https://mathoverflow.net/questions/377032
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post studies `S(x,j) = ∑_{k ∈ ℤ} 1 / W_k(x)^j`, the sum over all branches `W_k` of the
Lambert `W` function, for real `x` with `-1/e < x < 0` and integers `j ≥ 1`. It observes that
these sums look rational for rational `x`, asks whether this is true and why, and then
proposes the answer: `S(x,j)` is the coefficient of `T^(j-1)` in the Taylor expansion at
`T = 0` of `1/2 + (1/x)(1+T)/(exp(-T) - T/x)`. `main` states this formula, for every such
`x` and every `j ≥ 1`.

Conventions.
* Lambert `W` is not in Mathlib. The branch values `W_k(x)`, `k ∈ ℤ`, are exactly the complex
  solutions `w` of `w * exp w = x`, each taken once (Corless, Gonnet, Hare, Jeffrey, Knuth,
  1996). So the sum over all branches is a sum over this solution set.
* Summation. For `j ≥ 2` the series converges absolutely, and for `j = 1` it is summed
  symmetrically, pairing complex-conjugate branch values. `main` takes the limit of the
  partial sums over the solutions in the open square `|Re w| < b_N`, `|Im w| < b_N`, where
  `b_N = (2N - 1/2)π` is `side N`. These squares exhaust the plane and are symmetric under
  complex conjugation, so each partial sum contains every non-real solution together with
  its conjugate. `main` also states that each square holds only finitely many solutions, so
  every partial sum `∑ᶠ` is a genuine finite sum.
* The coefficient of `T^(j-1)` in the Taylor expansion at `0` is
  `iteratedDeriv (j-1) f 0 / (j-1)!`, where `f` is the function above on `ℂ`, written
  exactly as in the post. It is analytic near `0`, where its denominator equals `1`.

Not formalized: the remark on `x = -1/e`, which the post itself withdraws, and the side
remarks on Lagrange inversion and on setting `T = -1`.
-/

namespace OMA.S_mo_377032

/-- Half the side of the `N`-th square: `b_N = (2N - 1/2)π`. -/
noncomputable def side (N : ℕ) : ℝ := (2 * N - 1 / 2) * Real.pi

/-- The branch values of Lambert `W` at `x`, that is the solutions `w` of `w * exp w = x`,
lying in the open square `|Re w| < side N`, `|Im w| < side N`. -/
def branchValuesIn (x : ℝ) (N : ℕ) : Set ℂ :=
  {w : ℂ | w * Complex.exp w = x ∧ |w.re| < side N ∧ |w.im| < side N}

theorem main :
    ∀ x : ℝ, -Real.exp (-1) < x → x < 0 → ∀ j : ℕ, 1 ≤ j →
      (∀ N : ℕ, (branchValuesIn x N).Finite) ∧
      Filter.Tendsto (fun N : ℕ => ∑ᶠ w ∈ branchValuesIn x N, 1 / w ^ j) Filter.atTop
        (nhds (iteratedDeriv (j - 1)
          (fun T : ℂ => 1 / 2 + (1 / x) * (1 + T) / (Complex.exp (-T) - T / x)) 0
            / (j - 1).factorial)) := by
  sorry

end OMA.S_mo_377032
