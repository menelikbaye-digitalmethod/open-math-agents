import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Choose.Basic

/-!
# Fractional integrals and $\sum f(n) n^x$

Source: https://mathoverflow.net/questions/440333
Credit: @yhay81

The only answer introduces the operator `H[f](s) = f(s) + f(s+1) + f(s+2) + ⋯` and its
iterates `H^k`, and states two formulas:

* (A) "in general" `H^k[f](s) = ∑_{n ≥ 0} binom(n+1, k-1) f(s+n)`;
* (B) `∑_{n ≥ 1} n^2 f(n) = (2 H^3[f] - H^2[f] + H^1[f])` at `s = 0`.

Both are false. The correct kernel in (A) is `binom(n+k-1, k-1)` (the two agree only for
`k ≤ 2`), and the correct combination in (B) is `2 H^3 - 3 H^2 + H^1`.

Stated here: that both formulas fail, already for functions `f : ℕ → ℝ` with finite support
(so that every sum is a finite sum) and `k ≥ 1`. The answer's `f` is a function of a real
variable, but `H^k[f]` at a natural number `s` only uses the values of `f` at natural numbers,
so these are special cases of the answer's formulas. `H` is defined below with `tsum`, and the
sum in (B) is taken over all `n ≥ 0` (the term `n = 0` vanishes).

Not stated here: the question about fractional derivatives in the Euler–Maclaurin formula,
and the corrected formulas.
-/

namespace OMA.S_mo_440333

/-- The answer's operator `H[f](s) = f(s) + f(s+1) + f(s+2) + ⋯`. -/
noncomputable def H (f : ℕ → ℝ) (s : ℕ) : ℝ := ∑' n : ℕ, f (s + n)

/-- Neither of the answer's formulas (A) and (B) holds for all finitely supported `f`. -/
theorem main :
    ¬ (∀ f : ℕ → ℝ, (Function.support f).Finite → ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ,
        H^[k] f s = ∑' n : ℕ, ((n + 1).choose (k - 1) : ℝ) * f (s + n)) ∧
      ¬ (∀ f : ℕ → ℝ, (Function.support f).Finite →
        ∑' n : ℕ, (n : ℝ) ^ 2 * f n = 2 * H^[3] f 0 - H^[2] f 0 + H f 0) := by
  sorry

end OMA.S_mo_440333
