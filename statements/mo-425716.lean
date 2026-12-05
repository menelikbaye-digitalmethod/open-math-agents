import Mathlib

/-!
# Relative totient function: the primorial example
Let `φ(n, x)` be the number of integers in `[1, x]` coprime to `n`. The question asks whether
`φ(n, x) / φ(n) ≥ c₂ x / n` holds once `x ≥ c₁ log n`, and remarks that if `c₁` is too small one
can take `n` to be the product of the first `k` primes and `x` the `k`-th prime to see that
it fails. This file formalizes only the counting fact behind that remark: for every prime `p`,
with `n = p#` the product of all primes `≤ p` (the first `k` primes, `p` the `k`-th) and
`x = p`, the only integer in `[1, p]` coprime to `n` is `1`, i.e. `φ(p#, p) = 1`.
The question itself (existence of `c₁, c₂`) is not claimed.

Source: https://mathoverflow.net/questions/425716

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_425716

/-- `φ(n, x)`: the number of elements of `[1, x]` coprime to `n`. -/
def relTot (n x : ℕ) : ℕ := ((Finset.Icc 1 x).filter (fun m => Nat.Coprime n m)).card

theorem main : ∀ p : ℕ, p.Prime → relTot (primorial p) p = 1 := by sorry

end OMA.S_mo_425716
