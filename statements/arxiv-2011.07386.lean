import Mathlib

/-!
# No walk to infinity on the primes of `ℤ[√2]`

Source: https://arxiv.org/abs/2011.07386
Credit: @jarrettbranch

In analogy with the Gaussian moat problem, the paper models walks on the primes of `ℤ[√2]`, which
cluster near the asymptotes `y = ± x/√2`, and states: *we conjecture that there is no walk to
infinity on `ℤ[√2]` primes with steps of bounded length.*

Conventions:
* `a + b√2 ∈ ℤ√2` (Mathlib's `Zsqrtd 2`) is drawn at the point `(a, b)` of the plane, and steps are
  measured in the Euclidean distance of these points. The primes are the prime elements of `ℤ√2`.
* A walk to infinity with steps of length `≤ k` is an injective sequence of primes whose consecutive
  terms are at distance `≤ k` (injectivity forces it to leave every bounded region).
* `main` states that for no `k` is there such a walk.
-/

namespace OMA.S_arxiv_2011_07386

/-- The squared Euclidean distance between the points of `z` and `w`. -/
def dist2 (z w : ℤ√2) : ℤ := (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2

/-- The conjecture of arXiv:2011.07386. -/
theorem main : ∀ k : ℕ, ¬ ∃ s : ℕ → ℤ√2, Function.Injective s ∧ (∀ n, Prime (s n)) ∧
    ∀ n, dist2 (s (n + 1)) (s n) ≤ (k : ℤ) ^ 2 := by
  sorry

end OMA.S_arxiv_2011_07386
