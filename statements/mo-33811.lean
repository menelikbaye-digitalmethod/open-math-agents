import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Normal sequences avoiding or hitting their own index prefixes

Source: https://mathoverflow.net/questions/33811

Given an integer base `b ≥ 2`, consider infinite sequences `s : ℕ → Fin b` of base-`b` digits.
We say that index `n : ℕ` is a self-prefix position of `s` if the `n`-th suffix
`j ↦ s (n + j)` begins with the base-`b` expansion of `n` (most-significant digit first, with
`[0]` for `n = 0`).

The question asks, for every base `b ≥ 2`:
1. Does there exist a base-`b` normal sequence `s` with NO index `n` whose `n`-th suffix starts
   with the base-`b` representation of `n`?
2. Does there exist a base-`b` normal sequence `s` with INFINITELY MANY such indices `n`?

Both answers are affirmative for every base `b ≥ 2`.

Conventions:
* Positions are `0`-indexed via `ℕ`, and digits take values in `Fin b`.
* Base-`b` normality is formalized as standard Borel normality: every finite block `w` of length
  `k ≥ 1` occurs with asymptotic frequency `b ^ (-k)`.
* The base-`b` representation of `0` is `[0]`, and for `n ≥ 1` it is `(Nat.digits b n).reverse`
  (most-significant digit first, with nonzero leading digit).
-/

namespace OMA.S_mo_33811

/-- Base-`b` representation of `n` (most-significant digit first), with `[0]` for `n = 0`. -/
def baseDigits (b n : ℕ) : List ℕ :=
  if n = 0 then [0] else (Nat.digits b n).reverse

/-- The `n`-th suffix of `s` has the base-`b` representation of `n` as a prefix. -/
def HasSelfPrefix (b : ℕ) (s : ℕ → Fin b) (n : ℕ) : Prop :=
  let d := baseDigits b n
  ∀ (j : ℕ) (hj : j < d.length), (s (n + j)).val = d[j]

/-- A sequence `s : ℕ → Fin b` is normal in base `b` if every finite block `w` of length `k ≥ 1`
occurs in `s` with asymptotic frequency `b ^ (-k)`. -/
def IsNormal (b : ℕ) (s : ℕ → Fin b) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ w : Fin k → Fin b,
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun i => ∀ j : Fin k, s (i + j.val) = w j)).card : ℝ) /
          (N : ℝ))
      Filter.atTop
      (nhds (((b : ℝ) ^ k)⁻¹))

/-- For every base `b ≥ 2`, there exists a base-`b` normal sequence with no self-prefix index `n`,
and there exists a base-`b` normal sequence with infinitely many self-prefix indices `n`. -/
theorem main :
    ∀ b : ℕ, 2 ≤ b →
      (∃ s : ℕ → Fin b, IsNormal b s ∧ ∀ n : ℕ, ¬ HasSelfPrefix b s n) ∧
      (∃ s : ℕ → Fin b, IsNormal b s ∧ Set.Infinite {n : ℕ | HasSelfPrefix b s n}) := by
  sorry

end OMA.S_mo_33811
