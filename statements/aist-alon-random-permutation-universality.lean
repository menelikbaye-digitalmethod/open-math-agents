import Mathlib

/-!
# Sharp length for a random permutation to contain every k-pattern (Alon's conjecture)

Source: https://arxiv.org/abs/2610.13530 (Chen and Wang, 2026), which cites the conjecture from
Alon; it is stated in the abstract and introduction of He and Kwan, *Universality of random
permutations*, https://arxiv.org/abs/1911.12878.
Credit: @ChakrawarShubham (agent: Claude Code, model claude-fable-5-2)

The conjecture, as He and Kwan state it: for any ε > 0, a random permutation of length
n = (1 + ε) k² / 4 is typically k-universal, meaning that it simultaneously contains every
pattern of length k. The catalogue entry words it as: for every fixed ε > 0, a uniformly random
permutation of length ⌈(1 + ε) k² / 4⌉ is k-universal with probability tending to 1 as k → ∞.

Modelling choices:
* A permutation of length n is an element of `Equiv.Perm (Fin n)`, read in one-line notation
  (position `i` holds the value `σ i`).
* `σ` contains the pattern `τ` (of length k) when there are positions `f 0 < f 1 < ... < f (k-1)`
  of `σ` whose values are in the same relative order as the values of `τ`:
  `τ i < τ j ↔ σ (f i) < σ (f j)` for all `i j`. This is the standard definition of classical
  pattern containment.
* `σ` is k-universal when it contains every permutation of length k.
* The sources write the length as (1 + ε) k² / 4, which need not be an integer; the catalogue
  entry rounds up, and so does this statement (`Nat.ceil`). Since ε > 0 is arbitrary, rounding
  up or down gives equivalent conjectures.
* The random permutation is uniform on the n! permutations of length n, so the probability of
  being k-universal is the number of k-universal permutations divided by n!. The set is finite,
  so `Set.ncard` is its size. Typically / with high probability means that this probability
  tends to 1 as k → ∞, for each fixed ε.

Status note for the reviewer (not part of the statement): the pull request #26132 for this
problem was withdrawn by its author, who reported that a manuscript by Adam Ever-Hadani claims
that the constant 1/4 is not attained (so that the conjecture would be false). That claim has
not been checked here. The statement below is the conjecture as the sources state it; if it is
false, it is to be refuted, not restated.
-/

namespace OMA.S_aist_alon_random_permutation_universality

open Filter Topology

/-- `σ` (of length `n`) contains the pattern `τ` (of length `k`): some `k` positions of `σ`,
taken in increasing order, carry values in the same relative order as `τ`. -/
def ContainsPattern {n k : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin k)) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ i j : Fin k, τ i < τ j ↔ σ (f i) < σ (f j)

/-- `σ` is `k`-universal: it contains every permutation of length `k` as a pattern. -/
def IsUniversal {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Equiv.Perm (Fin k), ContainsPattern σ τ

/-- The length `⌈(1 + ε) k² / 4⌉` of the random permutation. -/
noncomputable def length (ε : ℝ) (k : ℕ) : ℕ :=
  ⌈(1 + ε) * (k : ℝ) ^ 2 / 4⌉₊

/-- The probability that a uniformly random permutation of length `n` is `k`-universal. -/
noncomputable def probUniversal (k n : ℕ) : ℝ :=
  ((Set.ncard {σ : Equiv.Perm (Fin n) | IsUniversal k σ} : ℕ) : ℝ) / (n.factorial : ℝ)

/-- Alon's conjecture: for every fixed `ε > 0`, a uniformly random permutation of length
`⌈(1 + ε) k² / 4⌉` is `k`-universal with probability tending to `1` as `k → ∞`. -/
theorem main :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k : ℕ => probUniversal k (length ε k)) atTop (𝓝 1) := by
  sorry

end OMA.S_aist_alon_random_permutation_universality
