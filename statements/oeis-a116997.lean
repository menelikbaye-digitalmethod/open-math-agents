import Mathlib
/-
# A116997: chains iterating m -> m - (Goldbach count of m)

Source: https://oeis.org/A116997

For `m >= 4` even let `g(m)` be the number of unordered representations
of `m` as a sum of two primes, and put `f(m) = m - g(m)`.  Starting from
`2n`, iterate `f` until an odd value is reached; the entry records the
length of this chain and remarks that it has no upper bound.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state the unboundedness: for every bound `L` some chain keeps all of
its first `L` iterates even (and so continues).  An FFT-based Goldbach
count computation reproduced the early chain lengths and found chains of
length `19` already below `n = 100000`, with record lengths growing as
the range expands.  The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a116997

/-- Number of unordered representations of `m` as a sum of two primes. -/
noncomputable def goldbachCount (m : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 (m / 2)).filter
    (fun p => Nat.Prime p ∧ Nat.Prime (m - p))).card

/-- One iteration of the chain map `m -> m - g(m)`. -/
noncomputable def goldbachStep (m : ℕ) : ℕ := m - goldbachCount m

theorem main :
    ∀ L : ℕ, ∃ n : ℕ, 1 < n ∧
      ∀ k : ℕ, k < L → Even (goldbachStep ^[k] (2 * n)) := by
  sorry

end OMA.S_oeis_a116997
