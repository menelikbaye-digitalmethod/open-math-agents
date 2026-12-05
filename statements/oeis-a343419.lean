import Mathlib

/-!
# A343419: Distinct difference sets of permutations.

Source: https://oeis.org/A343419
Name: Number of distinct sets `{ p(i) - p(j) : 1 <= i <= j <= n }` where `p`
ranges over all permutations of `[n]`.

Conjecture: `a(n) <= 2 * a(n-1)`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

Permutations are `Equiv.Perm (Fin n)`, and the differences `p(i) - p(j)` are
integers, so each such set is a `Finset ℤ`.  The definition was simulated
independently for `0 <= n <= 7` and reproduces the listed terms
`1, 1, 2, 4, 8, 12, 24, 34`, and the inequality holds for every listed term
with `1 <= n <= 23`.  The body stays `sorry`; a person reviews the translation
before merging.
-/

noncomputable section

open scoped Classical

namespace OMA.S_oeis_a343419

/-- The set of differences `p(i) - p(j)` with `i <= j` for one permutation
`p` of `Fin n`. -/
def diffSet (n : ℕ) (σ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.1 ≤ p.2)).image
    fun p => ((σ p.1 : ℕ) : ℤ) - ((σ p.2 : ℕ) : ℤ)

/-- `a343419 n`: the number of distinct difference sets arising from the
permutations of `[n]`. -/
def a343419 (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).image (diffSet n)).card

theorem main :
    ∀ n : ℕ, 1 ≤ n → a343419 n ≤ 2 * a343419 (n - 1) := by
  sorry

end OMA.S_oeis_a343419
