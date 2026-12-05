import Mathlib

/-!
# Intersection of pencils in R^2

Source: https://mathoverflow.net/questions/73734
Credit: @chalu72

The question (posed by Sukhada Fadnavis): consider `9n` pencils through non-collinear points
`p_1, ..., p_{9n}` in the plane, each consisting of at most `n` concurrent lines. Define the
intersection `S` of these pencils to be the set of points which lie on at least one line in each
of the `9n` pencils. Is it true that `|S|` is `O(n)`?

`main` is the affirmative answer: there is a constant `C` with `|S| ≤ C * n` for every `n` and
every such configuration.

Reading of the source:
* the points `p_1, ..., p_{9n}` are distinct, and non-collinear means that they do not all lie on
  one line (if they did, the common line could belong to every pencil and `S` would be infinite);
* pencil `i` is a finite set `L i` of at most `n` lines, all passing through `p_i`;
* the size of `S` is taken in `ℕ∞`, so that an infinite `S` would violate the bound.

The page has no answer. In a comment the asker says that `n` pencils instead of `9n` would also be
good, and describes `n` pencils of `n` lines each with `|S| = 2n`.
-/

namespace OMA.S_mo_73734

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main :
    ∃ C : ℕ, ∀ (n : ℕ) (p : Fin (9 * n) → Plane)
      (L : Fin (9 * n) → Finset (AffineSubspace ℝ Plane)),
      Function.Injective p →
      ¬ Collinear ℝ (Set.range p) →
      (∀ i, (L i).card ≤ n ∧ ∀ l ∈ L i, Module.finrank ℝ l.direction = 1 ∧ p i ∈ l) →
      {x : Plane | ∀ i, ∃ l ∈ L i, x ∈ l}.encard ≤ ((C * n : ℕ) : ℕ∞) := by
  sorry

end OMA.S_mo_73734
