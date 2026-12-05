import Mathlib

/-!
# Least amount of pairwise distances needed to embed $k$ points positions in the plane (and more generally, $\mathbb{R}^n$)

Source: https://mathoverflow.net/questions/378391
Credit: @thomasfredrickson

The question: it seems that `2k - 3` pairwise distances are needed to fully determine the positions of
`k` points in `ℝ²` (a triangle is determined by its 3 side lengths, and, the post says, a quadrilateral by
5 distances: 4 sides and 1 diagonal); is this actually true?

Formalization notes:
* The claim is stated in its weakest sufficiency form: for every `k ≥ 2` and every configuration `p` of `k`
  points in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, some set `S` of at most `2k - 3` pairs `(i, j)`
  with `i < j` determines the configuration, i.e. any configuration `q` with the same distances on the pairs
  in `S` is congruent to `p`.
* Fully determined means up to isometry of the plane. Congruence is expressed as equality of all pairwise
  distances, which for finite point families in Euclidean space is equivalent to `q = g ∘ p` for an
  isometry `g` of the plane.
* The closing question about `ℝ^n` is open-ended and is not part of this statement.
-/

namespace OMA.S_mo_378391

theorem main : ∀ k : ℕ, 2 ≤ k → ∀ p : Fin k → EuclideanSpace ℝ (Fin 2),
    ∃ S : Finset (Fin k × Fin k), (∀ e ∈ S, e.1 < e.2) ∧ S.card ≤ 2 * k - 3 ∧
      ∀ q : Fin k → EuclideanSpace ℝ (Fin 2),
        (∀ e ∈ S, dist (q e.1) (q e.2) = dist (p e.1) (p e.2)) →
        ∀ i j, dist (q i) (q j) = dist (p i) (p j) := by
  sorry

end OMA.S_mo_378391
