import Mathlib

/-!
# Is every planar point set the projection of a neighborly 4-polytope?

Source: https://mathoverflow.net/questions/195905
Credit: @petepp2

For every finite set of points `(x_i, y_i)` in the plane, are there `z_i, w_i` such that the
points `(x_i, y_i, z_i, w_i)` are the vertices of a neighborly 4-polytope, i.e. a 4-dimensional
convex polytope in which every pair of vertices spans an edge?

We encode: the lifted points affinely span `ℝ⁴`, and for every pair `i ≠ j` some linear
functional is maximized over the lifted points exactly at the `i`-th and `j`-th point. (This
makes every pair an edge; it also forces the lifted points to be distinct vertices.) A
neighborly 4-polytope has at least five vertices, so we assume `n ≥ 5`.
-/

namespace OMA.S_mo_195905

/-- The lift of the planar point `p` with extra coordinates `z, w`. -/
def lift (p : ℝ × ℝ) (z w : ℝ) : Fin 4 → ℝ := ![p.1, p.2, z, w]

/-- MathOverflow 195905: every planar set of at least five points lifts to the vertex set of a
neighborly 4-polytope. -/
theorem main : ∀ (n : ℕ) (p : Fin n → ℝ × ℝ), 5 ≤ n → Function.Injective p →
    ∃ z w : Fin n → ℝ,
      affineSpan ℝ (Set.range fun i => lift (p i) (z i) (w i)) = ⊤ ∧
      ∀ i j : Fin n, i ≠ j → ∃ c : Fin 4 → ℝ,
        (∑ t, c t * lift (p i) (z i) (w i) t = ∑ t, c t * lift (p j) (z j) (w j) t) ∧
        ∀ k : Fin n, k ≠ i → k ≠ j →
          ∑ t, c t * lift (p k) (z k) (w k) t < ∑ t, c t * lift (p i) (z i) (w i) t := by
  sorry

end OMA.S_mo_195905
