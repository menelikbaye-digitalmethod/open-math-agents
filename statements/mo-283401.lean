import Mathlib

/-!
# Min-cost maximum-cardinality fractional assignment rounding

Source: https://mathoverflow.net/questions/283401
Credit: @jaredwilder

READING CHOICES:
- A finite bipartite graph is encoded by its finite edge set E inside A times B.
- The fractional assignment x has coefficients between zero and one, and edge weights are nonnegative reals.
- The half-to-one degree constraint applies to vertices of A only, precisely as in the source, and imposes no restrictions at vertices of B.
- A zero-one mapping y on the edges is represented equivalently by the subset F where it equals one.
- The integer number of selected edges is the natural floor of the total fractional edge mass.
- The cost of selected edges cannot exceed the given fractional assignment cost, with no approximation factor.
-/

namespace OMA.S_mo_283401

universe u v

/-- Every fractional incomplete assignment on a finite weighted bipartite graph
admits a zero-one assignment of the floored total size and no greater cost,
with at most one selected edge incident to each left vertex. -/
theorem main :
    ∀ (A : Type u) (B : Type v) [Fintype A] [Fintype B]
      [DecidableEq A] [DecidableEq B] (E : Finset (A × B))
      (w x : A × B → ℝ),
      (∀ e ∈ E, 0 ≤ w e) →
      (∀ e ∈ E, 0 ≤ x e) →
      (∀ e ∈ E, x e ≤ 1) →
      (∀ a : A, (1 / 2 : ℝ) ≤ ∑ e ∈ E.filter (fun e => e.1 = a), x e ∧
        (∑ e ∈ E.filter (fun e => e.1 = a), x e) ≤ 1) →
      ∃ F : Finset (A × B), F ⊆ E ∧
        (∀ a : A, (F.filter (fun e => e.1 = a)).card ≤ 1) ∧
        F.card = Nat.floor (∑ e ∈ E, x e) ∧
        (∑ e ∈ F, w e) ≤ ∑ e ∈ E, x e * w e := by
  sorry

end OMA.S_mo_283401
