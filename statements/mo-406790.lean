import Mathlib

namespace OMA.S_mo_406790

/-- Sufficient conditions for the Besicovitch covering theorem to hold on groups of
polynomial growth. Source: https://mathoverflow.net/questions/406790

A sufficient condition, not requiring polynomial growth, is a finite coloring of the
left-invariant metric group such that two points of the same color have distance
at most the larger of their distances to the identity. Balls are closed. -/
theorem main :
    ∀ {G : Type*} [Group G] [MetricSpace G],
    (∀ a x y : G, dist (a * x) (a * y) = dist x y) →
    ∀ {k : ℕ} (color : G → Fin k),
    (∀ ⦃x y : G⦄, color x = color y →
      dist x y ≤ max (dist (1 : G) x) (dist (1 : G) y)) →
    ∀ (F : Set (G × ℕ)) (E : Finset G),
      (∀ x ∈ E, ∃ r : ℕ, (x, r) ∈ F) →
      ∃ B : Finset (G × ℕ), (∀ b ∈ B, b ∈ F ∧ b.1 ∈ E) ∧
        (∀ x ∈ E, ∃ b ∈ B, dist x b.1 ≤ (b.2 : ℝ)) ∧
        ∀ p : G, (B.filter (fun b => dist p b.1 ≤ (b.2 : ℝ))).card ≤ k := by sorry

end OMA.S_mo_406790
