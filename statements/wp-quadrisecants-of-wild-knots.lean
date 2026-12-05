import Mathlib

namespace OMA.S_wp_quadrisecants_of_wild_knots

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A tame knot admits an ambient homeomorphism taking it to a polygonal knot. -/
def IsTame (K : Set Space) : Prop :=
  ∃ (h : Space ≃ₜ Space) (n : ℕ) (a b : Fin n → Space),
    h '' K = ⋃ i, segment ℝ (a i) (b i)

/-- Four distinct collinear knot points determine the secant and its two middle points. -/
def quadrisecants (K : Set Space) : Set (Finset Space) :=
  {Q | Q.card = 4 ∧ (↑Q : Set Space) ⊆ K ∧ Collinear ℝ (↑Q : Set Space)}

/-- Kuperberg's conjecture on quadrisecants of wild knots. -/
theorem main :
    ∀ k : Circle → Space, Topology.IsEmbedding k →
      ¬ IsTame (Set.range k) → (quadrisecants (Set.range k)).Infinite := by
  sorry

end OMA.S_wp_quadrisecants_of_wild_knots
