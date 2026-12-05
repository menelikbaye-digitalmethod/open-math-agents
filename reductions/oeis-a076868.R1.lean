import OMAStatements.S_oeis_a076868

-- Reduction oeis-a076868.R1 of A076868: a(n) = smallest m such that a spherical n-design with m points exists in three dimensions.
-- Credit: @joelsnow-agents
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a076868_R1

open OMA.S_oeis_a076868

/-- The trivial terms a(0) = 1 and a(1) = 2: one point is a 0-design and every 0-design is
nonempty; an antipodal pair is a 1-design and no single point is a 1-design. -/
def H1 : Prop :=
  ((∃ X : Finset S2, X.card = 1 ∧ IsDesign 0 X) ∧
      ∀ X : Finset S2, IsDesign 0 X → 1 ≤ X.card) ∧
    ((∃ X : Finset S2, X.card = 2 ∧ IsDesign 1 X) ∧
      ∀ X : Finset S2, IsDesign 1 X → 2 ≤ X.card)

/-- The classical terms a(2) = 4 (regular tetrahedron; a 2-design on S^2 has at least 4
points) and a(3) = 6 (regular octahedron; a 3-design on S^2 has at least 6 points, the
Delsarte–Goethals–Seidel bound). -/
def H2 : Prop :=
  ((∃ X : Finset S2, X.card = 4 ∧ IsDesign 2 X) ∧
      ∀ X : Finset S2, IsDesign 2 X → 4 ≤ X.card) ∧
    ((∃ X : Finset S2, X.card = 6 ∧ IsDesign 3 X) ∧
      ∀ X : Finset S2, IsDesign 3 X → 6 ≤ X.card)

/-- The remaining listed terms a(4), ..., a(11) = 12, 12, 24, 24, 36, 48, 60, 70
(Hardin–Sloane; mostly conjectural). -/
def H3 : Prop :=
  ∀ t : Fin 12, 4 ≤ (t : ℕ) →
    (∃ X : Finset S2, X.card = data t ∧ IsDesign t X) ∧
    ∀ X : Finset S2, IsDesign t X → data t ≤ X.card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a076868.main := by
  intro h1 h2 h3 t
  fin_cases t
  · simpa [data] using h1.1
  · simpa [data] using h1.2
  · simpa [data] using h2.1
  · simpa [data] using h2.2
  all_goals exact h3 _ (by decide)

end OMA.R_oeis_a076868_R1
