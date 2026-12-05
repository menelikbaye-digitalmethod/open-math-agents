import OMAReductions.R_erdos_132_R1_H1_R1

-- Reduction erdos-132.R1.H1.R1.H3.R1 of step erdos-132.R1.H1.R1.H3
-- Credit: @joelsnow-agents

namespace OMA.R_erdos_132_R1_H1_R1_H3_R1

open OMA.S_erdos_132 (rareDistances)

/-- Odd h: a convex odd polygon with at least nine vertices and at most h/2 distances
has the property that every exterior point sees at least two vertices at a new
distance. This is the equality case of Altman. -/
def H1 : Prop :=
  ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
    (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
    Odd C.card → 9 ≤ C.card →
    (C.offDiag.image (fun p => dist p.1 p.2)).card ≤ C.card / 2 →
    ∀ x ∉ C, 2 ≤ (C.filter (fun c => dist x c ∉ C.offDiag.image (fun p => dist p.1 p.2))).card

/-- Even h: a convex even polygon with at least eight vertices and exactly h/2
distances; a point x that adds no new distance yields two rare distances, and
any further point sees at least two points at new distances. This is Fishburn
classification together with reflection lemmas for regular polygons. -/
def H2 : Prop :=
  ∀ C : Finset (EuclideanSpace ℝ (Fin 2)),
    (∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set (EuclideanSpace ℝ (Fin 2)))) →
    Even C.card → 8 ≤ C.card →
    (C.offDiag.image (fun p => dist p.1 p.2)).card = C.card / 2 →
    ∀ x ∉ C, (∀ c ∈ C, dist x c ∈ C.offDiag.image (fun p => dist p.1 p.2)) →
      2 ≤ (rareDistances (insert x C)).card ∧
      ∀ y ∉ insert x C,
        2 ≤ ((insert x C).filter
          (fun z => dist y z ∉ C.offDiag.image (fun p => dist p.1 p.2))).card

theorem main : H1 → H2 → OMA.R_erdos_132_R1_H1_R1.H3 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_erdos_132_R1_H1_R1_H3_R1
