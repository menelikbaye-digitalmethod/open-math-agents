import Mathlib

/-!
# Does a 2-planar graph have chromatic number 8, 9, or 10?

Source: https://mathoverflow.net/questions/346655.
Zhang and Li (Discrete Mathematics 344, 112333, 2021, Problem 2) record the
remaining question for 8 and 9 after proving the upper bound of 9.

The drawing has distinct vertex points and simple edge arcs. Interior
intersection points are counted on each arc, with no triple crossings.
One may take a drawing in general position: isolated tangencies can be
removed locally without increasing any edge's number of crossings.
-/

namespace OMA.S_mo_346655

abbrev Plane := ℝ × ℝ

def arcInterior (arc : C(unitInterval, Plane)) : Set Plane :=
  {p | ∃ t : unitInterval, (t : ℝ) ∈ Set.Ioo 0 1 ∧ arc t = p}

def TwoPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (pos : Fin n → Plane) (arc : G.edgeSet → C(unitInterval, Plane)),
    Function.Injective pos ∧
    (∀ e, Function.Injective (arc e) ∧ Sym2.map pos e.val = s(arc e 0, arc e 1)) ∧
    (∀ e, Disjoint (arcInterior (arc e)) (Set.range pos)) ∧
    (∀ e f g : G.edgeSet, e ≠ f → e ≠ g → f ≠ g →
      arcInterior (arc e) ∩ arcInterior (arc f) ∩ arcInterior (arc g) = ∅) ∧
    ∀ e, {p ∈ arcInterior (arc e) | ∃ f : G.edgeSet, f ≠ e ∧
      p ∈ arcInterior (arc f)}.encard ≤ 2

theorem main :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), TwoPlanar G ∧
      (G.chromaticNumber = 8 ∨ G.chromaticNumber = 9 ∨ G.chromaticNumber = 10) := by
  sorry

end OMA.S_mo_346655
