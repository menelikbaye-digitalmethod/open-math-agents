import Mathlib

/-!
# Five-list-colorability of toroidal graphs

Source: https://arxiv.org/html/2407.18800.
The graph is drawn on the product of two circles. Each edge is a simple
arc between its endpoint vertices, with interior disjoint from every
vertex and every other edge interior. Use natural numbers for the
colors since a finite family of lists has only finitely many colors.
-/

namespace OMA.S_arxiv_2407_18800

abbrev Torus := Circle × Circle

def Toroidal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (pos : Fin n → Torus) (arc : G.edgeSet → C(unitInterval, Torus)),
    Function.Injective pos ∧
    (∀ e, Function.Injective (arc e) ∧ Sym2.map pos e.val = s(arc e 0, arc e 1)) ∧
    (∀ e (t : unitInterval), (t : ℝ) ∈ Set.Ioo 0 1 → ∀ v, arc e t ≠ pos v) ∧
    (∀ e f, e ≠ f → ∀ s t : unitInterval,
      (s : ℝ) ∈ Set.Ioo 0 1 → (t : ℝ) ∈ Set.Ioo 0 1 → arc e s ≠ arc f t)

def ListColorable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ L : Fin n → Finset ℕ, (∀ v, (L v).card = k) →
    ∃ c : Fin n → ℕ, (∀ v, c v ∈ L v) ∧ (∀ u v, G.Adj u v → c u ≠ c v)

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Toroidal G →
      (ListColorable G 5 ↔ G.Colorable 5) := by
  sorry

end OMA.S_arxiv_2407_18800
