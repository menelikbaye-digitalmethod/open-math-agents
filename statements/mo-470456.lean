import Mathlib

/-!
# Chromatic number of the crossed-coordinate graph product

Source: https://mathoverflow.net/questions/470456

An undirected edge between distinct pairs (a,b) and (c,d) is present
if a and d or b and c are adjacent in the union of the two factors.
Applying that same rule to a pair and itself creates a self-loop whenever
the union has an edge, making a proper coloring impossible under that
convention.
For any proper partition of that union into k labeled color classes,
the number k plus the number of pairs whose labels increase is an
upper bound. It is exact when the union is complete multipartite and
all classes occur. In particular, with part sizes nᵢ this gives the
exact value k + ∑ᵢ<ⱼ nᵢ nⱼ and shows that even two bipartite factors
can yield arbitrarily large chromatic number.
-/

namespace OMA.S_mo_470456

open SimpleGraph

def rawAdjacent {V : Type} (G H : SimpleGraph V) (x y : V × V) : Prop :=
  (G ⊔ H).Adj x.1 y.2 ∨ (G ⊔ H).Adj x.2 y.1

def crossed {V : Type} (G H : SimpleGraph V) : SimpleGraph (V × V) where
  Adj x y := x ≠ y ∧ rawAdjacent G H x y
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm, h.2.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)⟩
  loopless := by constructor; intro x h; exact h.1 rfl

noncomputable def colorBound {V : Type} (k : ℕ) (c : V → Fin k) : ℕ :=
  k + Nat.card {x : V × V // c x.1 < c x.2}

theorem main :
    ∀ (V : Type) [Fintype V] (G H : SimpleGraph V),
      ((∃ x, rawAdjacent G H x x) ↔ ∃ a b, (G ⊔ H).Adj a b) ∧
      ((∃ (k : ℕ) (f : V × V → Fin k),
        ∀ x y, rawAdjacent G H x y → f x ≠ f y) ↔ ¬ ∃ a b, (G ⊔ H).Adj a b) ∧
      (G ⊔ H).chromaticNumber ≤ (crossed G H).chromaticNumber ∧
      (∀ (k : ℕ) (c : V → Fin k),
        (∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) →
        (crossed G H).chromaticNumber ≤ colorBound k c) ∧
      ∀ (k : ℕ) (c : V → Fin k), Function.Surjective c →
        (∀ x y, (G ⊔ H).Adj x y ↔ c x ≠ c y) →
        (crossed G H).chromaticNumber = colorBound k c := by
  sorry

end OMA.S_mo_470456
