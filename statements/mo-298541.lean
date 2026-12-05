import Mathlib

/-!
# Combinatorial model for twisted involutions in the symmetric group

Source: https://mathoverflow.net/questions/298541
Credit: @harryxo

The question asks for a combinatorial model of twisted involutions in the symmetric group,
analogous to the model of ordinary involutions by matchings on the complete graph.

Formalization notes:
* `Fin n` labels the vertices from zero. The two diagram twists act by conjugation by
  the identity and by the reverse permutation, respectively.
* The defining condition is the source's equation `y⁻¹ = y*`. For the reverse twist
  this is `y⁻¹ = w₀ * y * w₀`, consistent with the source's equivalent condition that
  `y * w₀` is an involution.
* A matching is a simple graph with at most one neighbor at each vertex. Isolated
  vertices represent fixed points of the ordinary involution obtained after composing
  with the twist permutation.
* The requested model is given by a bijection with an explicit adjacency rule. A
  disproof would rule out a bijection satisfying this rule for some size and twist.
-/

namespace OMA.S_mo_298541

/-- The conjugating permutation for the chosen diagram twist. -/
def twist (n : ℕ) (reverse : Bool) : Equiv.Perm (Fin n) :=
  if reverse then Fin.revPerm else 1

/-- Twisted involutions for the identity or reversal diagram automorphism. -/
def Twisted (n : ℕ) (reverse : Bool) :=
  {y : Equiv.Perm (Fin n) // y⁻¹ = twist n reverse * y * twist n reverse}

/-- Matchings on the complete graph with vertex set `Fin n`. -/
def Matching (n : ℕ) :=
  {G : SimpleGraph (Fin n) // ∀ ⦃i j k⦄, G.Adj i j → G.Adj i k → j = k}

theorem main : ∀ (n : ℕ) (reverse : Bool),
    ∃ model : Twisted n reverse ≃ Matching n,
      ∀ (y : Twisted n reverse) (i j : Fin n),
        (model y).val.Adj i j ↔ i ≠ j ∧ (y.val * twist n reverse) i = j := by
  sorry

end OMA.S_mo_298541
