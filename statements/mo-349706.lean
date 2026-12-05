import Mathlib

/-!
# Automorphisms of the subdivided clique with optional leaves

Source: https://mathoverflow.net/questions/349706
Credit: @marcusbuffett

Keep the original vertices, add a subdivision vertex for each unordered
pair, and mark an original edge by adjoining a leaf to its subdivision
vertex. The statement gives the restriction and unique extension of
automorphisms for at least five vertices. The construction has quadratic
size, and restriction just reads the images of the original vertices, so
computing the two automorphism groups is polynomial-time equivalent.
The smaller input sizes can be handled by constant-size enumeration.
-/

namespace OMA.S_mo_349706

open Finset

abbrev Pair (n : ℕ) := {s : Finset (Fin n) // s.card = 2}

def marked {n : ℕ} (G : SimpleGraph (Fin n)) (s : Pair n) : Prop :=
  ∀ ⦃a b⦄, a ∈ s.val → b ∈ s.val → a ≠ b → G.Adj a b

inductive Vertex {n : ℕ} (G : SimpleGraph (Fin n))
  | original (v : Fin n)
  | middle (s : Pair n)
  | leaf (s : {s : Pair n // marked G s})

def connects {n : ℕ} {G : SimpleGraph (Fin n)} : Vertex G → Vertex G → Prop
  | .original a, .middle s | .middle s, .original a => a ∈ s.val
  | .middle s, .leaf t | .leaf t, .middle s => s = t.val
  | _, _ => False

def transform {n : ℕ} (G : SimpleGraph (Fin n)) : SimpleGraph (Vertex G) where
  Adj := connects
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro v; cases v <;> simp [connects]⟩

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 5 ≤ n →
    (∀ f : transform G ≃g transform G, ∃! h : G ≃g G,
      ∀ v, f (.original v) = .original (h v)) ∧
    (∀ h : G ≃g G, ∃! f : transform G ≃g transform G,
      ∀ v, f (.original v) = .original (h v)) := by
  sorry

end OMA.S_mo_349706
