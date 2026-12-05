import Mathlib

/-!
# Existential definition of timelike separation from spacelike separation

In the spacetime of Andréka, Madarász, Németi and Székely, a point consists of
a time coordinate and a vector of spatial coordinates. The open entries in
Table 3 ask for an existential definition of timelike separation and a universal
definition of lightlike separation. The two displayed definitions use only
the spacelike relation and equality. They work over every ordered field,
in particular over each Euclidean ordered field considered in the question.

Source: https://arxiv.org/abs/2112.15152
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2112_15152

abbrev Event (F : Type) (d : ℕ) := F × (Fin d → F)

def interval {F : Type} [Field F] {d : ℕ} (p q : Event F d) : F :=
  (q.1 - p.1)^2 - ∑ i, (q.2 i - p.2 i)^2

def space {F : Type} [Field F] [LinearOrder F] {d : ℕ} (p q : Event F d) : Prop :=
  interval p q < 0

def pattern {E : Type} (s : E → E → Prop) (p q a b u v : E) : Prop :=
  ¬ s p q ∧ ¬ s p a ∧ ¬ s a q ∧ ¬ s p b ∧ ¬ s b q ∧ s a b ∧
  ¬ s p u ∧ s u q ∧ s a u ∧ s b u ∧ ¬ s v q ∧ s p v ∧ s a v ∧ s b v

theorem main : ∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (d : ℕ) (_ : 2 ≤ d) (p q : Event F d),
    (0 < interval p q ↔ ∃ a b u v, pattern space p q a b u v) ∧
    (interval p q = 0 ∧ p ≠ q ↔
      p ≠ q ∧ ¬ space p q ∧ ∀ a b u v, ¬ pattern space p q a b u v) := by sorry

end OMA.S_arxiv_2112_15152
