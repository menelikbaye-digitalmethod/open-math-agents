import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace OMA.S_arxiv_2410_19295

def squareGrid (s : ℕ) : SimpleGraph (Fin s × Fin s) :=
  SimpleGraph.fromRel fun a b =>
    (a.1 = b.1 ∧ a.2.val + 1 = b.2.val) ∨
    (a.2 = b.2 ∧ a.1.val + 1 = b.1.val)

def IsAdjacentBetween {V : Type} (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

def HasMinorModel {U V : Type} (H : SimpleGraph U) (G : SimpleGraph V)
    (induced : Bool) : Prop :=
  ∃ B : U → Set V,
    (∀ u, (G.induce (B u)).Connected) ∧
    (∀ u v, u ≠ v → Disjoint (B u) (B v)) ∧
    (∀ u v, H.Adj u v → IsAdjacentBetween G (B u) (B v)) ∧
    (induced = true → ∀ u v, u ≠ v → IsAdjacentBetween G (B u) (B v) → H.Adj u v)

/-- The question after Theorem 17 on an additive grid-minor scale. -/
theorem main :
    ∃ C : ℕ, 0 < C ∧
      ∀ (k t n : ℕ) (G : SimpleGraph (Fin n)), 0 < k → 0 < t →
        HasMinorModel (squareGrid (C * (k + t))) G false →
        HasMinorModel (squareGrid k) G true ∨
          HasMinorModel (⊤ : SimpleGraph (Fin t)) G false := by
  sorry

end OMA.S_arxiv_2410_19295
