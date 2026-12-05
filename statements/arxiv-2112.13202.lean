import Mathlib

/-!
# Shifting and extremal graphs for a forbidden linear forest

Source: https://arxiv.org/abs/2112.13202, Problem 3.3 and the definition of
G_F(n) before Theorem 1.1. We use the sufficiently-large-order interpretation
of the preceding extremal theorem. A copy is counted by an injective graph
homomorphism. This multiplies both counts by the same automorphism-group order.
An injection between the two finite types of copies thus expresses the count
comparison. The paths have their stated orders in vertices. We quantify over
forests with an edge, since a forest consisting solely of isolated vertices has
no avoiding graph of sufficiently large order.
-/

namespace OMA.S_arxiv_2112_13202

abbrev Copies {α β : Type} (J : SimpleGraph α) (G : SimpleGraph β) :=
  {f : α ↪ β // ∀ ⦃x y⦄, J.Adj x y → G.Adj (f x) (f y)}

def NoMore {α β : Type} (J : SimpleGraph α) (A B : SimpleGraph β) : Prop :=
  Nonempty (Copies J A ↪ Copies J B)

def shift {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : SimpleGraph (Fin n) where
  Adj x y :=
    let s := Equiv.swap i j
    if x = i ∨ y = i then G.Adj x y ∨ G.Adj (s x) (s y)
    else if x = j ∨ y = j then G.Adj x y ∧ G.Adj (s x) (s y)
    else G.Adj x y
  symm := by
    constructor
    intro x y
    simp only [or_comm (a := y = i), or_comm (a := y = j)]
    split <;> first | (split <;> simp [SimpleGraph.adj_comm]) | simp [SimpleGraph.adj_comm]
  loopless := by constructor; intro x; simp

def ShiftMonotone {m : ℕ} (J : SimpleGraph (Fin m)) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (i j : Fin n), i < j → NoMore J G (shift G i j)

def forest {t : ℕ} (k : Fin t → ℕ) : SimpleGraph (Σ a, Fin (k a)) :=
  SimpleGraph.fromRel fun x y =>
    x.1 = y.1 ∧ x.2.val + 1 = y.2.val

def candidate {t : ℕ} (k : Fin t → ℕ) (n : ℕ) : SimpleGraph (Fin n) :=
  let h := (∑ a, k a / 2) - 1
  SimpleGraph.fromRel fun x y =>
    x.val < h ∨
      ((∀ a, Odd (k a)) ∧ x.val + 1 = y.val ∧
        (x.val = h ∨ ((∀ a, k a = 3) ∧ (x.val - h) % 2 = 0)))

def Free {α β : Type} (F : SimpleGraph α) (G : SimpleGraph β) : Prop :=
  IsEmpty (Copies F G)

theorem main : ∀ (m : ℕ) (J : SimpleGraph (Fin m)), ShiftMonotone J →
    ∀ (t : ℕ) (k : Fin t → ℕ), 0 < t → (∀ a, 0 < k a) → (∃ a, 2 ≤ k a) →
    ∃ N : ℕ, ∀ n ≥ N,
      Free (forest k) (candidate k n) ∧
      (∀ G : SimpleGraph (Fin n), Free (forest k) G → NoMore J G (candidate k n)) ∧
      (∀ G : SimpleGraph (Fin n), Free (forest k) G → NoMore J (candidate k n) G →
        Nonempty (G ≃g candidate k n)) := by sorry

end OMA.S_arxiv_2112_13202
