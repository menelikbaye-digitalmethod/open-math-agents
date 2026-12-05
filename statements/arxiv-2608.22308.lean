import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2608_22308

abbrev LeftAfter {n : ℕ} (r : Fin (n + 1)) := {a : Fin (n + 1) // a ≠ r}

def cyclicSuccessor {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def GenericWeights {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ) : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (a : Fin k ↪ Fin (n + 1)) (b : Fin k ↪ Fin m),
    (∑ i : Fin k, W (a i) (b i)) ≠ ∑ i : Fin k, W (a (cyclicSuccessor i)) (b i)

def HasCapacities {n m : ℕ} {r : Fin (n + 1)}
    (β : Fin m → ℕ) (f : LeftAfter r → Fin m) : Prop :=
  ∀ b : Fin m, ({a | f a = b} : Set (LeftAfter r)).ncard = β b

noncomputable def AssignmentCost {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ)
    {r : Fin (n + 1)} (f : LeftAfter r → Fin m) : ℝ := by
  classical
  exact ∑ a : LeftAfter r, W a.val (f a)

def IsOptimal {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ) (β : Fin m → ℕ)
    {r : Fin (n + 1)} (f : LeftAfter r → Fin m) : Prop :=
  HasCapacities β f ∧
    ∀ g : LeftAfter r → Fin m, HasCapacities β g → AssignmentCost W f ≤ AssignmentCost W g

def UsesEdge {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ) (β : Fin m → ℕ)
    (a : Fin (n + 1)) (b : Fin m) : Prop :=
  ∃ (r : Fin (n + 1)) (h : a ≠ r) (f : LeftAfter r → Fin m),
    IsOptimal W β f ∧ f ⟨a, h⟩ = b

def AssignmentUnion {n m : ℕ} (W : Matrix (Fin (n + 1)) (Fin m) ℝ)
    (β : Fin m → ℕ) : SimpleGraph (Fin (n + 1) ⊕ Fin m) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | Sum.inl a, Sum.inr b => UsesEdge W β a b
    | _, _ => False

/-- Theorem 5.1, the spanning tree of optimal hyperassignments. -/
theorem main :
    ∀ (n m : ℕ) (W : Matrix (Fin (n + 1)) (Fin m) ℝ) (β : Fin m → ℕ),
      (∀ b : Fin m, 0 < β b) → (∑ b : Fin m, β b) = n → GenericWeights W →
      let G := AssignmentUnion W β
      G.IsTree ∧ ∀ b : Fin m, (G.neighborSet (Sum.inr b)).ncard = β b + 1 := by
  sorry

end OMA.S_arxiv_2608_22308
