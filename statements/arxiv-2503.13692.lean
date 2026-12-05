import Mathlib

/-!
# Representing a concrete minion by projection relation pairs

Lukas Juhrich, *On abstract and concrete minions*, Corollary 3.1.4.
https://arxiv.org/abs/2503.13692

For finite A, every minor-closed family of operations from A to B is the
polymorphism minion of the explicit relation pairs formed by the projections
and the permitted operations at each positive arity.
-/

namespace OMA.S_arxiv_2503_13692

def projections (A : Type*) (k : ℕ) : Set ((Fin (k + 1) → A) → A) :=
  Set.range fun j x => x j

def Preserves {A B X Y : Type*} (f : (X → A) → B) (R : Set (Y → A))
    (S : Set (Y → B)) : Prop :=
  ∀ r : X → Y → A, (∀ i, r i ∈ R) → (fun y => f (fun i => r i y)) ∈ S

def projectionPol {A B : Type*} (M : (k : ℕ) → Set ((Fin (k + 1) → A) → B))
    (n : ℕ) : Set ((Fin (n + 1) → A) → B) :=
  {f | ∀ k, Preserves f (projections A k) (M k)}

theorem main : ∀ {A B : Type*} [Finite A]
    (M : (k : ℕ) → Set ((Fin (k + 1) → A) → B))
    (hminor : ∀ n k (f : (Fin (n + 1) → A) → B),
      f ∈ M n → ∀ α : Fin (n + 1) → Fin (k + 1),
        (fun x => f (x ∘ α)) ∈ M k),
    M = projectionPol M := by
  sorry

end OMA.S_arxiv_2503_13692
