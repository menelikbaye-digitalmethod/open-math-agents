import Mathlib

/-!
# The zero-edge criterion for pointwise edge-sign identifiability

Source: https://arxiv.org/abs/2603.08311
Credit: @marcusbuffett

Theorem 4.2 under Definitions 2.1, 2.3, 2.5 and 2.8. Entry (i,j) of the
drift is the weight of the edge from j to i. The diagonal diffusion is unknown.
The positive and negative solutions must have exactly the prescribed support.
The zero-edge solution may drop additional edges.
-/

namespace OMA.S_arxiv_2603_08311

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def faithful {n : ℕ} (E : Fin n → Fin n → Prop) (S : Mat n) : Prop :=
  S.PosDef ∧ ∀ i j, S i j = 0 ↔
    ¬ ∃ k, Relation.ReflTransGen E k i ∧ Relation.ReflTransGen E k j

def diffusion {n : ℕ} (S A : Mat n) : Mat n := -(A * S + S * A.transpose)

def compatible {n : ℕ} (S A : Mat n) : Prop :=
  (∀ i, 0 < diffusion S A i i) ∧ ∀ i j, i ≠ j → diffusion S A i j = 0

def full {n : ℕ} (E : Fin n → Fin n → Prop) (A : Mat n) : Prop :=
  ∀ i j, A i j ≠ 0 ↔ E j i

theorem main : ∀ (n : ℕ) (E : Fin n → Fin n → Prop) (i j : Fin n) (S : Mat n),
    E j i → faithful E S →
    (∃ A, compatible S A ∧ full E A) →
    ((∃ B, compatible S B ∧ (∀ k l, ¬ E l k → B k l = 0) ∧ B i j = 0) ↔
      (∃ A, compatible S A ∧ full E A ∧ 0 < A i j) ∧
      (∃ A, compatible S A ∧ full E A ∧ A i j < 0)) := by sorry

end OMA.S_arxiv_2603_08311
