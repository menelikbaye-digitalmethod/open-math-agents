import Mathlib

/-!
# Complementary intervals in weighted bond posets

Source: https://arxiv.org/abs/2608.08692, Proposition 2.3 of
*Weighted Bond Posets and a New Chromatic Symmetric Function*,
by Rafael S. González D’León and Michelle L. Wachs.

For a connected graph with `n` vertices, complementing each connected block
of size `b` and weight `w` to weight `b - 1 - w` identifies the maximal
intervals at total top weights `j` and `n - 1 - j`. The two extreme intervals
are both order-isomorphic to the ordinary bond lattice.
-/

namespace OMA.S_arxiv_2608_08692

def Bond {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {p : Finpartition (Finset.univ : Finset (Fin n)) //
    ∀ b ∈ p.parts, (G.induce (b : Set (Fin n))).Connected}

structure Weighted {n : ℕ} (G : SimpleGraph (Fin n)) where
  partition : Bond G
  weight : Finset (Fin n) → ℕ
  bounded : ∀ b ∈ partition.val.parts, weight b ≤ b.card - 1
  outside : ∀ b ∉ partition.val.parts, weight b = 0

def remaining {n : ℕ} {G : SimpleGraph (Fin n)} (p : Weighted G) (b : Finset (Fin n)) :=
  b.card - 1 - p.weight b

/-- A block in the coarser partition must have at least the total weight of
the pieces it merges, and at least their total unused capacity. For `k`
pieces this permits exactly the additional weights `0, …, k - 1`. -/
def Refines {n : ℕ} {G : SimpleGraph (Fin n)} (p q : Weighted G) : Prop :=
  p.partition.val ≤ q.partition.val ∧
    ∀ b ∈ q.partition.val.parts,
      let subparts := p.partition.val.parts.filter (fun a => a ⊆ b)
      (∑ a ∈ subparts, p.weight a) ≤ q.weight b ∧
      (∑ a ∈ subparts, remaining p a) ≤ remaining q b

/-- The one-block top element has weight `j` and unused capacity `n - 1 - j`. -/
def MaxInterval {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) :=
  {p : Weighted G // (∑ b ∈ p.partition.val.parts, p.weight b) ≤ j ∧
    (∑ b ∈ p.partition.val.parts, remaining p b) ≤ n - 1 - j}

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
    (∀ j : ℕ, j ≤ n - 1 → ∃ e : MaxInterval G j ≃ MaxInterval G (n - 1 - j),
      ∀ p q, Refines (e p).val (e q).val ↔ Refines p.val q.val) ∧
    (∀ j : ℕ, j = 0 ∨ j = n - 1 → ∃ e : MaxInterval G j ≃ Bond G,
      ∀ p q, (e p).val ≤ (e q).val ↔ Refines p.val q.val) := by
  sorry

end OMA.S_arxiv_2608_08692
