import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_1906_06657

/-- A k-good set in the terminology of Füredi and Gerbner. -/
def Good (k p : ℕ) (S : Set (ZMod p)) : Prop :=
  ∀ a b c : ℤ, (-(k : ℤ) ≤ a ∧ a ≤ k ∧ a ≠ 0) →
    (-(k : ℤ) ≤ b ∧ b ≤ k ∧ b ≠ 0) →
    (-(k : ℤ) ≤ c ∧ c ≤ k ∧ c ≠ 0) →
    ∀ s t u : ZMod p, s ∈ S → t ∈ S → u ∈ S →
      (a : ZMod p) + (b : ZMod p) + (c : ZMod p) = 0 →
      (a : ZMod p) * s + (b : ZMod p) * t + (c : ZMod p) * u = 0 →
      s = t ∧ t = u

/-- The edges of F are transversals of the k parts satisfying both sum constraints. -/
def Edge {k p : ℕ} (w : Equiv.Perm (Fin k)) (S : Set (ZMod p))
    (α β : ZMod p) (x : Fin k → ZMod p) : Prop :=
  (∑ i, x i) = α ∧
    ∃ s ∈ S, (∑ i, ((w i).val + 1 : ℕ) * x i) = s + β

/-- A Q_k(3) copy in a transversal hypergraph has three distinct replacement parts.
The three edges agree with a common tuple except for one distinct replacement in each edge. -/
def HasQ3 {k p : ℕ} (E : (Fin k → ZMod p) → Prop) : Prop :=
  ∃ (x : Fin k → ZMod p) (slot : Fin 3 ↪ Fin k) (y : Fin 3 → ZMod p),
    (∀ j, y j ≠ x (slot j)) ∧ ∀ j, E (Function.update x (slot j) (y j))

/-- Claim 9.1 of Hypergraphs without exponents (arXiv:1906.06657). -/
theorem main : ∀ (k p : ℕ), 5 ≤ k → k < p → Nat.Prime p →
    ∀ (w : Equiv.Perm (Fin k)) (S : Set (ZMod p)), Good k p S →
    ∀ α β : ZMod p, ¬ HasQ3 (Edge w S α β) := by
  sorry

end OMA.S_arxiv_1906_06657
