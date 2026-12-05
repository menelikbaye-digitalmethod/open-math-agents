import Mathlib

/-!
# Disjoint finite blocks from a Dedekind-infinite finite powerset

Brinda Venkataramani, *Ramsey-Theoretic Finiteness in Choiceless Set Theory:
The Gowers Collapse, Rainbow and Canonical Separations*, Lemma 3.10.
https://arxiv.org/abs/2607.22196

An injective sequence of finite subsets of a set yields a sequence of
pairwise disjoint nonempty finite subsets. These blocks are used in the
paper to transfer the Gowers theorem from the natural numbers.
-/

open scoped Function

namespace OMA.S_arxiv_2607_22196

theorem main : ∀ (X : Type) (F : ℕ ↪ Finset X),
    ∃ P : ℕ → Finset X, (∀ n, (P n).Nonempty) ∧ Pairwise (Disjoint on P) := by
  sorry

end OMA.S_arxiv_2607_22196
