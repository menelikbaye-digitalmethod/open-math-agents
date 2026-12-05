import Mathlib

/-!
# Intersecting subsets of quasiprimitive permutation groups

Source: https://arxiv.org/html/2403.17783v2, Conjecture 1.4 (uniform bound).

A quasiprimitive permutation group is transitive and every nontrivial
normal subgroup is transitive. An intersecting subset consists of
permutations that agree pairwise at some point of the permutation domain.
-/

namespace OMA.S_arxiv_2403_17783

def Quasiprimitive {α : Type*} (G : Subgroup (Equiv.Perm α)) : Prop :=
  MulAction.IsPretransitive G α ∧
    ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → MulAction.IsPretransitive N α

theorem main :
    ∃ C : ℝ, ∀ (n : ℕ) (_ : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))),
      Quasiprimitive G →
        ∀ (S : Finset G) (x : Fin n),
          (∀ g ∈ S, ∀ h ∈ S, ∃ y : Fin n, g • y = h • y) →
            (S.card : ℝ) ≤
              C * (Nat.card (MulAction.stabilizer G x) : ℝ) * Real.sqrt n := by
  sorry

end OMA.S_arxiv_2403_17783
