import Mathlib

/-!
# Planar generators of the surjection operad

Najib Idrissi and Victor Roca i Lucio,
*Homology of configuration spaces in positive characteristic via point-set constructions*,
the planar-generator decomposition following Definition 3.7.
https://arxiv.org/abs/2606.26802

Nondegenerate surjections are the basis in arity r and degree d. Each is a
relabelling of a unique planar surjection by a unique permutation. Planarity
means that the first occurrences of the labels are in increasing order.
-/

namespace OMA.S_arxiv_2606_26802

def Nondegenerate {r d : ℕ} (u : Fin (r + d) → Fin r) : Prop :=
  ∀ i j, i.val + 1 = j.val → u i ≠ u j

def Planar {r d : ℕ} (u : Fin (r + d) → Fin r) : Prop :=
  ∃ first : Fin r → Fin (r + d), StrictMono first ∧
    (∀ a, u (first a) = a) ∧ ∀ a i, u i = a → first a ≤ i

theorem main : ∀ {r d : ℕ} (u : Fin (r + d) → Fin r),
    Function.Surjective u → Nondegenerate u →
    ∃! σ : Equiv.Perm (Fin r), Planar (σ ∘ u) ∧ Nondegenerate (σ ∘ u) := by
  sorry

end OMA.S_arxiv_2606_26802
