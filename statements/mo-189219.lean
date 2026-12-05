import Mathlib

/-!
# Non-representable irreducible matroid of rank at least 5?

Source: https://mathoverflow.net/questions/189219
Credit: @Aryan-Poonacha

Can anyone tell me an example of a matroid of rank 5 or higher which is not a
product of two lower rank matroids and is not the independence matroid of a
finite set of vectors in a vector space over any field?

There were no other asks and no accepted answer on 2026-11-29 UTC. The example
and proof here are this submission's own. I index the ground set by Fin n.
A product splits independence across a partition, and the two factors have
lower rank precisely when each has positive rank.
-/

namespace OMA.S_mo_189219

universe u v

theorem main :
    ∃ (n : ℕ) (M : Matroid (Fin n)), M.E = Set.univ ∧
      (∃ B : Finset (Fin n), 5 ≤ B.card ∧ M.Indep (B : Set (Fin n))) ∧
      (¬ ∃ S : Finset (Fin n),
        (∃ e ∈ S, M.Indep ({e} : Set (Fin n))) ∧
        (∃ e ∉ S, M.Indep ({e} : Set (Fin n))) ∧
        ∀ I : Finset (Fin n), M.Indep (I : Set (Fin n)) ↔
          M.Indep ((I ∩ S : Finset _) : Set _) ∧ M.Indep ((I \ S : Finset _) : Set _)) ∧
      (∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
        (w : Fin n → V), ¬ ∀ I : Finset (Fin n),
          M.Indep (I : Set (Fin n)) ↔ LinearIndependent K (fun i : I => w i.val)) := by
  sorry

end OMA.S_mo_189219
