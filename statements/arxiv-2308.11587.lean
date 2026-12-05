import Mathlib

/-!
# A lower bound for graph-like scheduling problems without property B

Source: John Machacek, https://arxiv.org/abs/2308.11587, Theorem 2.1.

A clause fails just when every connected component of its inequality graph
is monochromatic. The clause is therefore represented by its support and
the partition into connected components. The partition is the same size
profile for every clause.
-/

namespace OMA.S_arxiv_2308_11587

structure Clause (V : Type) (k ell : ℕ) where
  position : Fin k ↪ V
  part : Fin k → Fin ell
  covers : Function.Surjective part

def Fails {V : Type} {k ell : ℕ} (C : Clause V k ell) (color : V → Bool) : Prop :=
  ∀ i j, C.part i = C.part j → color (C.position i) = color (C.position j)

theorem main :
    ∀ (V : Type) [Fintype V] (k ell m : ℕ) (sizes : Fin ell → ℕ),
      0 < ell → Antitone sizes → (∀ j, 2 ≤ sizes j) → (∑ j, sizes j) = k →
      ∀ C : Fin m → Clause V k ell,
        (∀ i j, Fintype.card {x : Fin k // (C i).part x = j} = sizes j) →
        m < 2 ^ (k - ell) →
        ∃ color : V → Bool, ∀ i, ¬ Fails (C i) color := by
  sorry

end OMA.S_arxiv_2308_11587
