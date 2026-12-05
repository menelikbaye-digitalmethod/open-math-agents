import Mathlib

/-!
# A 2-group with two isomorphic normal subgroups of index 4 with non-isomorphic quotients

Source: https://mathoverflow.net/questions/163306 (verret, 14 April 2014).
Credit: @tlehman

Hypothesis of the question: `P` is a finite 2-group with two isomorphic normal subgroups `M` and
`N` such that `P / M` is cyclic of order 4 while `P / N` is the Klein four-group. By the lattice
theorem there are exactly three subgroups `G` with `N < G < P`.

Question: is it possible that these three subgroups are all isomorphic?

The statement below is the affirmative answer: such a `P` exists. The question is open on the
source page; its author reports a computer search finding no example with `P` of order at most
128. A refutation is a proof of the negation of `main`.

Conventions. The cyclic group of order 4 is `Multiplicative (ZMod 4)` and the Klein four-group is
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. `M` and `N` are isomorphic as abstract
groups. The three intermediate subgroups are isomorphic as abstract groups; this is said by
asking that any two subgroups strictly between `N` and `P` are isomorphic.
-/

namespace OMA.S_mo_163306

theorem main : ∃ (P : Type) (_ : Group P) (_ : Finite P) (M N : Subgroup P)
    (_ : M.Normal) (_ : N.Normal),
    IsPGroup 2 P ∧
    Nonempty (M ≃* N) ∧
    Nonempty (P ⧸ M ≃* Multiplicative (ZMod 4)) ∧
    Nonempty (P ⧸ N ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    ∀ G H : Subgroup P, N < G → G < ⊤ → N < H → H < ⊤ → Nonempty (G ≃* H) := by
  sorry

end OMA.S_mo_163306
