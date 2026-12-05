import Mathlib

/-!
# Commutativity of the hollow-vertex operators

Zhiyuan Wang and Jian Zhou, *A formalism of abstract quantum field theory of
summation of fat graphs*, Lemma 4.1 and equation (60).
https://arxiv.org/abs/2108.10498

Fix an underlying fat graph. The operators leave its incidence and cyclic
orders unchanged, so its coefficient block is indexed by subsets of hollow
vertices, using only the valence of each vertex. For a target coloring,
equation (60) sums the coefficients of its predecessors obtained by making
one hollow vertex of the specified valence solid. Coefficients of equivalent
colorings can be collected by summing over their finite fibers.
-/

namespace OMA.S_arxiv_2108_10498

def hollow {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
    (valence : V → ℕ) (n : ℕ) (coeff : Finset V → R) (S : Finset V) : R :=
  ∑ v, if v ∈ S ∧ valence v = n then coeff (S.erase v) else 0

theorem main :
    ∀ {V R : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid R]
      (valence : V → ℕ) (m n : ℕ) (_hm : 1 ≤ m) (_hn : 1 ≤ n),
      hollow (R := R) valence m ∘ hollow valence n =
        hollow valence n ∘ hollow valence m := by
  sorry

end OMA.S_arxiv_2108_10498
