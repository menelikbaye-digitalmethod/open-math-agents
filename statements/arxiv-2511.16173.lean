import Mathlib

/-!
# Pairwise diagonals containing a partial diagonal

Rolf Andreasson, Robert J. Berman, and Ludvig Svensson,
*Gibbs polystability of Fano manifolds, stability thresholds and symmetry breaking*,
the diagonal count in the proof of Lemma 2.7.
https://arxiv.org/abs/2511.16173

The complex projective line is represented by its affine chart and the point at
infinity. If a partial diagonal sets r coordinates equal, exactly r(r − 1)/2
distinct pairwise diagonals contain it.
-/

namespace OMA.S_arxiv_2511_16173

def partialDiagonal {N : ℕ} (I : Finset (Fin N)) : Set (Fin N → Option ℂ) :=
  {z | ∀ i ∈ I, ∀ j ∈ I, z i = z j}

noncomputable def containingDiagonals {N : ℕ} (I : Finset (Fin N)) :
    Finset (Fin N × Fin N) := by
  classical
  exact (Finset.univ.product Finset.univ).filter fun p ↦
    p.1 < p.2 ∧ partialDiagonal I ⊆ {z | z p.1 = z p.2}

theorem main : ∀ {N : ℕ} (I : Finset (Fin N)), 2 ≤ I.card →
    (containingDiagonals I).card = I.card * (I.card - 1) / 2 := by
  sorry

end OMA.S_arxiv_2511_16173
