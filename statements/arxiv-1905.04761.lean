import Mathlib

/-!
# Neighborliness and the dimension of the combinatorial Alexander dual

Anton Ayzenberg and Vladislav Cherepanov, *Torus actions of complexity one in
non-general position*, criterion in the proof of Theorem 2 following Lemma 4.6.
https://arxiv.org/abs/1905.04761

A complex on n vertices is j-neighborly exactly when its combinatorial Alexander
dual has dimension at most n − 2 − j. The dual consists of the subsets whose
complements are missing faces. The dimension condition is written face by face,
including the empty face of a proper complex.
-/

namespace OMA.S_arxiv_1905_04761

def dualFaces {V : Type*} [Fintype V] [DecidableEq V] (L : AbstractSimplicialComplex V) :
    Set (Finset V) :=
  {s | sᶜ ≠ ∅ ∧ sᶜ ∉ L}

theorem main : ∀ {V : Type*} [Fintype V] [DecidableEq V] (L : AbstractSimplicialComplex V)
    (_proper : Finset.univ ∉ L) {j : ℕ} (hj : 0 < j) (hjn : j ≤ Fintype.card V),
    (∀ s : Finset V, s.card = j → s ∈ L) ↔
    (∀ s ∈ dualFaces L, (s.card : ℤ) - 1 ≤ (Fintype.card V : ℤ) - 2 - j) := by
  sorry

end OMA.S_arxiv_1905_04761
