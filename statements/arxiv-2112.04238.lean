import Mathlib

/-!
# The marked-variable identity for elementary symmetric polynomials

Matteo Costantini, Adrien Sauvaget, and Johannes Schmitt, *Integrals of ψ-classes on
twisted double ramification cycles and spaces of differentials*, the counting
identity at the end of the proof of Lemma 4.4.
https://arxiv.org/abs/2112.04238

Multiply the elementary symmetric polynomial of degree m - 1 in all variables
other than yᵢ by yᵢ, then sum over i. The result is m times the elementary symmetric
polynomial of degree m in all variables.
-/

namespace OMA.S_arxiv_2112_04238

open Finset MvPolynomial

noncomputable def elementary {n : ℕ} (s : Finset (Fin n)) (m : ℕ) :
    MvPolynomial (Fin n) ℚ :=
  ∑ t ∈ s.powersetCard m, ∏ j ∈ t, X j

theorem main : ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
    (∑ i : Fin n, X i * elementary (univ.erase i) (m - 1)) =
      (m : MvPolynomial (Fin n) ℚ) * elementary univ m := by
  sorry

end OMA.S_arxiv_2112_04238
