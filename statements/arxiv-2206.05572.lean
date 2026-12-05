import Mathlib

namespace OMA.S_arxiv_2206_05572

universe u

private noncomputable def derivativeRank {K : Type u} [Field K] {r : ℕ}
    (F : MvPolynomial (Fin r) K) (i : ℕ) : ℕ :=
  Module.finrank K (Submodule.span K
    {P : MvPolynomial (Fin r) K |
      ∃ indices : List (Fin r), indices.length = i ∧
        P = indices.foldl (fun f j => MvPolynomial.pderiv j f) F})

private def perazzoEntry (m d i : ℕ) : ℕ :=
  (m + i - 1).choose i + (m + (d - i) - 1).choose (d - i)

/-- Conjecture 2.6 of Bezerra, Gondim, Ilardi, and Zappalà
(https://arxiv.org/abs/2206.05572). In the Macaulay inverse-system
description, the degree-i Hilbert entry is the rank of the span
of all order-i derivatives. The formula in Proposition 2.3 gives
the interior entries of the full Perazzo vector, using symmetry.
No vector of the same codimension and socle degree is strictly
smaller in the coordinatewise order. -/
theorem main :
    ∀ (K : Type u) [Field K] [CharZero K],
      ∀ m d : ℕ, 3 ≤ m → 4 ≤ d →
        let r := m + (m + d - 2).choose (d - 1)
        ∀ F : MvPolynomial (Fin r) K, F ≠ 0 → F.IsHomogeneous d →
          derivativeRank F 1 = r →
          (∀ i : ℕ, 2 ≤ i → i ≤ d - 2 → derivativeRank F i ≤ perazzoEntry m d i) →
          ∀ i : ℕ, 2 ≤ i → i ≤ d - 2 → derivativeRank F i = perazzoEntry m d i := by
  sorry

end OMA.S_arxiv_2206_05572
