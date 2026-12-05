import Mathlib

/-!
# Power-sum expansion of the near chromatic symmetric function of a star

Soojin Cho, JiSun Huh, and Sun-Young Nam, *An analogue of chromatic bases
and p-positivity of skew Schur Q-functions*, Proposition 3.5(b),
displayed expansion.
https://arxiv.org/abs/1907.09722

Over ℚ the power sums are independent generators, represented here by
variables indexed by their degrees. In the Whitney expansion for the
star with m leaves, an r-edge subset has one component of size r + 1
and m - r singletons. The near chromatic function averages this
expansion with its image under the symmetric-function involution.
-/

namespace OMA.S_arxiv_1907_09722

open MvPolynomial

noncomputable def starNearChromatic (m : ℕ) : MvPolynomial ℕ ℚ :=
  ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
    C (((-1 : ℚ) ^ s.card + 1) / 2) * X (s.card + 1) * X 1 ^ (m - s.card)

theorem main : ∀ m : ℕ,
    starNearChromatic m =
      ∑ r ∈ (Finset.range (m + 1)).filter Even,
        C (m.choose r : ℚ) * X (r + 1) * X 1 ^ (m - r) := by
  sorry

end OMA.S_arxiv_1907_09722
