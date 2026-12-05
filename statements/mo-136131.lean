import Mathlib

/-!
# A vanishing tangential derivative over a prime field

Source: https://mathoverflow.net/questions/136131

Without a connectedness or irreducibility hypothesis, the conclusion fails
with a quadratic surface and a polynomial of degree at most three, uniformly
over prime fields. Tangency to the hypersurface is the kernel of its
differential at a rational point.
-/

namespace OMA.S_mo_136131

open MvPolynomial

noncomputable def differential {K : Type*} [CommRing K] (F : MvPolynomial (Fin 3) K)
    (x v : Fin 3 → K) : K :=
  ∑ i, eval x (pderiv i F) * v i

theorem main : ∀ (q : ℕ) [Fact q.Prime], ∃ S P : MvPolynomial (Fin 3) (ZMod q),
    S.totalDegree = 2 ∧ P.totalDegree ≤ 3 ∧
    (∀ x v, eval x S = 0 → differential S x v = 0 → differential P x v = 0) ∧
    ∃ x y, eval x S = 0 ∧ eval y S = 0 ∧ eval x P ≠ eval y P := by
  sorry

end OMA.S_mo_136131
