import Mathlib

/-!
# Defining the constants inside the complex rational function field

Thomas Scanlon, *Decidability of some complicated structures definable in ℂ(t)*,
Lemma 3.1 with its explicit cubic formula.
https://arxiv.org/abs/2508.17485

A rational function over the complex numbers is constant precisely when it can
be completed to a solution of the affine Fermat cubic. The existential ring
formula given by the cubic therefore defines the constant subfield.
-/

namespace OMA.S_arxiv_2508_17485

theorem main : ∀ x : RatFunc ℂ,
    (∃ z : ℂ, algebraMap ℂ (RatFunc ℂ) z = x) ↔
      ∃ y : RatFunc ℂ, x ^ 3 + y ^ 3 = 1 := by
  sorry

end OMA.S_arxiv_2508_17485
