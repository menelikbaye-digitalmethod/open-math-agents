import Mathlib

/-!
# A ratio of power gaps is an increasing bijection of the unit interval

Source: https://arxiv.org/abs/2112.06529, Lemma 3.3 (Perla Kfoury, Stefan Le Coz and Tai-Peng Tsai,
"Analysis of stability and instability for standing waves of the double power one dimensional
nonlinear Schrödinger equation")

Throughout the paper the two exponents of the nonlinearity satisfy 1 < p < q < ∞. Lemma 3.3 states
that the function sending s to (1 - s^(q-1)) / (1 - s^(p-1)) is an increasing bijection from the
open interval (0, 1) onto the open interval (1, (q-1)/(p-1)).

Modelling notes: p and q are real numbers and the powers are real powers (`Real.rpow`), which is
the usual meaning for a positive base s. The conclusion is stated as strict monotonicity on (0, 1)
together with `Set.BijOn`, that is, the function maps (0, 1) into (1, (q-1)/(p-1)), is injective
on (0, 1), and attains every value of (1, (q-1)/(p-1)). This is a technical lemma of the paper,
used in its study of the stability of standing waves; the stability results themselves are not
what is stated here.
-/

namespace OMA.S_arxiv_2112_06529

/-- The function of Lemma 3.3: the quotient of 1 - s^(q-1) by 1 - s^(p-1), with real powers. -/
noncomputable def h (p q s : ℝ) : ℝ := (1 - s ^ (q - 1)) / (1 - s ^ (p - 1))

theorem main : ∀ p q : ℝ, 1 < p → p < q →
    StrictMonoOn (h p q) (Set.Ioo 0 1) ∧
      Set.BijOn (h p q) (Set.Ioo 0 1) (Set.Ioo 1 ((q - 1) / (p - 1))) := by
  sorry

end OMA.S_arxiv_2112_06529
