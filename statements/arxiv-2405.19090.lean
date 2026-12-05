import Mathlib

/-!
# The completed square for the Ramond conformal weight

Victor G. Kac, Pierluigi Möseneder Frajria, and Paolo Papi,
*Unitarity of minimal W-algebras and their representations II: Ramond sector*, Lemma 9.2.
https://arxiv.org/abs/2405.19090

The difference between the conformal weight and the threshold is the square in (9.5).
The two scalar functions use the exact expressions (9.2) and (7.25).
The pairing and dimension relations are (9.4) and the identity used in the proof of Lemma 9.2.
-/

namespace OMA.S_arxiv_2405_19090

/-- The value in (9.2). The arguments d, a, and b are the half-grade dimension
and the pairings of the shifted weight and of the Ramond Weyl vector, respectively. -/
noncomputable def conformalWeight (k h ε s d a b : ℂ) : ℂ :=
  a / (2 * (k + h)) + s * (s - k - 1 + ε / 2) / (k + h) +
    2 * b / (k + h) + k * (d - 2 * ε) / (8 * (k + h)) - d / 16

/-- The threshold in (7.25). -/
noncomputable def unitarityThreshold (k h d a : ℂ) : ℂ :=
  -(k + 1) ^ 2 / (4 * (k + h)) + a / (2 * (k + h)) + d / 16

theorem main : ∀ (k h s a b : ℂ) (dimHalf : ℕ) (eps : Fin 2),
    k + h ≠ 0 → (dimHalf : ℂ) = -2 * (h - 2) →
    b = (h - (eps.val : ℂ) / 2) * ((dimHalf : ℂ) - eps.val) / 16 →
    conformalWeight k h eps.val s dimHalf a b - unitarityThreshold k h dimHalf a =
      (s - ((k + 1) / 2 - (eps.val : ℂ) / 4)) ^ 2 / (k + h) := by
  sorry

end OMA.S_arxiv_2405_19090
