import Mathlib

/-!
A two-point product–convolution model exhibits square-root eigenvalue
sensitivity. With fixed multiplier diag(1,−1), the convolution kernel
changes by t²/2 in each entry while an eigenvalue moves from 0 to t. Hence
there can be no uniform linear bound on eigenvalue movement in this model.

Source: https://mathoverflow.net/questions/238590
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_238590

noncomputable def A (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1+t^2)/2, (1-t^2)/2; -(1-t^2)/2, -(1+t^2)/2]

theorem main : ∀ C : ℝ, 0 < C → ∃ t : ℝ, 0 < t ∧ t < 1 ∧ C*t^2 < t ∧
    Matrix.det (A t - t • 1) = 0 ∧ A 0 * A 0 = 0 ∧
    (∀ i j, |A t i j - A 0 i j| ≤ t^2/2) := by sorry

end OMA.S_mo_238590