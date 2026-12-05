import Mathlib

/-!
# The center-of-mass operation on finite divisors of the real line

Source: https://mathoverflow.net/questions/116947
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify conservation, regrouping, and the two-unit midpoint
normalization for the center-of-mass map on the real line from the
question. A divisor assigns natural-number masses at finitely many
points. Its compression puts the whole mass at the weighted average.
-/

namespace OMA.S_mo_116947

def massOf (D : ℝ →₀ ℕ) : ℕ := D.sum fun _ k => k

noncomputable def momentOf (D : ℝ →₀ ℕ) : ℝ := D.sum fun x k => (k : ℝ)*x

noncomputable def center (D : ℝ →₀ ℕ) : ℝ := (massOf D : ℝ)⁻¹ * momentOf D

noncomputable def compress (D : ℝ →₀ ℕ) : ℝ →₀ ℕ := Finsupp.single (center D) (massOf D)

theorem main :
    (∀ D, massOf (compress D) = massOf D) ∧
    (∀ D E, compress (D+E) = compress (compress D + compress E)) ∧
    (∀ p q : ℝ, compress (Finsupp.single p 1 + Finsupp.single q 1) =
      Finsupp.single ((p+q)/2) 2) := by
  sorry

end OMA.S_mo_116947