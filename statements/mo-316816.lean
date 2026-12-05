import Mathlib

/-!
# Convergence acceleration of successions with logarithms

Source: https://mathoverflow.net/questions/316816
Credit: @marcusbuffett

For an expansion in powers of 1/g with finitely many inverse logarithms,
take the leading coefficients in 1/g and absorb the remaining terms into
an O(1/g) remainder. Interpolation in 1/log g at g, g², …, g^(T+1)
eliminates all T inverse logarithms at once with constant weights.
-/

open Filter Asymptotics

namespace OMA.S_mo_316816

noncomputable def node {T : ℕ} (i : Fin (T + 1)) : ℝ :=
  ((i.val + 1 : ℕ) : ℝ)⁻¹

noncomputable def weight {T : ℕ} (i : Fin (T + 1)) : ℝ :=
  (Lagrange.basis Finset.univ node i).eval 0

theorem main : ∀ (T : ℕ) (b : ℕ → ℝ) (c : Fin (T + 1) → ℝ),
    (fun g => b g - ∑ t : Fin (T + 1), c t * (Real.log (g : ℝ))⁻¹ ^ t.val)
      =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) →
    (fun g => (∑ i : Fin (T + 1), weight i * b (g ^ (i.val + 1))) - c 0)
      =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
  sorry

end OMA.S_mo_316816
