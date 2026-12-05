import Mathlib

/-!
# Region of attraction of two diffusively coupled cubic equations

Source: https://mathoverflow.net/questions/292675
Credit: @dzako

The parameter k is signed, so opposite signs represent the two couplings in
the question. The basin consists of initial values with a forward solution
converging to the origin. Strict nesting and the exact diagonal intercepts
express the direction of the observed change of shape.
-/

namespace OMA.S_mo_292675

open Set Filter Topology

def field (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ 3 - p.1 + k * (p.2 - p.1), p.2 ^ 3 - p.2 + k * (p.1 - p.2))

def basin (k : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ u : ℝ → ℝ × ℝ, u 0 = p ∧
    (∀ t ∈ Ici 0, HasDerivWithinAt u (field k (u t)) (Ici 0) t) ∧
    Tendsto u atTop (𝓝 0)}

theorem main :
    (∀ a b : ℝ, -(1 / 2 : ℝ) < a → a < b → basin a ⊂ basin b) ∧
    (∀ k : ℝ, -(1 / 2 : ℝ) < k → ∀ r : ℝ,
      ((r, r) ∈ basin k ↔ r ^ 2 < 1) ∧
      ((r, -r) ∈ basin k ↔ r ^ 2 < 1 + 2 * k)) := by
  sorry

end OMA.S_mo_292675
