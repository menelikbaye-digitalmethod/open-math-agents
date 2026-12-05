import Mathlib

/-!
# Visibility in a prime orchard

Source: https://mathoverflow.net/questions/210781
Credit: @strickvl

As in the source diagram, the observer is at (2, 2), the orchard has radius R
about the observer, and sight lines run into the northeast quadrant, including
its axes. The observer's own lattice site is excluded. Touching a closed tree
disk blocks the ray. The last inequality states the sharp radius without square
roots, for every finite orchard size.
-/

namespace OMA.S_mo_210781

def Blocked (R ε : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p ≠ 2 ∨ q ≠ 2) ∧
      ((p : ℝ) - 2)^2 + ((q : ℝ) - 2)^2 ≤ R^2 ∧
      ∃ t : ℝ, 0 ≤ t ∧ (t*a)^2 + (t*b)^2 ≤ R^2 ∧
        (((p : ℝ) - 2) - t*a)^2 + (((q : ℝ) - 2) - t*b)^2 ≤ ε^2

theorem main : ∀ R ε : ℝ, 0 ≤ R → 0 ≤ ε →
    (Blocked R ε ↔ 1 ≤ R ∧
      (if R^2 < 2 then 1 ≤ 2*ε^2 else 1 ≤ 5*ε^2)) := by
  sorry

end OMA.S_mo_210781
