import FormalConjectures.Wikipedia.Hall

-- Reduction Hall.hall_conjecture.R1 of step Hall.hall_conjecture
-- Credit: @Oceanswave

/-!
# Pure-Diophantine Positive Close-Window Reduction for Hall's Conjecture

Reduces Hall's conjecture (`∃ C > 0, ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 → |y ^ 2 - x ^ 3| > C * |x| ^ (1/2)`)
to a purely integral Diophantine inequality on natural numbers `x ≥ 2`, `y ≥ 1` inside the close
window `|y ^ 2 - x ^ 3| < x`:
1. Discharges `x ≤ 0` (`x = 0` has `|x| ^ (1/2) = 0`; `x < 0` has `|y ^ 2 - x ^ 3| ≥ |x| ^ 3 ≥ |x|`),
   `x = 1`, `y = 0`, and folds `y < 0` to `y.natAbs` via `(-y) ^ 2 = y ^ 2`.
2. Discharges the far regime `|y ^ 2 - x ^ 3| ≥ x` directly whenever `C = 1 / M ≤ 1 / 2`.
3. Eliminates all real numbers, fractional powers, and absolute values by squaring
   `(1 / M) * √x < |y ^ 2 - x ^ 3|` into `(x : ℤ) < (M : ℤ) ^ 2 * ((y : ℤ) ^ 2 - (x : ℤ) ^ 3) ^ 2`.
-/

open Hall

namespace OMA.R_Hall_hall_conjecture_R1

def H1 : Prop :=
  (∃ M : ℕ, 2 ≤ M ∧
    ∀ x y : ℕ, 2 ≤ x → 1 ≤ y → (y : ℤ) ^ 2 ≠ (x : ℤ) ^ 3 →
      |(y : ℤ) ^ 2 - (x : ℤ) ^ 3| < (x : ℤ) →
      (x : ℤ) < (M : ℤ) ^ 2 * ((y : ℤ) ^ 2 - (x : ℤ) ^ 3) ^ 2) →
  (HallConjectureExp 2⁻¹)

def H2 : Prop :=
  ∃ M : ℕ, 2 ≤ M ∧
    ∀ x y : ℕ, 2 ≤ x → 1 ≤ y → (y : ℤ) ^ 2 ≠ (x : ℤ) ^ 3 →
      |(y : ℤ) ^ 2 - (x : ℤ) ^ 3| < (x : ℤ) →
      (x : ℤ) < (M : ℤ) ^ 2 * ((y : ℤ) ^ 2 - (x : ℤ) ^ 3) ^ 2

theorem main : H1 → H2 → type_of% @Hall.hall_conjecture :=
  fun h1 h2 => h1 h2

end OMA.R_Hall_hall_conjecture_R1
