import Mathlib

/-!
# The three near-diagonal formulas for OEIS A348840

Source: https://oeis.org/A348840
Credit: @darylmartis
-/

namespace OMA.S_oeis_a348840

/-- After the initial up-step, `walks h k y` counts continuations ending at height `y`
with `h` steps ending on the axis and `k` steps ending strictly above it. Removing
the last step gives the possible predecessor heights. -/
def walks : ℕ → ℕ → ℕ → ℕ
  | 0, 0, y => if y = 1 then 1 else 0
  | 0, _ + 1, 0 => 0
  | _ + 1, 0, _ + 1 => 0
  | h + 1, k, 0 => walks h k 0 + walks h k 1
  | h, k + 1, y + 1 => walks h k y + walks h k (y + 1) + walks h k (y + 2)
termination_by h k _ => (h, k)

/-- The path starts with an up-step and ends at zero. Every subsequent step
ending at height zero counts as a contact, including a horizontal step at zero. -/
def T (n h : ℕ) : ℕ := if h < n then walks h (n - 1 - h) 0 else 0

/-- In the second formula, `k * (k + 1) / 2 + 1` is A000124(k). -/
theorem main :
    (∀ n : ℕ, 3 ≤ n → T n (n - 2) = n - 2) ∧
    (∀ n : ℕ, 4 ≤ n → T n (n - 3) = (n - 3) * ((n - 3) + 1) / 2 + 1) ∧
    (∀ n : ℕ, 5 ≤ n → (T n (n - 4) : ℚ) =
      -11 + 19 * (n : ℚ) / 3 - 3 * (n : ℚ) ^ 2 / 2 + (n : ℚ) ^ 3 / 6) := by
  sorry

end OMA.S_oeis_a348840
