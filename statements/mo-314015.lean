import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-!
Source: https://mathoverflow.net/questions/314015

For each coordinate the three parts may differ. An assignment of Boolean
values specifies the complementary sets X (true) and Y (false).
-/
namespace OMA.S_mo_314015

def sideSum {n : ℕ} (w : Fin n → ℝ) (side : Bool) (x : Fin n → Bool) : ℝ :=
  ∑ i, if x i = side then w i else 0

def desiredSide (j : Fin 4) : Bool := decide (j.val < 2)

theorem main : ∀ (n : ℕ) (w : Fin 4 → Fin n → ℝ),
    (∀ j i, 0 < w j i) →
    (∀ j, ∑ i, w j i = 3) →
    (∀ j, ∃ part : Fin n → Fin 3,
      ∀ a, ∑ i, (if part i = a then w j i else 0) = 1) →
    ∃ x : Fin n → Bool, ∀ j, 1 ≤ sideSum (w j) (desiredSide j) x := by sorry

end OMA.S_mo_314015
