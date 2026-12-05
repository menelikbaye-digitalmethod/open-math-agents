import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Waiting for a total number of valid coupons with individual caps

Source: https://mathoverflow.net/questions/88382 (Ye Li).
Credit: @davidNbreslauer

A draw of a type with a positive remaining cap consumes one slot and
decreases the required total by one. The expected number of raw draws is
the sum of the survival probabilities over all finite iid words, including
the empty word. Its finite recursion below removes arbitrary runs of invalid
draws in one step. Extended nonnegative reals include the case of unattainable
targets when some coupon types have probability zero.

R. May, Coupon Collecting with Quotas (2008), DOI 10.37236/906, treats the
completion of a prescribed quota vector. The present target can be reached
by any quota vector of total N lying below the caps.
-/

namespace OMA.S_mo_88382
open Finset
open scoped BigOperators ENNReal
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def takeOne (d : I → ℕ) (i : I) : I → ℕ := Function.update d i (d i - 1)

def rejected (p : I → ℝ≥0∞) (d : I → ℕ) : ℝ≥0∞ := ∑ i, if d i = 0 then p i else 0

/-- Total number of slots attainable with positive-probability types. -/
def capacity (p : I → ℝ≥0∞) (d : I → ℕ) : ℕ := ∑ i, if p i = 0 then 0 else d i

/-- Finite dynamic program. Incoming waits are measured in raw draws. -/
def value (p : I → ℝ≥0∞) : ℕ → (I → ℕ) → ℝ≥0∞
  | 0, _ => 0
  | k+1, d => (1 - rejected p d)⁻¹ *
      (1 + ∑ i, if d i = 0 then 0 else p i * value p k (takeOne d i))

def hits {t : ℕ} (w : Fin t → I) (i : I) : ℕ :=
  ∑ j, if w j = i then 1 else 0

/-- Tail-sum expectation of the original stopping time. Each length-t iid word
has weight equal to the product of its coupon probabilities. The stopping time
exceeds t precisely when the sum of the capped occurrence counts is below k. -/
def drawMean (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) : ℝ≥0∞ :=
  ∑' t : ℕ, ∑ w : Fin t → I,
    if (∑ i, min (d i) (hits w i)) < k then ∏ j, p (w j) else 0

theorem main :
    ∀ (L : ℕ) (p : Fin L → ℝ≥0∞) (d : Fin L → ℕ) (N : ℕ),
      (∑ i, p i) = 1 → Monotone d → (∀ i, d i ≤ N) → N ≤ ∑ i, d i →
      drawMean p N d = value p N d ∧
      (drawMean p N d ≠ ∞ ↔ N ≤ capacity p d) := by
  sorry

end
end OMA.S_mo_88382
