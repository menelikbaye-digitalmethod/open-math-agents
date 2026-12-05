import Mathlib

/-! Source: https://mathoverflow.net/questions/98876 -/

open scoped BigOperators

namespace OMA.S_mo_98876

def active {t : ℕ} (x : Fin t → ℕ) : Finset (Fin t) :=
  Finset.univ.filter fun i => 0 < x i

/-- Expectations in the experiment with labeled piles and uniform selection among
the piles with at least one stone. -/
def labeled {t : ℕ} (payoff : ℚ → ℚ) : ℕ → (Fin t → ℕ) → ℚ
  | 0, x => payoff (active x).card
  | k + 1, x =>
    (∑ i ∈ active x, labeled payoff k (Function.update x i (x i - 1))) / (active x).card

/-- Move one pile from size r to size r-1 in the histogram. -/
def move (h : ℕ → ℚ) (r j : ℕ) : ℚ :=
  h j + (if r - 1 = j then 1 else 0) - (if r = j then 1 else 0)

/-- A recurrence on counts by pile size. It computes both the expected number
of remaining piles and their count distribution, by choosing the payoff. -/
def bySize (t s : ℕ) (payoff : ℚ → ℚ) : ℕ → (ℕ → ℚ) → ℚ
  | 0, h => payoff ((t : ℚ) - h 0)
  | k + 1, h =>
    (∑ r ∈ Finset.Icc 1 s, h r * bySize t s payoff k (move h r)) / ((t : ℚ) - h 0)

/-- Use the identity payoff for the mean or an indicator for a probability. -/
theorem main : ∀ (t s k : ℕ), k < s * t → ∀ payoff : ℚ → ℚ,
    labeled payoff k (fun _ : Fin t => s) =
      bySize t s payoff k (fun r => if s = r then (t : ℚ) else 0) := by sorry

end OMA.S_mo_98876
