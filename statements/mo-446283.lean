import Mathlib
/-! # Mean number of subtractions in the Euclidean algorithm
https://mathoverflow.net/questions/446283
-/
namespace OMA.S_mo_446283
/-- The number of subtraction steps until the two positive entries are equal. -/
def cost (a b : ℕ) : ℕ :=
  if h : a = 0 ∨ b = 0 ∨ a = b then 0 else
  if h' : b < a then cost (a-b) b + 1 else cost a (b-a) + 1
termination_by a+b
decreasing_by all_goals omega

def choices (n : ℕ) := (Finset.Ico 1 n).filter (fun a => a.Coprime (n-a))

def mean (n : ℕ) : ℚ := (∑ a ∈ choices n, (cost a (n-a) : ℚ)) / (choices n).card

/-- For every fixed subtraction count below log base 2 of n, at least that
count is required on average.  Thus the mean grows at least logarithmically. -/
theorem main : ∀ n ≥ 2, ∀ k : ℕ, 2^k < n → (k : ℚ) ≤ mean n := by sorry
end OMA.S_mo_446283
