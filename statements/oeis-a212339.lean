import Mathlib.RingTheory.PowerSeries.Basic

/-!
# One marked point in a 132-avoiding permutation

For the lower-left threshold three, a decomposition at the maximum has 1, 1
and 2 possible left factors of sizes 0, 1 and 2. Such a short left factor
contributes no mark. Longer left factors mark the maximum. These are the
coefficient recurrences of Kitaev, Remmel and Tiefenbruck, Section 4,
https://arxiv.org/abs/1201.6243 . The rational function and recurrence
conjectures appear at https://oeis.org/A212339 .
-/
namespace OMA.S_oeis_a212339

open PowerSeries

/-- Add the three possible short left-factor lengths to an input sequence. -/
def shortBranches (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | 1 => f 1 + shortBranches f 0
  | 2 => f 2 + shortBranches f 1 + shortBranches f 0
  | n + 3 => f (n+3) + shortBranches f (n+2) + shortBranches f (n+1) +
      2 * shortBranches f n

noncomputable section

def shortLeft : PowerSeries ℚ := 1 + X + 2 * X^2

/-- An unmarked permutation is empty or has a short left factor and an
unmarked right factor. -/
def zeroMarks : PowerSeries ℚ := mk (shortBranches (fun n => if n = 0 then 1 else 0))

/-- If the maximum is the unique mark, the left factor is long and both
factors are unmarked. X counts the maximum. -/
def markedRoot : PowerSeries ℚ := X * ((zeroMarks - shortLeft) * zeroMarks)

/-- Coefficients of x in the source polynomials Q_{n,132}^{(0,0,3,0)}(x):
the unique mark is the maximum or lies in the right factor below a short
left branch. -/
def a : ℕ → ℚ := shortBranches (fun n => coeff n markedRoot)

theorem main :
    (1 - 2 * X)^3 * (1 + X + X^2)^3 * mk a =
      X^4 * (5 + 4 * X + 4 * X^2) := by
  sorry

end
end OMA.S_oeis_a212339
