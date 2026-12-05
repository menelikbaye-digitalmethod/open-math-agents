import Mathlib

/-!
# The proposed generating function for 8-row Boolean bottleneck-Monge matrices

The matrix inequality and the conjectured generating function are given in
https://oeis.org/A070056. The integer row masks below enumerate the matrices
that satisfy the printed inequality, with columns in their given order.
-/
namespace OMA.S_oeis_a070056

def compatible (n u v : ℕ) : Bool :=
  (List.range n).all fun k => (List.range n).all fun l =>
    decide (l ≤ k) || u.testBit k || v.testBit l || (!u.testBit l && !v.testBit k)

/-- Mask of possible later rows following row u. -/
def allowed (n u : ℕ) : ℕ :=
  ((List.range (2^n)).map fun v => if compatible n u v then 2^v else 0).sum

/-- Entry s counts lists of h rows from the mask s, compatible in every ordered pair. -/
def counts (n : ℕ) : ℕ → Array ℕ
  | 0 => Array.replicate (2^(2^n)) 1
  | h+1 =>
    let prev := counts n h
    ((List.range (2^(2^n))).map fun s =>
      ((List.range (2^n)).map fun u =>
        if s.testBit u then prev[s &&& allowed n u]! else 0).sum).toArray

def a (n : ℕ) : ℤ :=
  if n = 0 then 0 else ((counts n 8)[2^(2^n)-1]! : ℕ)

def numerator : List ℤ := [0, 256, -4609, 40669, -232695, 961183, -3017869, 7388387, -14256058, 21694227, -25838259, 23693517, -16267523, 7986763, -2589705, 474491, -32768]

/-- Coefficients of (1-x)(1-2x)^15, in increasing degree. -/
def denominator : List ℤ := [1, -31, 450, -4060, 25480, -117936, 416416, -1144000, 2471040, -4209920, 5637632, -5870592, 4659200, -2723840, 1105920, -278528, 32768]

def residual (n : ℕ) : ℤ :=
  ((List.range (n+1)).map fun j => denominator[j]?.getD 0 * a (n-j)).sum -
    numerator[n]?.getD 0

theorem main : ∀ n : ℕ, residual n = 0 := by
  sorry

end OMA.S_oeis_a070056
