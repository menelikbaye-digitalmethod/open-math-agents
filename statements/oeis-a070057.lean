import Mathlib

/-!
# The proposed generating function for 9-row Boolean bottleneck-Monge matrices

The matrix inequality and the conjectured generating function are given in
https://oeis.org/A070057. The integer row masks below enumerate the matrices
that satisfy the printed inequality, with columns in their given order.
-/
namespace OMA.S_oeis_a070057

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
  if n = 0 then 0 else ((counts n 9)[2^(2^n)-1]! : ℕ)

def numerator : List ℤ := [0, 512, -9985, 96161, -607903, 2821517, -10164757, 29260931, -68263237, 129682732, -200278047, 249653465, -247990203, 192418577, -113113161, 48011519, -13562349, 2175308, -131072]

/-- Coefficients of (1-x)(1-2x)^17, in increasing degree. -/
def denominator : List ℤ := [1, -35, 578, -5984, 43520, -236096, 990080, -3281408, 8712704, -18670080, 32361472, -45260800, 50692096, -44843008, 30638080, -15597568, 5570560, -1245184, 131072]

def residual (n : ℕ) : ℤ :=
  ((List.range (n+1)).map fun j => denominator[j]?.getD 0 * a (n-j)).sum -
    numerator[n]?.getD 0

theorem main : ∀ n : ℕ, residual n = 0 := by
  sorry

end OMA.S_oeis_a070057
