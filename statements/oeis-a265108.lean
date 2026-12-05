import Mathlib

/-!
# A265108: number of n-digit terms of the pluritriangular numbers A264847

Source: https://oeis.org/A265108
Credit: @max-otc

Claim: lim_{n -> infinity} a(n)/a(n-1) = sqrt(10), where a(n) is the number of n-digit numbers in A264847.
Conventions: offset 0 for both sequences. A264847 is b(0)=0, b(n+1)=b(n)+(total digits of b(0..n)), where 0 has 1 digit.
a(n) is the number of indices k with b(k) having exactly n digits, so a(0)=0.
The ratio is stated as a(n+1)/a(n) tending to sqrt(10) in ℝ.
-/

namespace OMA.S_oeis_a265108

/-- State (b(n), S(n)) where S(n) is the total number of digits of b(0..n); one step of A264847. -/
def step (p : ℕ × ℕ) : ℕ × ℕ :=
  let b := p.1 + p.2
  (b, p.2 + (Nat.log 10 b + 1))

/-- A264847: pluritriangular numbers, b(0)=0, b(n+1)=b(n)+ digits of all earlier terms. -/
def b (n : ℕ) : ℕ := (step^[n] (0, 1)).1

/-- A265108: the number of n-digit terms of A264847. -/
noncomputable def a (n : ℕ) : ℕ := {k : ℕ | Nat.log 10 (b k) + 1 = n}.ncard

theorem main : Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop
    (nhds (Real.sqrt 10)) := by
  sorry

end OMA.S_oeis_a265108
