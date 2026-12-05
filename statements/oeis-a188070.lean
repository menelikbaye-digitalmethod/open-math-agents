import Mathlib

/-!
# A188070: Positions of 1 in A188068; conjectured partial sums of A245222

Source: https://oeis.org/A188070
-- Credit: @julianibarz

Statement:
A188070 is the list of positions of 1 in A188068 (complement of A188069).
Comment by Sean A. Irvine (Jun 26 2022): Conjectured partial sums of A245222.
That is, for every n >= 1, A188070(n) = A245222(0) + A245222(1) + ... + A245222(n-1).

Conventions:
- A188068 (offset 1): t(n) = floor(n*r) - floor(k*r) - floor(n*r - k*r) with r = sqrt 3,
  k = 1. A188070 (offset 1) lists, in increasing order, the n >= 1 with t(n) = 1;
  here A188070 n = Nat.nth P (n - 1) for n >= 1, with P m := 1 <= m and t m = 1.
- A022838: floor(k * sqrt 3) for k >= 1.
- A245221 / A245222: the sequence of the A245221 Mathematica program,
  s(1) = 1, s(n) = s(n-1) + 1 if n - 1 is in A022838, else s(n) = 1 / s(n-1);
  this reproduces the example list 1, 2, 1/2, 3/2, 2/3, 5/3, 8/3, 3/8, ... of A245221.
  Here g m = s(m + 1), so g 0 = 1 and g (m+1) uses membership of m + 1 in A022838.
  The constant is c = sup of all s(n) (A245221, 2.7207664...), and A245222 (offset 0)
  is its continued fraction expansion [a0; a1, a2, ...], a0 = 2 being the integer part.
- The continued fraction digits are computed by the standard algorithm
  x0 = c, x(i+1) = 1 / fract(x i), digit i = floor(x i). (If c were rational, the
  digits would eventually be 0 by Lean conventions and the claim would fail, which is
  consistent with the source claiming an infinite sequence of positive terms.)
-/

namespace OMA.S_oeis_a188070

/-- A188068(n) = floor(n r) - floor(r) - floor(n r - r), r = sqrt 3. -/
noncomputable def A188068 (n : ℕ) : ℤ :=
  ⌊(n : ℝ) * Real.sqrt 3⌋ - ⌊(1 : ℝ) * Real.sqrt 3⌋ - ⌊(n : ℝ) * Real.sqrt 3 - 1 * Real.sqrt 3⌋

/-- A188070 (offset 1): the n-th positive index m with A188068(m) = 1. -/
noncomputable def A188070 (n : ℕ) : ℕ :=
  Nat.nth (fun m => 1 ≤ m ∧ A188068 m = 1) (n - 1)

/-- Membership in A022838 = floor(k sqrt 3), k >= 1. -/
def InA022838 (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ⌊(k : ℝ) * Real.sqrt 3⌋ = (n : ℤ)

/-- g m = s(m+1), where s(1) = 1 and s(n) = s(n-1) + 1 if n - 1 is in A022838,
else 1 / s(n-1). -/
noncomputable def g : ℕ → ℚ
  | 0 => 1
  | m + 1 => by
      classical
      exact if InA022838 (m + 1) then g m + 1 else (g m)⁻¹

/-- The constant of A245221: sup of all s(n). -/
noncomputable def c : ℝ := sSup (Set.range fun m => ((g m : ℚ) : ℝ))

/-- Complete quotients of the continued fraction algorithm. -/
noncomputable def cfx (x : ℝ) : ℕ → ℝ
  | 0 => x
  | i + 1 => (Int.fract (cfx x i))⁻¹

/-- A245222(i) (offset 0): the i-th continued fraction digit of c. -/
noncomputable def A245222 (i : ℕ) : ℤ := ⌊cfx c i⌋

theorem main : ∀ n : ℕ, 1 ≤ n →
    (A188070 n : ℤ) = ∑ i ∈ Finset.range n, A245222 i := by
  sorry

end OMA.S_oeis_a188070
