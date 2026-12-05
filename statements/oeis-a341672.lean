import Mathlib

/-!
# OEIS A341672: square spiral distances avoiding primes

Source: https://oeis.org/A341672

Credit: @max-otc

Claim: a(n) counts the squares of the square spiral whose shortest orthogonal path to square 1 has n steps and never steps on a prime-numbered square. The conjecture is lim a(n)/n = 4.
Conventions: 1 is at (0,0), 2 at (1,0), 3 at (1,1), 4 at (0,1), and the spiral turns counterclockwise. The starting square may be prime (this matches a(1)=4). Every square entered after the start must be non-prime. Moves are orthogonal. Offset is 0.
Not stated here: the remark that a(n) = 4*n when primes are allowed.
-/

namespace OMA.S_oeis_a341672

/-- Number written on the spiral cell (x,y). -/
def num (c : ℤ × ℤ) : ℕ :=
  let k : ℤ := max |c.1| |c.2|
  if k = 0 then 1
  else if c.1 = k ∧ c.2 > -k then ((2*k-1)^2 + (c.2 + k)).toNat
  else if c.2 = k then ((2*k-1)^2 + 2*k + (k - c.1)).toNat
  else if c.1 = -k then ((2*k-1)^2 + 4*k + (k - c.2)).toNat
  else ((2*k-1)^2 + 6*k + (c.1 + k)).toNat

/-- Orthogonal adjacency of cells. -/
def adj (c d : ℤ × ℤ) : Prop := (c.1 - d.1).natAbs + (c.2 - d.2).natAbs = 1

/-- Cell c reaches the origin in exactly n steps, never stepping (after the start) on a prime. -/
def R : ℕ → ℤ × ℤ → Prop
  | 0, c => c = (0, 0)
  | n+1, c => ∃ d, adj c d ∧ ¬ (num d).Prime ∧ R n d

/-- a(n): number of cells whose shortest prime-avoiding distance to 1 is n. -/
noncomputable def a (n : ℕ) : ℕ :=
  {c : ℤ × ℤ | R n c ∧ ∀ m < n, ¬ R m c}.ncard

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds 4) := by
  sorry

end OMA.S_oeis_a341672
