import Mathlib

/-!
# A299635: Unbounded discrepancies in Kimberling's greedy complementary triple

Source: https://oeis.org/A299635
Credit: @marcusbuffett

A299635 (Clark Kimberling, 2018) is the solution b(n) of the system of 3 complementary equations
in its comments: starting with a(0) = 1, b(0) = 2, a(n) = least new k >= 2*b(n-1), b(n) = least
new k, c(n) = a(n) + b(n), where "least new k" means the least positive integer not yet placed.
Its comments, with x = 11/6, conjecture among other things:
  (a(n) - 2*n*x) is unbounded below and above;
  (b(n) - n*x) is unbounded below and above;
  (c(n) - 3*n*x) is unbounded below and above.
The same system and the same list of conjectures are recorded in the companion entries
https://oeis.org/A299634 (the sequence a) and https://oeis.org/A299636 (the sequence c). This
statement concerns the three two-sided unboundedness conjectures, as in the formalization of
A299634, which is reused verbatim; the conjectures that the discrepancies vanish infinitely
often and that 12, 6, 2 occur infinitely often among the differences are not stated here. The
construction also appears in Table 9 of Kimberling and Moses, *Linear Complementary Equations
and Systems* (2019).

Each bit mask records the integers already used in one sequence. The search
starts at 2b for the new a and at b+1 for the new b, because all positive
integers through the previous b have already been placed. A search with a
mask of binary length L always finds an unused integer within L+1 steps.
-/

namespace OMA.S_oeis_a299635

structure Round where
  a : ℕ
  b : ℕ
  c : ℕ
  as : ℕ
  bs : ℕ
  cs : ℕ
deriving DecidableEq

def put (mask k : ℕ) := mask ||| (1 <<< k)

def occupied (s : Round) := s.as ||| s.bs ||| s.cs

def scan (mask : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | fuel+1, lo => if mask.testBit lo then scan mask fuel (lo+1) else lo

def firstFree (mask lo : ℕ) := scan mask (mask.log2+1) lo

def advance (s : Round) : Round :=
  let a := firstFree (occupied s) (2*s.b)
  let b := firstFree (put (occupied s) a) (s.b+1)
  ⟨a,b,a+b,put s.as a,put s.bs b,put s.cs (a+b)⟩

def prefixRound : ℕ → Round
  | 0 => ⟨1,2,3,2,4,8⟩
  | n+1 => advance (prefixRound n)

/-- Clear the common positive denominator of each discrepancy. -/
def Statement : Prop :=
  ∀ i : Fin 3, ∀ K : ℤ, ∃ m n : ℕ,
    (match i.val with
    | 0 => 3*(prefixRound m).a - 11*(m:ℤ)
    | 1 => 6*(prefixRound m).b - 11*(m:ℤ)
    | _ => 2*(prefixRound m).c - 11*(m:ℤ)) < -K ∧
    K < (match i.val with
    | 0 => 3*(prefixRound n).a - 11*(n:ℤ)
    | 1 => 6*(prefixRound n).b - 11*(n:ℤ)
    | _ => 2*(prefixRound n).c - 11*(n:ℤ))

theorem main : Statement := by sorry

end OMA.S_oeis_a299635
