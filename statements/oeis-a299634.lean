import Mathlib

/-!
# Unbounded discrepancies in Kimberling's greedy complementary triple

A299634, A299635 and A299636 give the same three greedy sequences and ask,
among other questions, whether each discrepancy with its proposed linear
growth is unbounded in both directions. The construction also appears in Table 9
of Kimberling and Moses, *Linear Complementary Equations and Systems* (2019).
This statement concerns the three two-sided unboundedness conjectures.

Each bit mask records the integers already used in one sequence. The search
starts at 2b for the new a and at b+1 for the new b, because all positive
integers through the previous b have already been placed. A search with a
mask of binary length L always finds an unused integer within L+1 steps.
-/

namespace OMA.S_oeis_a299634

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

end OMA.S_oeis_a299634
