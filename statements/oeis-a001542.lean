import Mathlib

namespace OMA.S_oeis_a001542

/-- Positive integer right triangles, with the legs in increasing order. -/
structure Triangle where
  a : ℕ
  b : ℕ
  c : ℕ
  apos : 0 < a
  ab : a < b
  bc : b < c
  right : a^2 + b^2 = c^2

def perimeter (t : Triangle) : ℕ := t.a+t.b+t.c
def ratio (t : Triangle) : ℚ := (t.c : ℚ) / perimeter t

/-- A strict improvement over every triangle of smaller perimeter. -/
def record (f : Triangle → ℚ) (m : ℕ) : Prop :=
  ∃ t, perimeter t = m ∧ ∀ u, perimeter u < m → f t < f u

/-- Multiplication by 3+2√2, starting with the unit 1. -/
def pell : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => (3*(pell n).1+4*(pell n).2,2*(pell n).1+3*(pell n).2)

def lowerSeq (n : ℕ) : ℕ := (pell n).2
def upperSeq (n : ℕ) : ℕ := 2*n*(2*n-1)

/-- Lee's literal comparison to an integer and the two strict perimeter
record classifications for the hypotenuse/perimeter ratio. -/
def Statement : Prop :=
  (∀ k : ℕ, (∀ t : Triangle, ratio t < (k : ℚ)) ↔ 0 < k) ∧
  (∀ m, record ratio m ↔ ∃ n, m = lowerSeq (n+2)) ∧
  (∀ m, record (fun t => -ratio t) m ↔ ∃ n, m = upperSeq (n+2)) ∧
  lowerSeq 0 = 0 ∧ lowerSeq 1 = 2 ∧
  ∀ n, lowerSeq (n+2)+lowerSeq n=6*lowerSeq (n+1)

theorem main : Statement := by sorry

end OMA.S_oeis_a001542
