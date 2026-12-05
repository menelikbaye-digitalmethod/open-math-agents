import Mathlib

/-!
# The binary rewriting conjecture and five formulas for OEIS A353654

Mikhail Kurkov's sequence lists positive integers whose trailing binary zeros
are as numerous as the zeros preceding the final one. A247648 lists positive
odd integers whose binary digits contain no adjacent zeros. Both use increasing
integer order and index their first term by one.

The conjecture in the comments of https://oeis.org/A353654 rewrites the binary
digits of twice A247648(n-1) plus one by replacing 1 by 1 and 01 by 0. It says
that the resulting binary word is A353654(n) with its trailing zeros removed.
The first admissible index is n=2 because https://oeis.org/A247648 starts at 1.

The five formulas in the same entry use the Fibonacci blocks A072649 and
A130312, the number of zero runs in a Zeckendorf representation A213911,
the descending Fibonacci blocks A280514, and the Stolarsky zero count
A200650. For the last sequence we use Daniel Forgues's row algorithm at
https://oeis.org/A200650. For A343152 we use J. Parker Shectman's program
at https://oeis.org/A343152, which reflects every occupied Fibonacci place
i to r-i+1, including the final F₁ place. A348366 and A025480 are given
by their defining recurrences.

Credit: Mikhail Kurkov (A353654), N. J. A. Sloane (A247648), and Robert
Leshner (@rleshner, formalization).
-/

namespace OMA.S_oeis_a353654

/-- Append a list of most-significant-first binary digits to the prefix `p`. -/
def bits : ℕ → List Bool → ℕ
  | p, [] => p
  | p, b :: w => bits (2*p + b.toNat) w

/-- A suffix following a leading one, with every zero immediately followed by one. -/
def spaced : List Bool → Prop
  | [] => True
  | true :: w => spaced w
  | false :: true :: w => spaced w
  | _ => False

def admissible (x : ℕ) : Prop := ∃ w, spaced w ∧ x = bits 1 w

/-- A word with two endpoint ones has a unique possibly empty middle. The
one-bit word 1 supplies the extra first term. -/
def balanced (x : ℕ) : Prop :=
  x = 1 ∨ ∃ w : List Bool, x = bits 1 (w ++ true :: List.replicate (w.count false) false)

noncomputable def a (n : ℕ) := Nat.nth balanced (n-1)
noncomputable def b (n : ℕ) := Nat.nth admissible (n-1)

/-- Apply the two token rules from the left. A malformed input is rejected. -/
def rewrite : List Bool → Option (List Bool)
  | [] => some []
  | true :: w => (rewrite w).map (true :: ·)
  | false :: true :: w => (rewrite w).map (false :: ·)
  | _ => none

/-- The output ends with a one, so the zeros appended to produce `y` are all
of its trailing zeros. Both sides use their canonical binary words. -/
def rewritesCore (x y : ℕ) : Prop :=
  ∃ input core : List Bool, ∃ t : ℕ,
    x = bits 1 input ∧ rewrite (true :: input) = some (core ++ [true]) ∧
    y = bits 0 (core ++ true :: List.replicate t false)

/-- A072649 groups positive ranks into blocks of lengths F₁,F₂,... .
For m > 0 its value is the unique r with F_(r+1) ≤ m < F_(r+2). -/
def r (m : ℕ) := m.greatestFib - 1

/-- A130312 takes the value F_r throughout the rth Fibonacci block. -/
def f (m : ℕ) := m - Nat.fib (r m)
def g (m : ℕ) : ℕ := if m > 2*f m then 1 else 0

/-- Maximal Fibonacci indices in decreasing order, with F₁=1 as the last
place. Removing the largest summand is the algorithm in A343152. -/
def maxIndices (m : ℕ) : List ℕ :=
  if _h : 0 < m then r m :: maxIndices (f m) else []
termination_by m
decreasing_by
  have h₂ : 2 ≤ m.greatestFib := Nat.le_greatestFib.mpr (by simp; omega)
  exact Nat.sub_lt _h (Nat.fib_pos.mpr (by dsimp [r]; omega))

def reverseRank (m : ℕ) : ℕ :=
  ((maxIndices m).map (fun i => Nat.fib (r m-i+1))).sum

/-- A348366 appends the parity of the width drop on removing the largest
summand of the maximal Fibonacci expansion. -/
def reverseCode (m : ℕ) : ℕ :=
  if h : 1 < m then 2*reverseCode (f m) + (r m-r (f m))%2 else m
termination_by m
decreasing_by
  have h₂ : 2 ≤ m.greatestFib := Nat.le_greatestFib.mpr (by simp; omega)
  exact Nat.sub_lt (by omega) (Nat.fib_pos.mpr (by dsimp [r]; omega))

/-- A025480(2n)=n, A025480(2n+1)=A025480(n). -/
def stripOrdinal (m : ℕ) : ℕ :=
  if h : m%2=0 then m/2 else stripOrdinal (m/2)
termination_by m
decreasing_by apply Nat.div_lt_self <;> omega

/-- Daniel Forgues's row algorithm for A200650, the number of zero digits
in the Stolarsky representation. Row k ≥ 3 is the incremented row k-2
followed by row k-1. The index j is zero-based inside each row. -/
def stolRow : ℕ → ℕ → ℕ
  | 0,_ => 1
  | 1,_ => 0
  | 2,_ => 0
  | k+3,j => if j < Nat.fib (k+1) then 1+stolRow (k+1) j
               else stolRow (k+2) (j-Nat.fib (k+1))

def stolZeros (n : ℕ) : ℕ :=
  let m := n-1
  stolRow (r m) (m-Nat.fib (r m+1))

/-- A280514 counts down through rows of lengths F₂,F₃,... . -/
def countdown (k : ℕ) := Nat.fib (r (k+1)+2) - (k+1)

/-- Each pair of successive Zeckendorf ones bounds a run of zeros. A final
run also occurs unless the last one occupies the F₂ place. This includes
the empty representation of zero. -/
def zeroRuns (k : ℕ) := k.zeckendorf.length - (if 2 ∈ k.zeckendorf then 1 else 0)

def rewriteClaim : Prop := ∀ n : ℕ, 2 ≤ n → rewritesCore (2*b (n-1)+1) (a n)

/-- Index 0, below both positive sequences' offsets, is used only in the
iterated comparison g(0). Its value is zero since 0 > 2*f(0) is false. -/
theorem main :
    rewriteClaim ∧ a 1 = 1 ∧ a 2 = 3 ∧
    (∀ n, 2 < n →
      let m := n-1
      let h := a (f m+1)
      a n = 2^(g m)*(h+2^(Nat.log 2 h)*(2-g m))) ∧
    (∀ n, 1 < n →
      let m := n-1
      a n = 1+2^(r m)+∑ k ∈ Finset.range (r m), (1-g (f^[k] m))*2^(r m-1-k)) ∧
    (∀ n, 1 < n →
      a n = 2*(2+∑ k ∈ Finset.range (n-2), 2^(zeroRuns (countdown (k+1)-1)+1))
        - 2^(stolZeros n)) ∧
    (∀ n, 1 < n → stripOrdinal (a n-1) = reverseCode (reverseRank (n-1))) ∧
    (∀ n, 1 < n → a (Nat.fib n) = 2^(n-1)-1) := by
  sorry

end OMA.S_oeis_a353654
