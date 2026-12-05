import Mathlib

/-!
# Clark Kimberling's integer generation tree, OEIS A242364

Start at 1 and apply doubling, x ↦ 1−x, and x ↦ 2−x. The source's
Mathematica program removes earlier generations. Accordingly, a vertex
belongs to the row of its minimum path length. Row 1 has distance zero.
The sign assertion begins at row 2. For the parity assertion both ordinary
nonnegative Fibonacci indices are defined from row 3 onward.

Sources: https://oeis.org/A242364, https://oeis.org/A242365.
Credit: Clark Kimberling (conjectures), Robert Leshner (@rleshner,
formalization).
-/

namespace OMA.S_oeis_a242364

open Finset

def children (s : Finset ℤ) : Finset ℤ :=
  s.image (fun x => 2*x) ∪ s.image (fun x => 1-x) ∪ s.image (fun x => 2-x)

def ball : ℕ → Finset ℤ
  | 0 => {1}
  | d+1 => ball d ∪ children (ball d)

/-- The shell at distance d is printed as row d+1. -/
def shell : ℕ → Finset ℤ
  | 0 => ball 0
  | d+1 => ball (d+1) \ ball d

def positives (s : Finset ℤ) := s.filter (0 < ·)
def evens (s : Finset ℤ) := s.filter Even
def odds (s : Finset ℤ) := s.filter Odd

theorem main :
    (∀ d : ℕ, 1 ≤ d → (shell d).card = 2*Nat.fib d ∧
      2*(positives (shell d)).card = (shell d).card) ∧
    (∀ d : ℕ, 2 ≤ d → (evens (shell d)).card = 2*Nat.fib (d-1) ∧
      (odds (shell d)).card = 2*Nat.fib (d-2)) := by sorry

end OMA.S_oeis_a242364
