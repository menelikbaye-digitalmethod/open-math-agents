import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Find

/-!
# A permutation defined using Fibonacci intervals

Source: https://mathoverflow.net/questions/444050/permutation-and-its-binary-analog

This states the main permutation conjecture, separate from the question's
request for a binary analogue. For n>0, index n is the unique k>=1 with
fib(k+1)<=n<fib(k+2); thus the index k occurs fib(k) times, as in A072649.
The finite search bound n suffices since k<=fib(k+1). At zero index is zero.

The offset is the distance from the largest Fibonacci number at most n.
Zero and every Fibonacci number are fixed. In the other cases the formula
below is exactly the source formula, with its Iverson bracket implemented
by an if expression. Its subtracted quantities are nonnegative in the
branches where used; the proof establishes these bounds explicitly.
-/

namespace OMA.S_mo_444050

def idx (n : ℕ) : ℕ := Nat.findGreatest (fun k => Nat.fib (k + 1) ≤ n) n

def offset (n : ℕ) : ℕ := n - Nat.fib (idx n + 1)

def sequence (n : ℕ) : ℕ :=
  if n = 0 ∨ offset n = 0 then n else
  n - Nat.fib (idx (offset n - 1)) +
    if idx n % 2 = idx (offset n - 1) % 2 then Nat.fib (idx n - 2) else 0

theorem main : Function.Bijective sequence := by
  sorry

end OMA.S_mo_444050
