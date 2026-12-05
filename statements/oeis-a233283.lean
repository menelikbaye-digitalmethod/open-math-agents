import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Order.Lattice.Nat

/-!
# The record values and record positions of two Fibonacci sequences
Source: https://oeis.org/A233283
Credit: @NOELOO6

The entry rank of a positive integer is the least positive index of a
Fibonacci number divisible by it. A233287 takes the successive prefix
least common multiples of these ranks. A233284 takes the largest m
such that every positive integer at most m divides F(n). For n≥1
this maximum is at most F(n). Both record sequences start at index 1.
The theorem identifies the strict record values of the first with the
strict record positions of the second.
-/
namespace OMA.S_oeis_a233283
open Finset
noncomputable section
open Classical
def sourceRank (m : ℕ) := sInf {n : ℕ | 0<n ∧ m∣Nat.fib n}
def sourceLCM (m : ℕ) := (range m).lcm (fun j => sourceRank (j+1))
def sourceDepth (n : ℕ) :=
  ((range (Nat.fib n+1)).filter (fun m => ∀ i : ℕ,0 < i → i≤m → i∣Nat.fib n)).sup id

def recordAt (f : ℕ → ℕ) (n : ℕ) := 0<n ∧ ∀ k,0<k → k<n → f k<f n
theorem main : (∀ n,(∃ j,recordAt sourceLCM j ∧ sourceLCM j=n) ↔ recordAt sourceDepth n) ∧
    ∀ B,∃ n,B<n ∧ recordAt sourceDepth n := by
  sorry

end
end OMA.S_oeis_a233283
