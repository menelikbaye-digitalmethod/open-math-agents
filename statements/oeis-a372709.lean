import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# OEIS A372709, boundary rows and cumulative divisor sums
Source: https://oeis.org/A372709
Comparison: https://oeis.org/A372674
Credit: @NOELOO6

The row is the last row of the positive n by n multiplication table,
the square includes the whole table, and the triangle sums the first
n rows of the sequence. The conjectured row/square ratio is 1/2.
Its actual limit is zero. The half-square asymptotic holds for the
cumulative sequence.
-/

namespace OMA.S_oeis_a372709
open Finset Filter Topology

def count (m : ℕ) := m.divisors.card
def row (f : ℕ → ℕ) (n : ℕ) := ∑ k∈range n,f (n*(k+1))
def square (f : ℕ → ℕ) (n : ℕ) := ∑ j∈range n,∑ k∈range n,f ((j+1)*(k+1))
def triangle (f : ℕ → ℕ) (n : ℕ) := ∑ j∈range n,row f (j+1)

theorem main :
    Tendsto (fun n : ℕ => (row count n:ℝ)/square count n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (triangle count n:ℝ)/square count n) atTop (𝓝 (1/2:ℝ)) := by
  sorry

end OMA.S_oeis_a372709
