import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Adamson's conjecture on the prime-input Moessner triangle
Source: https://oeis.org/A125312
Credit: @NOELOO6

One input block consists of the next n successive primes. Each pass
circles and deletes its last entry and takes the partial sums of the
retained entries, continuing from the preceding block at that stage.
The circled entries form the triangle row (listed right to left).
The proposed finite fractional correction uses the natural logarithm.
-/
namespace OMA.S_oeis_a125312
open Finset Filter
open scoped Topology

def tri (n : ℕ) := n*(n+1)/2
noncomputable def primes (j : ℕ) := Nat.nth Nat.Prime (j-1)

def passes (raw : List ℕ) (carry : ℕ → ℕ) : ℕ → List ℕ
  | 0 => raw
  | t+1 =>
    let kept := (passes raw carry t).dropLast
    (List.range kept.length).map fun j =>
      carry (t+1) + ∑ i∈range (j+1),kept[i]?.getD 0

def circled (s : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 =>
    let raw := (List.range (n+1)).map fun i => s (tri n+(i+1))
    let prev := circled s n
    (List.range (n+1)).map fun t =>
      let xs := passes raw (fun k => prev[k]?.getD 0) t
      xs[xs.length-1]?.getD 0

theorem main : ∃ c : ℝ, 0≤c ∧ c<1 ∧
    Tendsto (fun n : ℕ => Real.log (circled primes n).sum-(2*n-3:ℝ)) atTop (𝓝 c) := by
  sorry

end OMA.S_oeis_a125312
