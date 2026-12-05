import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Area and short segments of the consecutive-partition staircase
Source: https://oeis.org/A237591 (Omar E. Pol and Hartmut F. W. Höft)
Credit: @NOELOO6

Enumerate actual partitions into consecutive positive integers. Their
cumulative counts determine the lengths of the alternating vertical
and horizontal segments. The closed polygon has twice its area equal
to the absolute shoelace sum. Höft gave an earlier divisor-area proof.
The short-segment range uses the equivalent integer bound n ≤ k(k+1).
The final limit specializes to the four ratios observed by Pol.
-/
namespace OMA.S_oeis_a237591
open Finset Filter
open scoped Topology

def parts (n k : ℕ) : Finset (List ℕ) :=
  ((Icc 1 n).filter fun a => (List.range' a k).sum≤n).image fun a => List.range' a k
def f (n k : ℕ) := (parts n k).card-(parts n (k+1)).card
def r (n : ℕ) := ((8*n+1).sqrt-1)/2
def lengths (n k : ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => f n k::lengths n (k+1) m

abbrev Point := ℤ×ℤ
def step (p : Point) (up : Bool) (d : ℕ) : Point :=
  if up then (p.1,p.2+d) else (p.1-d,p.2)
def walk (p : Point) (up : Bool) : List ℕ → List Point
  | [] => []
  | d::ds => step p up d::walk (step p up d) (!up) ds
def crossSum (p : Point) : List Point → ℤ
  | [] => 0
  | q::qs => (p.1*q.2-p.2*q.1)+crossSum q qs
def polygon (n : ℕ) : List Point :=
  ((n:ℤ),0)::walk (n,0) true (lengths n 1 (r n))++[(0,0)]

theorem main :
    (∀ n, |crossSum (0,0) (polygon n)|=∑ m∈Icc 1 n, ∑ d∈m.divisors, (d:ℤ)) ∧
    (∀ n k, 0<k → k≤r n → n≤k*(k+1) → f n k=1 ∨ f n k=2) ∧
    ∀ k : ℕ, 0<k → Tendsto (fun n : ℕ => (f n (k+1):ℝ)/(f n k:ℝ))
      atTop (𝓝 ((k:ℝ)/(k+2))) := by
  sorry

end OMA.S_oeis_a237591
