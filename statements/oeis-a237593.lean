import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Nested symmetric Dyck paths and the sum of divisors
Source: https://oeis.org/A237593 (Omar E. Pol, 2014)
Credit: @NOELOO6

The half path starts at (n,0) and takes the run lengths computed from
partitions into consecutive positive parts, alternating up and left.
The other half is its reflection traversed in reverse. The ordinate
on x−y=s is min(x,y). Each unit step changes that diagonal coordinate
by one, so linear interpolation recovers the full edges. Taking |s|
uses the symmetry. The shoelace sum is twice the ordinary area.
Höft previously studied these paths and proved the divisor-area result.
-/
namespace OMA.S_oeis_a237593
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
def half (n : ℕ) : List (ℤ×ℤ) := ((n:ℤ),0)::walk (n,0) true (lengths n 1 (r n))
def full (n : ℕ) : List (ℤ×ℤ) := half n++(half n).reverse.map Prod.swap++[(0,0)]
def area2 (n : ℕ) := |crossSum (0,0) (full n)|

def upSteps (v : Bool) : List ℕ → ℕ → ℕ
  | [],_ => 0
  | d::ds,j => (if v then min d j else 0)+upSteps (!v) ds (j-d)
def y (n t : ℕ) := upSteps true (lengths n 1 (r n)) (n-t)
noncomputable def ordinate (n : ℕ) (s : ℝ) : ℝ :=
  let t := ⌊|s|⌋₊
  let z := |s|-(t:ℝ)
  (1-z)*y n t+z*y n (t+1)

theorem main : (∀ n, area2 n=2*∑ m∈Icc 1 n, ∑ d∈m.divisors, (d:ℤ)) ∧
    (∀ (n : ℕ) (s : ℝ), |s|≤n → ordinate n s≤ordinate (n+1) s) ∧
    ∀ n, area2 (n+1)-area2 n=2*∑ d∈(n+1).divisors, (d:ℤ) := by
  sorry

end OMA.S_oeis_a237593
