import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
Can normalized negative Ehrhart evaluation always be interpreted as an
unsigned count? For dimension one the normalization is minus the evaluation.
Cells of a lattice polytopal complex in the real line are closed intervals
with integral endpoints, including singleton intervals.
Source: https://mathoverflow.net/questions/504059
-/

namespace OMA.S_mo_504059

structure LatticeComplex where
  cells : Finset (ℤ × ℤ)
  ordered : ∀ c ∈ cells, c.1 ≤ c.2
  endpoints : ∀ c ∈ cells, (c.1, c.1) ∈ cells ∧ (c.2, c.2) ∈ cells
  commonFace : ∀ c ∈ cells, ∀ d ∈ cells, c ≠ d → c.2 ≤ d.1 ∨ d.2 ≤ c.1
  oneDimensional : ∃ c ∈ cells, c.1 < c.2

def latticePoints (P : LatticeComplex) (t : ℤ) : Finset ℤ :=
  P.cells.biUnion fun c => Finset.Icc (t * c.1) (t * c.2)

theorem main :
    ∀ (P : LatticeComplex) (p : Polynomial ℤ),
      (∀ t : ℤ, 0 < t → p.eval t = ((latticePoints P t).card : ℤ)) →
      ∀ t : ℤ, 0 < t → 0 ≤ -(p.eval (-t)) := by sorry

end OMA.S_mo_504059
