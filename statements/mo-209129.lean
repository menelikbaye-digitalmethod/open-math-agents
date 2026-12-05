import Mathlib

/-!
# Algebraic integers with conjugates of fixed norm

Source: https://mathoverflow.net/questions/209129
-/

namespace OMA.S_mo_209129

open Polynomial

/-- Algebraic integers in some degree-`d` subfield of ℂ whose conjugates over ℚ
all have complex absolute value `n`. -/
def Q (n d : ℕ) : Set ℂ :=
  {z | IsIntegral ℤ z ∧
    (∃ K : IntermediateField ℚ ℂ, z ∈ K ∧ Module.finrank ℚ K = d) ∧
    ∀ w ∈ (minpoly ℚ z).aroots ℂ, ‖w‖ = (n : ℝ)}

/-- Enumerate integer coefficient vectors using the bounds from Viète's formulas. -/
def coefficientBox (n k : ℕ) : Finset (Fin (k + 1) → ℤ) :=
  Fintype.piFinset fun i : Fin (k + 1) =>
    let b := n ^ (k - i.val) * k.choose i.val
    (Finset.range (2 * b + 1)).image fun j : ℕ => (j : ℤ) - (b : ℤ)

/-- For each divisor of `d`, retain the monic irreducible candidates of that degree
whose complex roots have modulus `n`, and collect their roots. -/
noncomputable def enumerate (n d : ℕ) : Finset ℂ := by
  classical
  exact d.divisors.biUnion fun k =>
    (((coefficientBox n k).image (Polynomial.ofFn (k + 1))).filter fun p =>
      p.Monic ∧ p.natDegree = k ∧ Irreducible (p.map (algebraMap ℤ ℚ)) ∧
        ∀ w ∈ p.aroots ℂ, ‖w‖ = (n : ℝ)).biUnion fun p => (p.aroots ℂ).toFinset

/-- The bounded enumeration is exact for every positive radius and extension degree.
At radius one the orders are classified by Euler's totient. In a quadratic extension,
the list at every radius consists of the roots of the indicated explicit quadratics. -/
theorem main :
    (∀ n d : ℕ, 0 < n → 0 < d → Q n d = (enumerate n d : Set ℂ)) ∧
    (∀ d : ℕ, 0 < d → ∀ z : ℂ, z ∈ Q 1 d ↔
      ∃ m : ℕ, 0 < m ∧ m.totient ∣ d ∧ IsPrimitiveRoot z m) ∧
    (∀ n : ℕ, 0 < n → ∀ z : ℂ, z ∈ Q n 2 ↔
      ∃ t : ℤ, |t| ≤ 2 * (n : ℤ) ∧ z ^ 2 - (t : ℂ) * z + (n : ℂ) ^ 2 = 0) := by
  sorry

end OMA.S_mo_209129
