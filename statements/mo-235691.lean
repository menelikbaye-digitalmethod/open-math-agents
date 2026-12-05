import Mathlib

namespace OMA.S_mo_235691

open Finset MvPolynomial

/-- The orbit factors are indexed by the possible images of the last `n - m` indices. -/
noncomputable def orbitPolynomial (n m : ℕ) : Polynomial (MvPolynomial (Fin n) ℤ) :=
  ∏ s ∈ (univ : Finset (Fin n)).powersetCard (n - m),
    (Polynomial.X - Polynomial.C (∏ i ∈ s, (X i : MvPolynomial (Fin n) ℤ) ^ m))

/-- The coefficient of `T^(n.choose m - j)` has a unique expression in the elementary
symmetric functions, and this expression has ordinary total degree at most `j * m`. -/
theorem main : ∀ (n m j : ℕ), m ≤ n → j ≤ n.choose m →
    ∃! A : MvPolynomial (Fin n) ℤ,
      aeval (fun i : Fin n => esymm (Fin n) ℤ (i.val + 1)) A =
        (orbitPolynomial n m).coeff (n.choose m - j) ∧
      A.totalDegree ≤ j * m := by
  sorry

end OMA.S_mo_235691
