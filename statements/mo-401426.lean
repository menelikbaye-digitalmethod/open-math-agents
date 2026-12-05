import Mathlib

/-!
# Cumulants as coefficients of degree-n polynomial and conditions for real roots

Source: https://mathoverflow.net/questions/401426
Credit: @marcusbuffett
-/

namespace OMA.S_mo_401426

open scoped BigOperators

open Polynomial

noncomputable def deletedProductSum {n : ℕ} (x : Fin n → ℝ) : ℝ[X] :=
  ∑ i : Fin n, ∏ j ∈ (Finset.univ.erase i), (X - C (x j))

noncomputable def elementarySum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℝ k)

noncomputable def powerSum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, x i ^ k

/-- The coefficients are scaled signed elementary symmetric sums.
Newton's identities relate them to the unnormalized moments, and the
adjacent-coefficient test is a weighted log-concavity inequality on those sums. -/
theorem main : ∀ (n : ℕ) (x : Fin n → ℝ), 0 < n →
    (∀ i : ℕ, i < n →
      (deletedProductSum x).coeff i =
        (i + 1 : ℝ) * (-1) ^ (n - (i + 1)) * elementarySum x (n - (i + 1))) ∧
    (∀ k : ℕ, 0 < k →
      (k : ℝ) * elementarySum x k =
        (-1 : ℝ) ^ (k + 1) * ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 < k),
          (-1 : ℝ) ^ a.1 * elementarySum x a.1 * powerSum x a.2) ∧
    (∀ i : ℕ, i + 2 < n →
      let c := (deletedProductSum x).coeff
      let e := elementarySum x
      let k := n - (i + 3)
      (0 ≤ c (i + 1) ^ 2 - 4 * c i * c (i + 2)) ↔
        4 * (i + 1 : ℝ) * (i + 3 : ℝ) * e (k + 2) * e k ≤
          (i + 2 : ℝ) ^ 2 * e (k + 1) ^ 2) := by
  sorry

end OMA.S_mo_401426
