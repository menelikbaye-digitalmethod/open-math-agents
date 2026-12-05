import Mathlib

namespace OMA.S_arxiv_2501_12623

universe u

noncomputable def extensionPointCount {F : Type u} [Field F] [Fintype F] {n r : ℕ}
    (equations : Fin r → MvPolynomial (Fin n) F) (m : ℕ) : ℕ :=
  Nat.card {x : Fin n → AlgebraicClosure F //
    (∀ i : Fin n, x i ^ (Fintype.card F ^ m) = x i) ∧
    (∀ j : Fin r, MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (equations j) = 0)}

noncomputable def pointCountSeries {F : Type u} [Field F] [Fintype F] {n r : ℕ}
    (equations : Fin r → MvPolynomial (Fin n) F) : PowerSeries ℚ :=
  PowerSeries.mk fun m : ℕ => (extensionPointCount equations (m + 1) : ℚ)

/-- The zeta-function total-degree bound from Theorem 1.1.2 and Remark (b). -/
theorem main :
    ∀ (F : Type u) [Field F] [Fintype F] (n r d : ℕ), 0 < n → 0 < r → 0 < d →
      ∀ equations : Fin r → MvPolynomial (Fin n) F,
        (∀ j, (equations j).totalDegree ≤ d) →
        ∃ P Q : Polynomial ℚ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧ IsCoprime P Q ∧
          P.natDegree + Q.natDegree ≤ 3 ^ r * (n + r - 1).choose (r - 1) * (2 * d + 1) ^ n ∧
          (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
            (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
              (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) * pointCountSeries equations := by
  sorry

end OMA.S_arxiv_2501_12623
