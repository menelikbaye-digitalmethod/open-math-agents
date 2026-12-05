import Mathlib

/-!
# Isometries between subspaces of finite-dimensional ℓᵖ

Source: https://mathoverflow.net/questions/291030
Credit: @marcusbuffett

For a positive even integer (p), raising the ℓᵖ norm to the power
(p) gives a homogeneous polynomial in the coordinates of any chosen
basis. Two subspaces are linearly isometric exactly when their
polynomials agree after an invertible linear change of coordinates.
-/

open MvPolynomial

namespace OMA.S_mo_291030

noncomputable def normForm {d n : ℕ} (p : ℕ)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin n, (∑ j : Fin d, C (A (Pi.single j 1) i) * X j) ^ p

theorem main :
    ∀ (d n p : ℕ), 0 < p → Even p →
      ∀ (A B : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
        Function.Injective A → Function.Injective B →
        ((∃ e : A.range ≃ₗ[ℝ] B.range, ∀ x : A.range,
          ∑ i : Fin n, |(e x : Fin n → ℝ) i| ^ p =
            ∑ i : Fin n, |(x : Fin n → ℝ) i| ^ p) ↔
        ∃ T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ),
          normForm p A = normForm p (B.comp T.toLinearMap)) := by
  sorry

end OMA.S_mo_291030
