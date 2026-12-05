import Mathlib

/-! # Spin structures and divisibility of cohomology classes
Source: https://mathoverflow.net/questions/143083

In degree four on K(ℤ^n,2)=(ℂP∞)^n, an integral change of a real lift is a quadratic polynomial in the n integral degree-two generators. Write its coefficients as a matrix A (no symmetry convention: the coefficient of X_i X_j is A_ij+A_ji). Evaluation after pullback is contraction against the cup-product pairings of the pullbacks of the generators. For closed spin four-manifolds these pairings are symmetric and even on the diagonal by Wu. Conversely the single spin manifold S²×S², with hyperbolic cup pairing and independently selectable degree-two classes, detects every obstruction below. Thus the asserted extra period does NOT hold for general G: already the mixed monomial for G=ℤ² has odd period. -/
namespace OMA.S_mo_143083

open Finset

/-- Evaluation of an integral lift ambiguity using the middle-dimensional pairing. -/
def period {n : ℕ} (A : Fin n → Fin n → ℤ) (P : Fin n → Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, A i j * P i j

/-- Exactly the ambiguities with even mixed coefficients have even periods. The first equivalence uses the Wu constraint; the second tests on the actual hyperbolic cohomology lattice of S²×S² (classes with coordinates u_i,v_i). -/
theorem main : ∀ (n : ℕ) (A : Fin n → Fin n → ℤ),
    ((∀ P : Fin n → Fin n → ℤ, (∀ i j, P i j = P j i) → (∀ i, 2 ∣ P i i) → 2 ∣ period A P) ↔
     (∀ i j, i ≠ j → 2 ∣ A i j + A j i)) ∧
    ((∀ u v : Fin n → ℤ, 2 ∣ period A (fun i j => u i * v j + v i * u j)) ↔
     (∀ i j, i ≠ j → 2 ∣ A i j + A j i)) := by sorry

end OMA.S_mo_143083
