import Mathlib
/-! # Schur polynomials are polynomials but also sequences on a lattice?
https://mathoverflow.net/questions/433311

Use the diagonal torus of GL(n), with character lattice Z^n and roots e_i-e_j.
The polynomial characters occupy the nonnegative orthant. The correspondence
below applies to the actual polynomial without any choice of symmetric basis.
-/
namespace OMA.S_mo_433311
abbrev Exp (n : ℕ) := Fin n →₀ ℕ
abbrev Weight (n : ℕ) := Fin n → ℤ

def wt {n : ℕ} (a : Exp n) : Weight n := fun i => (a i : ℤ)

noncomputable def sequence {n : ℕ} (p : MvPolynomial (Fin n) ℚ) : Weight n →₀ ℚ :=
  p.support.sum fun a => Finsupp.single (wt a) (p.coeff a)

noncomputable def exponent {n : ℕ} (w : Weight n) : Exp n := Finsupp.equivFunOnFinite.symm (fun i => (w i).toNat)

noncomputable def polynomial {n : ℕ} (f : Weight n →₀ ℚ) : MvPolynomial (Fin n) ℚ :=
  f.support.sum fun w => MvPolynomial.monomial (exponent w) (f w)

theorem main : ∀ n : ℕ, 0 < n →
  (∀ p : MvPolynomial (Fin n) ℚ, (∀ a : Exp n, sequence p (wt a) = p.coeff a) ∧ polynomial (sequence p) = p) ∧
  (∀ f : Weight n →₀ ℚ, (∀ w ∈ f.support, ∀ i, 0 ≤ w i) → sequence (polynomial f) = f) := by sorry
end OMA.S_mo_433311
