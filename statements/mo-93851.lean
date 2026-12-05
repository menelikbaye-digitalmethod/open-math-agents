import Mathlib
/-! # Failure of restriction to descend to first-order deformation classes
Source: https://mathoverflow.net/questions/93851

Counterexample: f = xy + y³ + z² + w². Its Jacobian ideal is
(y, x+3y², 2z, 2w); including f gives the ambient Tjurina ideal below.
The section x=0 has Tjurina algebra C[y]/(y²), after eliminating z,w.
The final assertion says there is not even a set map compatible with restriction
of equation perturbations. The first two assertions check that both critical
loci consist solely of the origin (and both equations vanish there).
-/
namespace OMA.S_mo_93851
abbrev R := MvPolynomial (Fin 4) ℂ
noncomputable def f : R := MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2
noncomputable def J : Ideal R := Ideal.span {f, MvPolynomial.X 1, MvPolynomial.X 0 + 3 * MvPolynomial.X 1 ^ 2, 2 * MvPolynomial.X 2, 2 * MvPolynomial.X 3}
noncomputable def K : Ideal (Polynomial ℂ) := Ideal.span {Polynomial.X ^ 2}
noncomputable def restrict : R →+* Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 1 then Polynomial.X else 0)
theorem main :
 (∀ x y z w : ℂ, y = 0 → x + 3*y^2 = 0 → 2*z = 0 → 2*w = 0 → x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0) ∧
 (∀ y z w : ℂ, 3*y^2 = 0 → 2*z = 0 → 2*w = 0 → y = 0 ∧ z = 0 ∧ w = 0) ∧
 ¬ ∃ F : (R ⧸ J) → (Polynomial ℂ ⧸ K), ∀ p : R,
 F (Ideal.Quotient.mk J p) = Ideal.Quotient.mk K (restrict p) := by sorry
end OMA.S_mo_93851
