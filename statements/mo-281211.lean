import Mathlib
/-! # Singular hypersurface containing subvariety of the same degree
https://mathoverflow.net/questions/281211

We use monomial projective parametrizations in the chart with first coordinate one.
The closure of a parametrized affine plane graph has a hypersurface equation if
its chart equation homogenizes without an extraneous factor at infinity.
The curve is the projective closure of a monomial parametrization: its degree-n
Hilbert function counts distinct exponents in products of n coordinates (the
monomials in one indeterminate are linearly independent).
-/
namespace OMA.S_mo_281211
open MvPolynomial
abbrev R := MvPolynomial (Fin 4) ℂ
def weights (a : Fin 4 → ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => (weights a n).biUnion (fun k => Finset.univ.image (fun i => k + a i))
noncomputable def pt (a : Fin 4 → ℕ) (t : ℂ) (i : Fin 4) := t ^ a i
/-- The surface on the first chart is a graph over the two free coordinates.
Nonvanishing of the restriction to the plane at infinity prevents extra components. -/
theorem main : ∃ (p : ℕ) (F : R) (g : ℂ → ℂ → ℂ) (a : Fin 4 → ℕ),
  p.Prime ∧ F.IsHomogeneous p ∧
  (∀ x y z : ℂ, eval ![1,x,y,z] F = z - g x y) ∧
  (∃ v : Fin 4 → ℂ, v 0 = 0 ∧ eval v F ≠ 0) ∧
  (∃ v : Fin 4 → ℂ, v ≠ 0 ∧ eval v F = 0 ∧ ∀ i, eval v (pderiv i F) = 0) ∧
  a 0 = 0 ∧ (∀ t, eval (pt a t) F = 0) ∧
  (∀ n, (weights a n).card = p*n+1) ∧
  (∀ c : Fin 4 → ℂ, (∀ t, ∑ i, c i * pt a t i = 0) → c = 0) := by sorry
end OMA.S_mo_281211
