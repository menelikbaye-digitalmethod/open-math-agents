import Mathlib

/-! # Equivariant map between cones is flat?
https://mathoverflow.net/questions/319051

An affine-space counterexample. Polynomial parametrizations with polynomial
left inverses give closed affine subspaces (up to polynomial isomorphism).
The first parametrizes the whole reduced zero fiber; the second embeds a
strictly higher dimensional affine space in a nonzero fiber.
-/
namespace OMA.S_mo_319051

abbrev Aff (m : ℕ) := Fin m → ℂ

def PolyMap {a b : ℕ} (f : Aff a → Aff b) : Prop :=
  ∀ i, ∃ p : MvPolynomial (Fin a) ℂ, ∀ x, f x i = MvPolynomial.eval x p

theorem main : ∃ (n d : ℕ) (_ : 0 < n) (w : Fin (n+d) → ℤ)
    (f : Aff (n+d) → Aff n), PolyMap f ∧
    (∀ (t : ℂˣ) x i, f (fun j => ((t ^ w j : ℂˣ) : ℂ) * x j) i = (t : ℂ) * f x i) ∧
    (∃ (s : Aff d → Aff (n+d)) (r : Aff (n+d) → Aff d),
      PolyMap s ∧ PolyMap r ∧ Function.LeftInverse r s ∧ Set.range s = {x | f x = 0}) ∧
    ∃ (v : Aff n) (_ : v ≠ 0) (s : Aff (d+1) → Aff (n+d)) (r : Aff (n+d) → Aff (d+1)),
      PolyMap s ∧ PolyMap r ∧ Function.LeftInverse r s ∧ ∀ u, f (s u) = v := by sorry

end OMA.S_mo_319051
