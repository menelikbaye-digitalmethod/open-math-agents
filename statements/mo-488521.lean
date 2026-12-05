import Mathlib

/-!
# Simultaneous Artin approximation on a connected étale neighborhood

Source: https://mathoverflow.net/questions/488521
Credit: @futurum-dev

On a connected complex affine variety, suppose formal solutions of one polynomial
system are given in the completed local rings at finitely many closed points.
Must some connected étale neighborhood have a regular solution agreeing with all
of them to a prescribed order?

`main` gives a counterexample on the complex affine line. For the equation
`t² = t`, prescribe the constant formal solution `0` at the origin and `1` at
the point with coordinate one. No connected étale neighborhood admits a global
solution matching even their residues, i.e. approximation modulo the first
power of each maximal ideal already fails.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_488521

noncomputable abbrev line := Spec (CommRingCat.of (Polynomial ℂ))

noncomputable def point (a : ℂ) : line :=
  ⟨RingHom.ker (Polynomial.evalRingHom a), RingHom.ker_isPrime _⟩

abbrev completionAt (a : ℂ) :=
  AdicCompletion (IsLocalRing.maximalIdeal (line.presheaf.stalk (point a)))
    (line.presheaf.stalk (point a))

theorem main :
    ConnectedSpace line ∧ point 0 ≠ point 1 ∧
    IsClosed ({point 0} : Set line) ∧ IsClosed ({point 1} : Set line) ∧
    (0 : completionAt 0) ^ 2 = 0 ∧ (1 : completionAt 1) ^ 2 = 1 ∧
    ¬ ∃ (U : Scheme) (p : U ⟶ line), Etale p ∧ ConnectedSpace U ∧
      ∃ (u₀ u₁ : U), p u₀ = point 0 ∧ p u₁ = point 1 ∧
        ∃ t : Γ(U, ⊤), t ^ 2 = t ∧ U.Γevaluation u₀ t = 0 ∧ U.Γevaluation u₁ t = 1 := by
  sorry

end OMA.S_mo_488521
