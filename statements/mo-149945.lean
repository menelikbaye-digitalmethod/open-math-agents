import Mathlib

/-! # Maximal abelian extension of a quadratic extension of `ℚ_p`
Source: https://mathoverflow.net/questions/149945

The polynomial construction works for any local ring of integers with finite residue
field and a uniformizer. The coefficients lie in the base field, so the relative
Frobenius fixes them and we use ordinary composition iterates.
-/

namespace OMA.S_mo_149945

open Polynomial

/-- The zeroth iterate under composition is the identity `X`. -/
noncomputable def iterate {R : Type*} [CommRing R] (f : R[X]) : ℕ → R[X]
  | 0 => X
  | n + 1 => f.comp (iterate f n)

/-- The Lubin–Tate polynomial and the Eisenstein factors for successive levels
of primitive division points. -/
theorem main :
    ∀ (R : Type*) [CommRing R] [IsDomain R] [IsLocalRing R]
      [Finite (IsLocalRing.ResidueField R)] (π : R),
      π ∈ IsLocalRing.maximalIdeal R → π ∉ (IsLocalRing.maximalIdeal R)^2 →
      let q := Nat.card (IsLocalRing.ResidueField R)
      let f : R[X] := C π * X + X^q
      (X^2 : R[X]) ∣ f - C π * X ∧
      f.map (IsLocalRing.residue R) = X^q ∧
      (∀ n : ℕ, (iterate f n).Monic ∧ (iterate f n).natDegree = q^n ∧
        (iterate f n).map (IsLocalRing.residue R) = X^(q^n)) ∧
      (∀ n : ℕ, ∃ g : R[X], iterate f (n+1) = iterate f n * g ∧
        g.Monic ∧ g.natDegree = q^n * (q-1) ∧
        g.IsEisensteinAt (IsLocalRing.maximalIdeal R) ∧ Irreducible g) := by sorry

end OMA.S_mo_149945
