import Mathlib
/-! # Algebraic vs rational equivalence
Source: https://mathoverflow.net/questions/386732

The class is projective lines over algebraically closed fields. We use the
binary-form presentation: points are the affine roots and a point at infinity;
an effective divisor of degree d is the zero divisor of a binary form up to
scalar, represented by its dehomogenization. Families of such divisors are
parametrized by projective spaces (one for each d). Differences from pencils
suffice for algebraic equivalence: a connected family has fixed degree, and
any two distinct binary forms up to scalar of the same degree are joined by
a line in their projective space. The first coordinate records the whole line.
-/
namespace OMA.S_mo_386732
open Polynomial
noncomputable def degree {k : Type*} : (Option k →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ
noncomputable def zeroDiv {k : Type*} [Field k] (d : ℕ) (p : k[X]) : Option k →₀ ℤ :=
  (p.roots.map (fun a => Finsupp.single (some a) (1 : ℤ))).sum + Finsupp.single none ((d : ℤ) - (p.natDegree : ℤ))
abbrev Cycles (k : Type*) := ℤ × (Option k →₀ ℤ)
noncomputable def rational {k : Type*} [Field k] : AddSubgroup (Cycles k) :=
  AddSubgroup.closure {z | ∃ p q : k[X], p ≠ 0 ∧ q ≠ 0 ∧ z = (0, zeroDiv 0 p - zeroDiv 0 q)}
noncomputable def algebraic {k : Type*} [Field k] : AddSubgroup (Cycles k) :=
  AddSubgroup.closure {z | ∃ (d : ℕ) (p q : k[X]), p.natDegree ≤ d ∧ q.natDegree ≤ d ∧
    (∀ t : k, (1 - C t) * p + C t * q ≠ 0) ∧ z = (0, zeroDiv d p - zeroDiv d q)}
theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (Z W : Cycles k),
    (Z - W ∈ algebraic ↔ Z - W ∈ rational) ∧
    (Z - W ∈ rational ↔ Z.1 = W.1 ∧ degree Z.2 = degree W.2) := by sorry
end OMA.S_mo_386732
