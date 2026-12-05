import Mathlib

/-! # Singular fibers of an elliptic fibered K3 surface
Source: https://mathoverflow.net/questions/106206
-/

namespace OMA.S_mo_106206

/-- Kodaira symbols for the singular fibers (the index on the starred family starts at zero). -/
inductive Kodaira where
  | I (n : ℕ) -- I_(n+1)
  | II | III | IV
  | Istar (n : ℕ)
  | IVstar | IIIstar | IIstar
  deriving DecidableEq

/-- The topological Euler numbers in Kodaira's table. -/
def Kodaira.euler : Kodaira → ℕ
  | .I n => n + 1
  | .II => 2
  | .III => 3
  | .IV => 4
  | .Istar n => n + 6
  | .IVstar => 8
  | .IIIstar => 9
  | .IIstar => 10

/-- Intersection pairing in the standard basis of the Picard lattice U(k). -/
def intersection (k : ℕ) (x y : ℤ × ℤ) : ℤ :=
  (k : ℤ) * (x.1 * y.2 + x.2 * y.1)

/-- The numerical interface for a genus-one fibered complex K3 with Picard lattice U(k).
K3 fibrations have no multiple fibers; the singular fibers are indexed individually.
The smooth fiber class is nonzero and has square zero. The component clause is the
part of the Kodaira table saying every reducible fiber has a smooth rational
component: its square is -2 by adjunction and it pairs to zero with a smooth fiber.
The last field is additivity of topological Euler number for the fibration. -/
structure Fibration (k : ℕ) (B : Type*) [Fintype B] where
  fiber : ℤ × ℤ
  nonzero : fiber ≠ 0
  isotropic : intersection k fiber fiber = 0
  kind : B → Kodaira
  component : ∀ b, kind b ≠ .I 0 → kind b ≠ .II →
    ∃ c : ℤ × ℤ, intersection k fiber c = 0 ∧ intersection k c c = -2
  euler_total : ∑ b, (kind b).euler = 24

/-- The conclusion holds both for U and for every positive scaling U(k).
With n counting I₁ and m counting II the Euler identity is n + 2m = 24. -/
theorem main : ∀ (k : ℕ), 0 < k → ∀ (B : Type) [Fintype B]
    (S : Fibration k B),
    (∀ b, S.kind b = .I 0 ∨ S.kind b = .II) ∧
    ((Finset.univ.filter (fun b => S.kind b = .I 0)).card +
      2 * (Finset.univ.filter (fun b => S.kind b = .II)).card = 24) := by
  sorry

end OMA.S_mo_106206
