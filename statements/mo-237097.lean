import Mathlib

/-!
# Projection of a projective intersection of quadrics

Source: https://mathoverflow.net/questions/237097

Let the irreducible locus A be given by tx = p and ty = q for ternary
quadratic forms. The question asks why the image under projection avoids
[0:0:1]. If the image contains this point, then A is contained in the line
x = y = 0. The coordinate rule also has a base point on A, so it cannot
give an isomorphism from all of A into the plane cubic yp = xq.
-/

namespace OMA.S_mo_237097

abbrev PlaneCoords := Fin 3 → ℂ
abbrev SpaceCoords := PlaneCoords × ℂ
abbrev Plane := Projectivization ℂ PlaneCoords
abbrev Space := Projectivization ℂ SpaceCoords

structure Quadric where
  xx : ℂ
  xy : ℂ
  xz : ℂ
  yy : ℂ
  yz : ℂ
  zz : ℂ

def xPart (p : Quadric) (v : PlaneCoords) : ℂ :=
  p.xx * v 0 + p.xy * v 1 + p.xz * v 2

def yPart (p : Quadric) (v : PlaneCoords) : ℂ :=
  p.yy * v 1 + p.yz * v 2

def quad (p : Quadric) (v : PlaneCoords) : ℂ :=
  v 0 * xPart p v + v 1 * yPart p v + p.zz * v 2 ^ 2

def intersection (p q : Quadric) : Set Space :=
  {P | ∀ (v : SpaceCoords) (hv : v ≠ 0), Projectivization.mk ℂ v hv = P →
    v.2 * v.1 0 = quad p v.1 ∧ v.2 * v.1 1 = quad q v.1}

def cubic (p q : Quadric) : Set Plane :=
  {P | ∃ (v : PlaneCoords) (hv : v ≠ 0), Projectivization.mk ℂ v hv = P ∧
    v 1 * quad p v = v 0 * quad q v}

abbrev HomogeneousPolynomial := MvPolynomial (Fin 4) ℂ

def coordinates (v : SpaceCoords) : Fin 4 → ℂ := ![v.1 0, v.1 1, v.1 2, v.2]

def projectiveZeros (g : HomogeneousPolynomial) : Set Space :=
  {P | ∀ (v : SpaceCoords) (hv : v ≠ 0), Projectivization.mk ℂ v hv = P →
    MvPolynomial.eval (coordinates v) g = 0}

abbrev zariski : TopologicalSpace Space :=
  TopologicalSpace.generateFrom
    {U | ∃ (g : HomogeneousPolynomial) (d : ℕ), g.IsHomogeneous d ∧
      U = (projectiveZeros g)ᶜ}

def axis : Set Space :=
  projectiveZeros (MvPolynomial.X 0) ∩ projectiveZeros (MvPolynomial.X 1)

noncomputable def thirdPoint : Plane :=
  Projectivization.mk ℂ (![0, 0, 1] : PlaneCoords) (by
    intro h
    have hz := congrFun h 2
    change (1 : ℂ) = 0 at hz
    exact one_ne_zero hz)

def dropsLastCoordinate (P : Space) (Q : Plane) : Prop :=
  ∃ (v : SpaceCoords) (hv : v ≠ 0) (hfst : v.1 ≠ 0),
    Projectivization.mk ℂ v hv = P ∧ Projectivization.mk ℂ v.1 hfst = Q

theorem main : ∀ p q : Quadric, @IsIrreducible Space zariski (intersection p q) →
    (∀ P ∈ intersection p q, dropsLastCoordinate P thirdPoint →
      intersection p q ⊆ axis) ∧
    (¬ ∃ f : intersection p q → cubic p q,
      ∀ P : intersection p q, dropsLastCoordinate P.1 (f P).1) := by
  sorry

end OMA.S_mo_237097
