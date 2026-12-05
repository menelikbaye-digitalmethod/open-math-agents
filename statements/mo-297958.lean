import Mathlib

/-!
# MathOverflow 297958

Source: https://mathoverflow.net/questions/297958

Let `S` be an affine scheme. A group scheme `G → S` is linear if it
admits an `S`-group morphism to some `GL_{n,S}` with trivial kernel
(equivalently: a monomorphism of group functors into `GL_n`, recorded
here on `T`-points). If `H` is a central closed subgroup of a linear
group scheme `G` and the fpqc quotient sheaf `G/H` is representable
by a flat group `S`-scheme, is that quotient itself linear?

The post allows additional mild hypotheses (for instance regularity of
`S`, smoothness of `G`, or a closed embedding of `G` into `GL_n`) but
asks to avoid reductivity or a dimension bound on `S`. The comments
only clarify that `G` (and hence `H`) should be assumed linear.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Opposite

namespace OMA.S_mo_297958

universe u

variable {S : Scheme.{u}}

/-- `T`-points of an `S`-scheme `G` lying over a given structure map. -/
abbrev overPoints (G : Over S) {T : Scheme.{u}} (t : T ⟶ S) :=
  Over.mk t ⟶ G

/-- Multiplication of `T`-points, from the group-object structure. -/
noncomputable def overPointsMul {G : Over S} [GrpObj G]
    {T : Scheme.{u}} {t : T ⟶ S} (f g : overPoints G t) :
    overPoints G t :=
  lift f g ≫ μ[G]

/-- The identity `T`-point, pulled back from the unit section. -/
noncomputable def overPointsOne {G : Over S} [GrpObj G]
    {T : Scheme.{u}} {t : T ⟶ S} : overPoints G t :=
  toUnit (Over.mk t) ≫ η[G]

/-- A group scheme over `S` is linear if it admits a monomorphism of
group functors into `GL_n`, recorded on `T`-points. -/
def IsLinear (G : Over S) [GrpObj G] : Prop :=
  ∃ (n : ℕ)
    (ρ : ∀ {T : Scheme.{u}} (t : T ⟶ S),
      overPoints G t →
        Matrix.GeneralLinearGroup (Fin n) (Scheme.Γ.obj (op T))),
    (∀ {T : Scheme.{u}} (t : T ⟶ S) (f g : overPoints G t),
      ρ t (overPointsMul f g) = ρ t f * ρ t g) ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ S) (f g : overPoints G t),
        ρ t f = ρ t g → f = g

/-- `H` is a central subgroup of `G` via `ι`. -/
def IsCentral {G H : Over S} [GrpObj G] [GrpObj H]
    (incl : H ⟶ G) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ S) (g : overPoints G t) (h : overPoints H t),
    overPointsMul g (h ≫ incl) = overPointsMul (h ≫ incl) g

/-- `π : G → Q` has scheme-theoretic kernel `H`, identified via `ι`. -/
def IsKernel {G H Q : Over S} [GrpObj G] [GrpObj H] [GrpObj Q]
    (incl : H ⟶ G) (π : G ⟶ Q) : Prop :=
  incl ≫ π = toUnit H ≫ η[Q] ∧
    ∀ {T : Scheme.{u}} (t : T ⟶ S) (g : overPoints G t),
      g ≫ π = overPointsOne (t := t) →
        ∃! (h : overPoints H t), h ≫ incl = g

/-- If `H` is a central closed subgroup of a linear group scheme `G`
over an affine base, and `G/H` is representable by a flat group
scheme, is the quotient linear? -/
theorem main :
    ∀ (S : Scheme.{u}) [IsAffine S]
      (G H Q : Over S) [GrpObj G] [GrpObj H] [GrpObj Q]
      (incl : H ⟶ G) [IsMonHom incl] (π : G ⟶ Q) [IsMonHom π],
      IsClosedImmersion incl.left →
        IsCentral incl →
          Flat Q.hom →
            IsKernel incl π →
              IsLinear G →
                IsLinear Q := by
  sorry

end OMA.S_mo_297958
