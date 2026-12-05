import Mathlib

/-!
# MathOverflow 353651

Source: https://mathoverflow.net/questions/353651

Suppose K is a field, V is a K-variety (finite type reduced separated K-scheme),
and p, q are K-points of V. Must there be an open subset U of V containing both
p and q and a regular function f defined on U such that f(p) and f(q) are not equal?

The equivalent formulation below uses Mathlib's IsReduced, IsSeparated,
LocallyOfFiniteType and QuasiCompact (a morphism of finite type is locally of
finite type and quasi-compact). K-points are morphisms Spec K ⟶ V over the
structure morphism, and f(p) is the image of f in K via the structure sheaf of Spec K.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_353651

universe u

variable {K : Type u} [Field K]

/-- The unique point of `Spec K`. -/
abbrev specKPoint : Spec (.of K) := IsLocalRing.closedPoint K

/-- Evaluation of a regular function at a `K`-point whose image lies in the given open. -/
noncomputable def evalAt {V : Scheme.{u}} (p : Spec (.of K) ⟶ V) (U : V.Opens)
    (hp : p specKPoint ∈ U) (f : Γ(V, U)) : K :=
  (Scheme.ΓSpecIso (.of K)).hom
    (p.appLE U ⊤ (fun x _ => (Subsingleton.elim x specKPoint).symm ▸ hp) f)

theorem main :
    ∀ (V : Scheme.{u}) (w : V ⟶ Spec (.of K)),
      IsReduced V →
      IsSeparated w →
      LocallyOfFiniteType w →
      QuasiCompact w →
      ∀ (p q : Spec (.of K) ⟶ V),
        p ≫ w = 𝟙 (Spec (.of K)) →
        q ≫ w = 𝟙 (Spec (.of K)) →
        ∃ (U : V.Opens) (hp : p specKPoint ∈ U) (hq : q specKPoint ∈ U)
          (f : Γ(V, U)),
          evalAt p U hp f ≠ evalAt q U hq f := by
  sorry

end OMA.S_mo_353651
