import Mathlib

/-!
Title: What criteria are there to determine if two projective varieties are projectively equivalent?
Source: https://mathoverflow.net/questions/136103

A necessary condition for projective equivalence is that the vector spans of
the nonzero representatives of the two projective sets have equal dimension.
-/
namespace OMA.S_mo_136103

theorem main : ∀ (K : Type) [Field K] (V W : Type)
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (Q : Set (Projectivization K V)) (R : Set (Projectivization K W))
    (e : V ≃ₗ[K] W),
    Projectivization.map (e : V →ₗ[K] W) e.injective '' Q = R →
    Module.finrank K (Submodule.span K {v : V | ∃ hv : v ≠ 0,
      Projectivization.mk K v hv ∈ Q}) =
    Module.finrank K (Submodule.span K {w : W | ∃ hw : w ≠ 0,
      Projectivization.mk K w hw ∈ R}) := by sorry

end OMA.S_mo_136103
