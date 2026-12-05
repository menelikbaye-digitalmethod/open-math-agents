import Mathlib
/-! # Is there a classical version of Yetter-Drinfeld modules?
https://mathoverflow.net/questions/441431

The given classical double is presented by summand inclusions and vector-space
coordinates. `H` is the dual Lie algebra, identified by `dual`; `coG` and `coH`
are the coadjoint actions. Representations on V are Lie maps to End(V).
The mixed commutator identity is precisely the classical compatibility condition.
-/
namespace OMA.S_mo_441431
theorem main : ∀ {K G H D V : Type*} [Field K] [LieRing G] [LieAlgebra K G]
    [LieRing H] [LieAlgebra K H] [LieRing D] [LieAlgebra K D]
    [AddCommGroup V] [Module K V] (dual : H ≃ₗ[K] Module.Dual K G)
    (i : G →ₗ⁅K⁆ D) (j : H →ₗ⁅K⁆ D) (coords : D ≃ₗ[K] G × H),
    (∀ x, coords (i x) = (x, 0)) → (∀ a, coords (j a) = (0, a)) →
    ∀ (coG : G → H → H) (coH : H → G → G),
    (∀ x a y, dual (coG x a) y = -dual a ⁅x,y⁆) →
    (∀ a x b, dual b (coH a x) = -dual ⁅a,b⁆ x) →
    (∀ x a, ⁅i x, j a⁆ = j (coG x a) - i (coH a x)) →
    letI : LieRing (Module.End K V) := LieRing.ofAssociativeRing
    letI : LieAlgebra K (Module.End K V) := LieAlgebra.ofAssociativeAlgebra
    ∀ (ρ : G →ₗ⁅K⁆ Module.End K V) (τ : H →ₗ⁅K⁆ Module.End K V),
    (∀ x a, ⁅ρ x, τ a⁆ = τ (coG x a) - ρ (coH a x)) ↔
    ∃! π : D →ₗ⁅K⁆ Module.End K V, π.comp i = ρ ∧ π.comp j = τ := by sorry
end OMA.S_mo_441431
