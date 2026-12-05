import Mathlib

namespace OMA.S_mo_157055

universe u

/-- Local cohomology is Noetherian in every degree strictly below the module dimension.
In degree zero we use its description as the submodule killed by powers of the maximal ideal. -/
def GeneralizedCohenMacaulay (R : Type u) [CommRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) : Prop :=
  ∀ i : ℕ, (i : WithBot ℕ∞) < Module.supportDim R M →
    match i with
    | 0 => IsNoetherian R ((IsLocalRing.maximalIdeal R).primaryComponent M)
    | n + 1 => IsNoetherian R ((localCohomology (IsLocalRing.maximalIdeal R) (n + 1)).obj M)

/-- A maximal generalized Cohen–Macaulay module has the dimension of its base ring. -/
def MaximalGeneralizedCohenMacaulay (R : Type u) [CommRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) : Prop :=
  Module.supportDim R M = ringKrullDim R ∧ GeneralizedCohenMacaulay R M

/-- The syzygies in a minimal free resolution are successive kernels of finite free covers.
A cover is minimal when its kernel lies in the maximal ideal times the free module. -/
def IsSyzygy (R : Type u) [CommRing R] [IsLocalRing R] :
    ℕ → ModuleCat.{u} R → ModuleCat.{u} R → Prop
  | 0, M, N => Nonempty (N ≃ₗ[R] M)
  | n + 1, M, N => ∃ (F : ModuleCat.{u} R), Module.Free R F ∧ Module.Finite R F ∧
      ∃ f : F →ₗ[R] M, Function.Surjective f ∧
        LinearMap.ker f ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R F) ∧
        IsSyzygy R n (ModuleCat.of R (LinearMap.ker f)) N

/-- MathOverflow 157055 asks whether taking the dimension-th syzygy over a generalized
Cohen–Macaulay local Noetherian ring preserves maximal generalized Cohen–Macaulay modules. -/
theorem main :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (d : ℕ),
      ringKrullDim R = d → GeneralizedCohenMacaulay R (ModuleCat.of R R) →
      ∀ (M : ModuleCat.{u} R) [Module.Finite R M], MaximalGeneralizedCohenMacaulay R M →
      ∀ N : ModuleCat.{u} R, IsSyzygy R d M N → MaximalGeneralizedCohenMacaulay R N := by
  sorry

end OMA.S_mo_157055
