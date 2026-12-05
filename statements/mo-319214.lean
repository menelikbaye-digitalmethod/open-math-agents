import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Explicit description of injective hulls
Source: https://mathoverflow.net/questions/319214

The continuous dual of the completed local ring consists of linear functionals
to the discrete base field that vanish on some adic neighborhood of zero.
The localized ring acts by precomposition with multiplication, and this action
is restricted to the original ring.

At a closed point the base field is the given field and the embedded module
is the quotient by the maximal ideal. At a nonmaximal prime we describe the
hull by the same continuous dual construction over an auxiliary field inside
the local ring, over which its residue field is finite. The residue field at
a prime is the fraction field of the quotient by that prime.
-/

namespace OMA.S_mo_319214

open scoped DomMulAct

universe u v

/-- The submodule of linear functionals continuous for the adic topology and discrete target. -/
noncomputable def adicDual (F : Type u) {A : Type v} [Field F] [CommRing A] [Algebra F A]
    (m : Ideal A) : Submodule Aᵈᵐᵃ (AdicCompletion m A →ₗ[F] F) where
  carrier := {f | ∃ n : ℕ, ∀ x ∈ (m ^ n • ⊤ : Submodule A (AdicCompletion m A)), f x = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨n, hn⟩ ⟨j, hj⟩
    refine ⟨max n j, fun x hx => ?_⟩
    simp [hn x (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_left n j)) hx),
      hj x (Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_right n j)) hx)]
  smul_mem' := by
    rintro a f ⟨n, hn⟩
    exact ⟨n, fun x hx => hn _ (Submodule.smul_mem _ _ hx)⟩

/-- The continuous dual as a module over the original ring. -/
noncomputable abbrev dualModule (F : Type u) {R A : Type*} [Field F] [CommRing R] [CommRing A]
    [Algebra F A] [Algebra R A] (m : Ideal A) : Module R (adicDual F m) :=
  Module.compHom (R := Aᵈᵐᵃ) (adicDual F m)
    ((RingEquiv.toOpposite A).toRingHom.comp (algebraMap R A))

/-- An injective hull is an injective module with an essential embedding of the given module. -/
def IsHull (R M E : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] : Prop :=
  Module.Injective R E ∧ ∃ i : M →ₗ[R] E, Function.Injective i ∧
    ∀ x : E, x ≠ 0 → ∃ r : R, r • x ≠ 0 ∧ r • x ∈ LinearMap.range i

theorem main :
    ∀ (k : Type u) (R : Type v) [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
      (p : Ideal R) [p.IsPrime],
      (p.IsMaximal → (
        letI := dualModule (R := R) k (IsLocalRing.maximalIdeal (Localization.AtPrime p))
        IsHull R (R ⧸ p) (adicDual k (IsLocalRing.maximalIdeal (Localization.AtPrime p))))) ∧
      (¬ p.IsMaximal →
        ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : Algebra F (Localization.AtPrime p)),
          IsScalarTower k F (Localization.AtPrime p) ∧ Module.Finite F p.ResidueField ∧
          letI := dualModule (R := R) F (IsLocalRing.maximalIdeal (Localization.AtPrime p))
          IsHull R p.ResidueField (adicDual F (IsLocalRing.maximalIdeal (Localization.AtPrime p)))) := by
  sorry

end OMA.S_mo_319214
