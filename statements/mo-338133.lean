import Mathlib

/-!
# The strong no-loop question for uniserial modules

Source: https://mathoverflow.net/questions/338133
Credit: @romechenko

The Kronecker path algebra has dimension four over the base field. Its
representation with one dimension at each vertex and arrow maps 1 and 0
is uniserial, has projective dimension one, and has a nonsplit self-extension.
The self-extension is stated as a short exact sequence with no section.
-/

namespace OMA.S_mo_338133

open CategoryTheory

universe u

def IsUniserial {A : Type u} [Ring A] (M : ModuleCat.{u} A) : Prop :=
  ∀ U V : Submodule A M, U ≤ V ∨ V ≤ U

def HasNonsplitSelfExtension {A : Type u} [Ring A] (M : ModuleCat.{u} A) : Prop :=
  ∃ (E : ModuleCat.{u} A) (i : M →ₗ[A] E) (q : E →ₗ[A] M),
    Function.Injective i ∧ Function.Surjective q ∧ LinearMap.range i = LinearMap.ker q ∧
    ¬ ∃ s : M →ₗ[A] E, q.comp s = LinearMap.id

/-- A finite-dimensional algebra over any field gives a counterexample
to replacing simple modules by uniserial modules in the strong no-loop theorem. -/
theorem main :
    ∀ (K : Type u) [Field K],
      ∃ (A : Type u) (r : Ring A),
        letI := r
        ∃ a : Algebra K A,
          letI := a
          ∃ (M : ModuleCat.{u} A) (m : Module K M),
            letI := m
            IsScalarTower K A M ∧ FiniteDimensional K A ∧
            Module.finrank K A = 4 ∧ Module.finrank K M = 2 ∧
            IsUniserial M ∧ HasNonsplitSelfExtension M ∧ projectiveDimension M = 1 := by
  sorry

end OMA.S_mo_338133
