import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Choose

/-!
# When does Hochschild homology commute with infinite products?

Source: https://mathoverflow.net/questions/204774

For a countable family of associative algebras over an arbitrary field, the canonical
map from the zeroth Hochschild homology of the product to the product of the zeroth
Hochschild homologies is an isomorphism exactly when the commutator widths of the
factors are uniformly bounded outside a finite set of indices. A width bound `B`
means every element of the commutator subspace is a sum of at most `B` commutators.
Zero commutators pad shorter sums to length `B`. The exceptional factors can
have arbitrary commutator width.

The commutator subspace is a linear span, and the canonical map is induced by the
coordinate projections on the resulting vector space quotients. The formulation
also covers nonunital associative algebras.
-/

namespace OMA.S_mo_204774

universe u v

variable (𝕜 : Type u) [Field 𝕜]

/-- The subspace spanned by the commutators of an associative algebra. -/
def commutatorSubspace (A : Type v) [NonUnitalRing A] [Module 𝕜 A] : Submodule 𝕜 A :=
  Submodule.span 𝕜 (Set.range fun p : A × A => ⁅p.1, p.2⁆)

/-- Zeroth Hochschild homology over the common base field. -/
abbrev HH0 (A : Type v) [NonUnitalRing A] [Module 𝕜 A] :=
  A ⧸ commutatorSubspace 𝕜 A

/-- A sum of at most the given number of commutators, with zero padding allowed. -/
def IsCommutatorSum {A : Type v} [NonUnitalRing A] (n : ℕ) (x : A) : Prop :=
  ∃ a b : Fin n → A, x = ∑ j, ⁅a j, b j⁆

/-- The canonical comparison map, induced by the projections from the product algebra. -/
def comparison (A : ℕ → Type v) [∀ i, NonUnitalRing (A i)] [∀ i, Module 𝕜 (A i)] :
    HH0 𝕜 (∀ i, A i) →ₗ[𝕜] (∀ i, HH0 𝕜 (A i)) :=
  LinearMap.pi fun i =>
    (commutatorSubspace 𝕜 (∀ j, A j)).mapQ (commutatorSubspace 𝕜 (A i))
      (LinearMap.proj i) <| by
        apply Submodule.span_le.mpr
        rintro _ ⟨⟨a, b⟩, rfl⟩
        change ⁅a i, b i⁆ ∈ commutatorSubspace 𝕜 (A i)
        exact Submodule.subset_span ⟨(a i, b i), rfl⟩

theorem main :
    ∀ (𝕜 : Type u) [Field 𝕜] (A : ℕ → Type v)
      [∀ i, NonUnitalRing (A i)] [∀ i, Module 𝕜 (A i)]
      [∀ i, IsScalarTower 𝕜 (A i) (A i)] [∀ i, SMulCommClass 𝕜 (A i) (A i)],
      Function.Bijective (comparison 𝕜 A) ↔
        ∃ N B : ℕ, ∀ i ≥ N, ∀ x ∈ commutatorSubspace 𝕜 (A i), IsCommutatorSum B x := by sorry

end OMA.S_mo_204774
