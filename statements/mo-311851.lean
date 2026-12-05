import Mathlib

/-!
# Continuous functions and representing measures on the weak dual

Source: https://mathoverflow.net/questions/311851
Credit: @joaonevess

The question asks for an explanation of the following two assertions for a
closed subspace $A$ of $C_0(X)$, where $X$ is locally compact Hausdorff
and the scalars are real or complex:

On the other hand, $A$ can be regarded as a subspace of continuous functions
on $A^*$ with the weak* topology, and any such measure $\mu_F$ can be regarded
as a regular Borel measure defined on a closed subset of $A^*$.

The score-one self-answer identifies the canonical evaluation embedding and
the pushforward along the point-evaluation map. The proof uses the closed
dual unit ball. Point evaluations on the subspace have norm at most one,
and equalities of the representing integrals follow from change of variables
under the pushforward.

`C₀(X, 𝕜)` is the space of continuous functions vanishing at infinity with
the supremum norm, and `RCLike` covers the real and complex scalars.
`WeakDual` equips the continuous linear dual with the weak-star topology.
The linear embedding sends $a$ to the function $\ell \mapsto \ell(a)$.
The closed subset is given its subspace topology and its Borel sets. The
measure on $X$ is the finite scalar-valued regular Borel measure that
represents $F$ on $A$, as supplied in the question. Real signed and complex
measures are modeled by scalar-valued vector measures, with finite regular
total variation. The equal-norm condition compares total variation on the
whole space with the supremum over the unit ball of $A$. Integration uses scalar multiplication in the coefficient
field. The pushforward realizes the measure on the closed subset and
represents the same functional there.
-/

namespace OMA.S_mo_311851

open scoped ZeroAtInfty
open MeasureTheory

theorem main :
    ∀ (X 𝕜 : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X] [RCLike 𝕜]
      (A : Submodule 𝕜 C₀(X, 𝕜)), IsClosed (A : Set C₀(X, 𝕜)) →
      ∃ J : A →ₗ[𝕜] C(WeakDual 𝕜 A, 𝕜),
        Function.Injective J ∧ (∀ a ℓ, J a ℓ = ℓ a) ∧
        ∃ S : Set (WeakDual 𝕜 A), IsClosed S ∧
          ∃ δ : C(X, S), (∀ x a, (δ x).val a = (a.val : C₀(X, 𝕜)) x) ∧
          let : MeasurableSpace S := borel S
          ∀ (F : StrongDual 𝕜 A) (μ : VectorMeasure X 𝕜),
            IsFiniteMeasure μ.variation → μ.variation.Regular →
            (μ.variation Set.univ).toReal =
              sSup ((fun a : A => ‖F a‖) '' {a : A | ‖a‖ ≤ 1}) →
            (∀ a : A, F a = μ.integral (fun x => a.val x) (ContinuousLinearMap.mul ℝ 𝕜)) →
            ∃ ν : VectorMeasure S 𝕜, ν.variation.Regular ∧
              (∀ E : Set S, MeasurableSet E → ν E = μ (δ ⁻¹' E)) ∧
              (∀ a : A, F a = ν.integral (fun s => J a s.val) (ContinuousLinearMap.mul ℝ 𝕜)) := by
  sorry

end OMA.S_mo_311851
