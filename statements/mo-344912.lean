import Mathlib

/-!
# Factoring a topological universal cover

Source: https://mathoverflow.net/questions/344912 (Jackson Morrow, 30 October 2019)
Credit: @sobrien032

Question. With these above conditions, can one deduce that $Y$ is a topological group?

`main` states the affirmative answer for every factorization in the question.

Conventions:
* `X` is a compact, connected, locally path-connected topological group. Semilocal simple
  connectivity means that each point has an open neighborhood whose based inclusion into `X`
  induces the trivial map on fundamental groups. The fundamental group of `X` is based at the
  identity, and its isomorphism to the additive integers is written using `Multiplicative ℤ`.
* `u : E → X` is a topological universal cover, expressed by `IsCoveringMap u` and
  `SimplyConnectedSpace E`. The topological group structure on `E` is part of the hypotheses.
  The maps in the factorization are maps of spaces. Surjectivity of `u` follows from the two
  surjections in the factorization.
* `Y` is locally path-connected. The map `f : E → Y` is a surjective local homeomorphism.
  As clarified by the asker, `a : C(Y, X)` is a continuous map. It is surjective and each
  singleton preimage is connected for the subspace topology. The maps satisfy `u = a ∘ f`.
* Mathlib's `IsTopologicalGroup` requires continuous multiplication and inversion and allows
  non-Hausdorff spaces. The conclusion asserts a group structure on `Y` and continuity for its
  given topology.
* The closing thanks carry no mathematical conditions. All mathematical hypotheses are included.
-/

namespace OMA.S_mo_344912

open Set Function Topology

/-- Every point has an open neighborhood whose inclusion kills all based loop classes. -/
def SemilocallySimplyConnected (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ (U : Set X) (hx : x ∈ U), IsOpen U ∧
    ∀ g : FundamentalGroup U ⟨x, hx⟩,
      FundamentalGroup.map ((ContinuousMap.id X).restrict (s := U)) ⟨x, hx⟩ g = 1

/-- The intermediate space admits a topological group structure in its given topology. 

The group structure is required to make `a` a homomorphism (coordinator 17:39): the question asks
whether `Y` is a topological group compatibly with the factorization, not merely whether some
group topology exists on `Y`. -/
theorem main : ∀ (X : Type*) (E : Type*) (Y : Type*)
    [TopologicalSpace X] [Group X] [IsTopologicalGroup X] [CompactSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X],
    SemilocallySimplyConnected X →
    Nonempty (FundamentalGroup X (1 : X) ≃* Multiplicative ℤ) →
    ∀ [TopologicalSpace E] [Group E] [IsTopologicalGroup E] [SimplyConnectedSpace E]
      [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
      (u : E → X) (f : E → Y) (a : C(Y, X)),
      IsCoveringMap u → IsLocalHomeomorph f → Surjective f → Surjective a →
      u = a ∘ f → (∀ x : X, IsConnected (a ⁻¹' {x})) →
      ∃ g : Group Y, @IsTopologicalGroup Y _ g ∧
        ∀ y z : Y, a (@HMul.hMul Y Y Y (@instHMul Y g.toMul) y z) = a y * a z := by
  sorry

end OMA.S_mo_344912
