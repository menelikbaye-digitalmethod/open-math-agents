import Mathlib

/-!
# Central character and K-type

Source: https://mathoverflow.net/questions/487638 (Nandor, 2025-02-11; CC BY-SA).
Credit: @Toolbloxindex

Let two irreducible unitary representations of a connected semisimple Lie group with finite
center have the same central character and the same multiplicities for all irreducible
representations of a maximal compact subgroup. The catalogue asks the following question.
Does it follow that $\eta\cong\pi$?

Conventions: The Lie group is a Hausdorff, second-countable smooth manifold without boundary,
modelled on a complete finite-dimensional real normed vector space. Semisimplicity is expressed
by the vanishing radical of Mathlib's real group Lie algebra. The infinitesimal character uses
the center of Mathlib's universal enveloping algebra of the complexified Lie algebra. The
action is on smooth vectors and is specified on real Lie algebra generators by the differential
at the identity of the orbit map. Unitary dual elements are represented by strongly continuous
actions on nonzero complex Hilbert spaces with no proper nonzero closed invariant subspace.
The subgroup K has the subspace topology and is maximal by inclusion among compact subgroups
of G, as clarified in the source comment. Its irreducible K-types are represented on
finite-dimensional complex Hilbert spaces, using unitary representatives. Multiplicities are
Mathlib's complex module ranks of intertwining spaces for the restriction to K. Linear maps
from a finite-dimensional K-type are continuous. The conclusion uses unitary intertwining
equivalence.

Not stated here: The introductory assertion that every irreducible unitary representation has
a central character. The hypotheses use central characters through their scalar action on
smooth vectors.
-/

namespace OMA.S_mo_487638

open scoped Manifold ContDiff TensorProduct

universe e u v w

/-- Smooth real Lie groups have the differentiability required by Mathlib's Lie bracket. -/
local instance lieGroupMinSmoothness {E : Type e} {G : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (minSmoothness_of_isRCLikeNormedField.trans_le
    (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)))

/-- Strong continuity and irreducibility of a unitary action on a nonzero Hilbert space. -/
def IsIrreducibleUnitary {G : Type u} [Group G] [TopologicalSpace G] {H : Type v}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (ρ : G →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  (∀ x : H, Continuous (fun g : G => ρ g x)) ∧
    ∀ W : Submodule ℂ H, (IsClosed (W : Set H) →
      ((∀ (g : G) (x : H), (x ∈ W → ρ g x ∈ W)) → (W = ⊥ ∨ W = ⊤)))

/-- The algebraic representation obtained by forgetting the isometry of each operator. -/
def linearAction {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) : Representation ℂ G H where
  toFun g := (ρ g).toLinearEquiv.toLinearMap
  map_one' := congrArg (fun e : H ≃ₗᵢ[ℂ] H => e.toLinearEquiv.toLinearMap) ρ.map_one
  map_mul' g h :=
    congrArg (fun e : H ≃ₗᵢ[ℂ] H => e.toLinearEquiv.toLinearMap) (ρ.map_mul g h)

/-- A subgroup that is compact and maximal among compact subgroups. -/
def IsMaximalCompact {G : Type u} [Group G] [TopologicalSpace G] (K : Subgroup G) : Prop :=
  IsCompact (K : Set G) ∧
    ∀ J : Subgroup G, (K ≤ J → (IsCompact (J : Set G) → J = K))

/-- The complex dimension of the space of K-intertwiners into the restricted representation. -/
noncomputable def multiplicity {G : Type u} [Group G] {T : Type w} {H : Type v}
    [NormedAddCommGroup T] [NormedSpace ℂ T] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : Subgroup G) (τ : K →* (T ≃ₗᵢ[ℂ] T))
    (π : G →* (H ≃ₗᵢ[ℂ] H)) : Cardinal.{max v w} :=
  Module.rank ℂ ((linearAction τ).IntertwiningMap (linearAction (π.comp K.subtype)))

section CentralCharacter

variable (E : Type e) (G : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- The universal enveloping algebra of the complexification of the real Lie algebra of G. -/
abbrev Envelope := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)

/-- A central character acts by scalars in the differentiated representation on smooth vectors. -/
def HasCentralCharacter {H : Type v} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (π : G →* (H ≃ₗᵢ[ℂ] H))
    (χ : Subalgebra.center ℂ (Envelope E G) →ₐ[ℂ] ℂ) : Prop :=
  letI : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
  ∃ (S : Submodule ℂ H) (A : Envelope E G →ₐ[ℂ] Module.End ℂ S),
    (∀ x : H, (x ∈ S ↔ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, H) ∞ (fun g : G => π g x))) ∧
    (∀ (X : GroupLieAlgebra 𝓘(ℝ, E) G) (x : S),
      (A (UniversalEnvelopingAlgebra.ι ℂ (TensorProduct.tmul ℝ (1 : ℂ) X)) x : H) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) (fun g : G => π g (x : H)) (1 : G) X) ∧
    (∀ (D : Subalgebra.center ℂ (Envelope E G)) (x : S),
      A (D : Envelope E G) x = χ D • x)

end CentralCharacter

theorem main :
    ∀ (E : Type e) (G : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G]
      [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G] [SecondCountableTopology G] [ConnectedSpace G],
      (LieAlgebra.radical ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) = ⊥ →
      (Finite (Subgroup.center G) →
      ∀ (Hπ Hη : Type v)
        [NormedAddCommGroup Hπ] [InnerProductSpace ℂ Hπ] [CompleteSpace Hπ] [Nontrivial Hπ]
        [NormedAddCommGroup Hη] [InnerProductSpace ℂ Hη] [CompleteSpace Hη] [Nontrivial Hη]
        (π : G →* (Hπ ≃ₗᵢ[ℂ] Hπ)) (η : G →* (Hη ≃ₗᵢ[ℂ] Hη)),
        (IsIrreducibleUnitary π →
        (IsIrreducibleUnitary η →
        ∀ K : Subgroup G,
        (IsMaximalCompact K →
        ((∃ (χπ χη : Subalgebra.center ℂ (Envelope E G) →ₐ[ℂ] ℂ),
            HasCentralCharacter E G π χπ ∧ HasCentralCharacter E G η χη ∧ χη = χπ) →
        ((∀ (T : Type w) [NormedAddCommGroup T] [InnerProductSpace ℂ T] [Nontrivial T]
            [FiniteDimensional ℂ T] (τ : K →* (T ≃ₗᵢ[ℂ] T)),
            (IsIrreducibleUnitary τ → multiplicity K τ π = multiplicity K τ η)) →
        ∃ U : Hη ≃ₗᵢ[ℂ] Hπ, ∀ (g : G) (x : Hη),
          U (η g x) = π g (U x)))))))) := by
  sorry

end OMA.S_mo_487638
