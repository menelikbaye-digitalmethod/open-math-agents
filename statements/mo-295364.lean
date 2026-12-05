import Mathlib

/-!
# Submanifolds of nilmanifolds coming from Lie subgroups

Source: https://mathoverflow.net/questions/295364 (Ugo Iaba, 16 March 2018)
Credit: @sobrien032

Question (MathOverflow 295364, Ugo Iaba, 16 March 2018):
"Let $G$ be a connected simply connected nilpotent real Lie group and $\Gamma$ a lattice in $G$,
such that $M=\Gamma \backslash G$ is a compact nilmanifold. Let $p:G \to M$ be the projection.
If $S$ is a Lie subgroup of $G$ (coming from a Lie subalgebra of $Lie(G)$), is $p(S) \subset M$
a (embedded, immersed) submanifold?"

`main` states the affirmative answer for immersed submanifolds.

Definitions and conventions:
* A real Lie group `G` is modeled on a finite-dimensional real normed space `E` via the
  boundaryless model with corners `𝓘(ℝ, E)`, with `T2Space G`, `SecondCountableTopology G`,
  `ChartedSpace E G`, and `LieGroup 𝓘(ℝ, E) ∞ G` (smoothness `∞`, i.e., `C^∞`). Connectedness,
  simple connectedness, and nilpotency are Mathlib's `ConnectedSpace G`, `SimplyConnectedSpace G`,
  and `Group.IsNilpotent G`.
* A lattice `Γ` in a connected simply connected nilpotent Lie group `G` is a discrete subgroup
  with compact left-action quotient `M = Γ \ G` (by Malcev's theorem, lattices in nilpotent Lie
  groups are precisely the discrete cocompact subgroups). We formalize this as `Γ : Subgroup G`
  with `DiscreteTopology Γ` and `CompactSpace (MulAction.orbitRel.Quotient Γ G)`, where
  `MulAction.orbitRel.Quotient Γ G` is the space of orbits `Γ g` of the left-multiplication action
  of `Γ` on `G`, and `p = Quotient.mk (MulAction.orbitRel Γ G) : G → Γ \ G` is the projection.
* `quotientChartedSpace` equips `Γ \ G` with Mathlib's canonical `ChartedSpace E` structure
  (`MulAction.instChartedSpaceQuotient`) induced by the free properly discontinuous left action
  of `Γ` on `G`.
* A Lie subgroup `S` of `G` coming from a Lie subalgebra of `Lie(G)` is formalized, via the
  standard Lie subgroup-Lie subalgebra correspondence, as the image `Set.range ι` of an injective
  `C^∞` immersion group homomorphism `ι : H →* G` from a connected finite-dimensional Hausdorff
  second-countable real Lie group `H`.
* Reading of "(embedded, immersed) submanifold": the question adds "My only intuition comes from
  the abelian case, where I think the answer is yes. But this is very particular since in this
  case the nilmanifold itself is also a Lie group and everything works easier." Even in the
  abelian case `G = ℝ²`, `Γ = ℤ²`, `M = ℝ² / ℤ²`, the projection of a 1-dimensional Lie subgroup
  of irrational slope is dense and not an embedded submanifold, only an immersed submanifold (a
  Lie subgroup of the torus). Moreover, every embedded submanifold is immersed, so "embedded or
  immersed" reduces to immersed, which also matches YCor's comment on the question ("Yes. The
  left cosets gS of S form a foliation..."). Accordingly, `IsImmersedSubmanifold` formalizes
  immersed submanifolds as images of injective `C^∞` immersions from finite-dimensional Hausdorff
  second-countable smooth manifolds.
* Types are placed in `Type` (`Type 0`), which involves no loss of generality for finite-dimensional
  second-countable real manifolds. The author's informal remarks about intuition in the abelian
  case are not part of the formal claim.
-/

namespace OMA.S_mo_295364

open scoped Manifold ContDiff

/-- The canonical charted space structure on the left quotient `Γ \ G` of a finite-dimensional
real Lie group `G` by a discrete subgroup `Γ`, induced by the quotient covering map
`G → Γ \ G` via `MulAction.instChartedSpaceQuotient`. -/
noncomputable abbrev quotientChartedSpace
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    ChartedSpace E (MulAction.orbitRel.Quotient Γ G) :=
  haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  haveI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  haveI : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
  haveI : ProperlyDiscontinuousSMul Γ G :=
    properlyDiscontinuousSMul_iff_properSMul.mpr inferInstance
  MulAction.instChartedSpaceQuotient

/-- A subset `s` of a charted manifold `M` (modeled on `E`) is an immersed submanifold if there
exists a finite-dimensional Hausdorff second-countable smooth (`C^∞`) manifold `N` (modeled on
some finite-dimensional real normed space `F'`) and an injective `C^∞` immersion `f : N → M`
whose range is `s`. -/
def IsImmersedSubmanifold
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] (c : ChartedSpace E M) (s : Set M) : Prop :=
  letI := c
  ∃ (F' : Type) (_ : NormedAddCommGroup F') (_ : NormedSpace ℝ F')
    (_ : FiniteDimensional ℝ F')
    (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
    (_ : ChartedSpace F' N) (_ : IsManifold 𝓘(ℝ, F') ∞ N)
    (f : N → M),
    Function.Injective f ∧ Manifold.IsImmersion 𝓘(ℝ, F') 𝓘(ℝ, E) ∞ f ∧ Set.range f = s

/-- For a connected simply connected nilpotent real Lie group `G`, a lattice `Γ` with compact
nilmanifold quotient `M = Γ \ G`, and a connected Lie subgroup `S = ι(H)` of `G`, the projection
`p(S) ⊆ M` is an immersed submanifold of `M`. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
      [ConnectedSpace G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
      (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (MulAction.orbitRel.Quotient Γ G)]
      (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (H : Type) [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
      [ConnectedSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H]
      (ι : H →* G),
      Function.Injective ι →
      Manifold.IsImmersion 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι →
      IsImmersedSubmanifold (quotientChartedSpace (E := E) Γ)
        (Quotient.mk (MulAction.orbitRel Γ G) '' Set.range ι) := by
  sorry

end OMA.S_mo_295364
