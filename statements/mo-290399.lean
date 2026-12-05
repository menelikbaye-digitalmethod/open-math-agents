import Mathlib

/-!
# Dual of representation is irreducible implies the representation is irreducible?

Source: https://mathoverflow.net/questions/290399
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post asks: let `V` be an infinite-dimensional `ℚ_p`-representation of a Lie algebra `𝔤`
over `ℚ_p`. If its dual representation `V'` is irreducible, is `V` always irreducible? After
comments, the post adds that `V` is a locally convex `ℚ_p`-vector space, that `V'` is the strong
dual, and that one may also work with the special case of a normed space. The post does not
define irreducible. It is taken here in the topological sense, the standard meaning for
representations on topological vector spaces: the only closed invariant subspaces are `0` and
the whole space. The asker's own comment under the post reduces the question to a closed proper
subspace `W` of `V`, which is this reading.

`main` states the claim as asked, for every prime `p`, every Lie algebra `𝔤` over `ℚ_[p]` and
every such `V`.

Conventions.
* `V` is a Hausdorff topological `ℚ_[p]`-vector space which is locally convex in the sense of
  non-archimedean functional analysis (`IsLocallyConvex`): its topology is defined by a family of
  seminorms `q i`, each non-archimedean, `q i (x + y) ≤ max (q i x) (q i y)`. A normed space over
  `ℚ_[p]` (with a non-archimedean norm) is the case of a single seminorm. Hausdorff is taken as
  part of the usual meaning of a locally convex space; without it `V'` cannot separate points.
  The assumption matters: without it the answer is no for a trivial reason, because the closure
  of `0` is then a closed invariant subspace on which every continuous linear form vanishes.
  The instances `IsTopologicalAddGroup V` and `ContinuousSMul ℚ_[p] V` follow from
  `WithSeminorms` and only make the topological vector space structure explicit.
* Infinite-dimensional: `V` is not finite-dimensional over `ℚ_[p]`.
* `V` is a `𝔤`-representation in Mathlib's sense (`LieModule ℚ_[p] 𝔤 V`, action `⁅X, v⁆`), and
  each `X` acts by a continuous map `v ↦ ⁅X, v⁆`.
* `V'` is `StrongDual ℚ_[p] V`, the continuous linear forms on `V` with Mathlib's topology of
  uniform convergence on bounded sets (the strong topology). `𝔤` acts on it by the dual action
  `(X • l) v = - l ⁅X, v⁆` (`dualAct`).
* `IsTopIrreducible p act`: every closed `ℚ_[p]`-subspace invariant under all the maps `act X`
  is `0` or the whole space.
-/

namespace OMA.S_mo_290399

universe u v

/-- Locally convex in the non-archimedean sense: the topology is defined by a family of
non-archimedean seminorms. -/
def IsLocallyConvex (p : ℕ) [Fact p.Prime] (V : Type v) [AddCommGroup V] [Module ℚ_[p] V]
    [TopologicalSpace V] : Prop :=
  ∃ (ι : Type v) (q : SeminormFamily ℚ_[p] V ι),
    WithSeminorms q ∧ ∀ i x y, q i (x + y) ≤ max (q i x) (q i y)

/-- Topological irreducibility: the only closed subspaces invariant under every `act X` are
`0` and the whole space. -/
def IsTopIrreducible (p : ℕ) [Fact p.Prime] {𝔤 : Type u} {E : Type v} [AddCommGroup E]
    [Module ℚ_[p] E] [TopologicalSpace E] (act : 𝔤 → E → E) : Prop :=
  ∀ W : Submodule ℚ_[p] E, IsClosed (W : Set E) → (∀ X : 𝔤, ∀ w ∈ W, act X w ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- The dual action of `𝔤` on the strong dual: `(X • l) v = - l ⁅X, v⁆`. -/
noncomputable def dualAct (p : ℕ) [Fact p.Prime] {𝔤 : Type u} [LieRing 𝔤] [LieAlgebra ℚ_[p] 𝔤]
    {V : Type v} [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V]
    [LieRingModule 𝔤 V] [LieModule ℚ_[p] 𝔤 V]
    (hcont : ∀ X : 𝔤, Continuous (fun v : V => ⁅X, v⁆)) (X : 𝔤)
    (l : StrongDual ℚ_[p] V) : StrongDual ℚ_[p] V :=
  -(l.comp
    ({ toFun := fun v => ⁅X, v⁆
       map_add' := lie_add X
       map_smul' := fun t v => lie_smul t X v
       cont := hcont X } : V →L[ℚ_[p]] V))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (𝔤 : Type u) [LieRing 𝔤] [LieAlgebra ℚ_[p] 𝔤]
      (V : Type v) [AddCommGroup V] [Module ℚ_[p] V] [TopologicalSpace V]
      [IsTopologicalAddGroup V] [ContinuousSMul ℚ_[p] V] [T2Space V]
      [LieRingModule 𝔤 V] [LieModule ℚ_[p] 𝔤 V],
      IsLocallyConvex p V → ¬ FiniteDimensional ℚ_[p] V →
      ∀ hcont : ∀ X : 𝔤, Continuous (fun v : V => ⁅X, v⁆),
        IsTopIrreducible p (dualAct p hcont) → IsTopIrreducible p (fun (X : 𝔤) (v : V) => ⁅X, v⁆) := by
  sorry

end OMA.S_mo_290399
