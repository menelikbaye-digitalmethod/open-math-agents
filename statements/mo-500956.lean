import Mathlib

/-!
# Snell's law on refined piecewise-homogeneous media and the ray equation

Source: https://mathoverflow.net/questions/500956
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

In a medium with smooth refractive index `n`, light rays parametrized by arc length satisfy the ray
equation `d/ds (n(x) dx/ds) = ∇n(x)`. In a piecewise-homogeneous medium, rays are straight inside
each homogeneous cell and obey Snell's law `n₁ sin θ₁ = n₂ sin θ₂` where they cross an interface.
The source approximates a smooth bounded index `n` on space by step functions `nʰ`, constant on
the cells of finer and finer partitions (for example triangulations, with `nʰ → n` in `L^∞` along
a sequence of refinements), and asks whether the ray equation for `n` can be derived from Snell's
law for `nʰ` as `h → 0`, at least locally and away from caustics, without Fermat's principle.

`main` states that it can, in this form: whenever Snell rays of the step media converge uniformly
to a regular curve, that curve solves the ray equation of `n` at every interior time.

What `main` states.
* The index `n : ℝ³ → ℝ` is `C^∞`, positive and bounded.
* For each `k : ℕ`, `N k` is a step function on a partition `cells k` of space (`IsStepMedium`):
  pairwise disjoint cells covering space, only finitely many of them near each point, each with
  nonempty interior, with closure a convex polyhedron (an intersection of finitely many closed
  half-spaces) whose interior the cell contains, so that a cell differs from its polyhedron only on
  the polyhedron's boundary faces (its boundary is piecewise flat), of diameter at most `h k`, and
  with `N k` constant on it. Every `N k` is positive, like a refractive index. Each partition
  refines the previous one, `h k → 0`, and `N k → n` uniformly on space. This is the source's
  `L^∞` convergence in pointwise form: each cell lies in the closure of its interior and `n` is
  continuous, so the supremum and the essential supremum of `|N k − n|` coincide here.
* `γ k` is a light ray of `N k` on the time interval `[0, L]` (`IsSnellRay`): parametrized by arc
  length, straight where `N k` is locally constant, and with finitely many crossing times. At a
  crossing the interface is locally a plane with unit normal `ν`, the index is `n₁` before it and
  `n₂` after it, and the arriving and leaving unit directions `t₁`, `t₂` obey the vector form of
  Snell's law: `n₂ t₂ − n₁ t₁` is a multiple of `ν`, and both cross the plane along `ν`.
* Away from caustics (`IsCausticFree`): `Γ` is the central ray `u = 0` of a `C¹` two-parameter
  family of curves `X s u` (`u` near `0` in `ℝ²`), each of them a uniform limit on `[0, L]` of
  Snell rays of the same media `N k` with the same `δ`, and the derivative of `(s, u) ↦ X s u` is
  invertible at every point `(s, 0)` with `0 < s < L`. So the neighbouring limit rays fill a
  neighbourhood of `Γ` without focusing: no point of `Γ` lies on a caustic of the family.
* Two further hypotheses only narrow the rays and limits that `main` is about.
* Uniform non-grazing crossings: the cosine of the angle between the ray and the interface normal
  is at least a fixed `δ > 0`, before and after every crossing, uniformly in `k`, so no ray comes
  close to total internal reflection or to running along an interface it crosses.
* Level-set transversality of a regular limit: `Γ` is `C²` on `(0, L)` with unit speed (so, as in
  the source, it is parametrized by arc length), and it crosses the level surfaces of `n`
  transversally, `⟪∇n(Γ s), Γ′(s)⟫ ≠ 0`; this excludes turning points, where a ray touches a level
  surface of `n`.
* Conclusion: if `γ k → Γ` uniformly on `[0, L]`, then `Γ` satisfies the source's equation (1),
  `d/ds (n(Γ(s)) Γ′(s)) = ∇n(Γ(s))`, at every `s ∈ (0, L)`. Every `L > 0` is allowed, so the claim
  covers short pieces of rays, as in the source's at least locally.

What `main` does not state: curved interfaces, non-convex cells, rays through edges or corners of
cells, and rays that are reflected at an interface (only refracted crossings occur in
`IsSnellRay`). The source's suggestion to take mean values over the cells is not imposed on `N k`.

Conventions. `ℝ³ = EuclideanSpace ℝ (Fin 3)`, `gradient n` is the Euclidean gradient of `n`, and
`C^∞` is `ContDiff ℝ ∞`. The indices `n₁`, `n₂` at a crossing are the values of `N k` on the two
open half-balls around the crossing point.
-/

namespace OMA.S_mo_500956

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `N` is a step function on a partition `cells` of space into polyhedral cells of diameter at
most `h`: the cells are pairwise disjoint and cover space, each point has a neighbourhood meeting
only finitely many of them, and each cell has nonempty interior, any two of its points at distance
at most `h`, closure equal to an intersection of finitely many closed half-spaces, the interior of
that closure contained in the cell, and a constant value of `N`. -/
def IsStepMedium (cells : Set (Set E3)) (N : E3 → ℝ) (h : ℝ) : Prop :=
  cells.PairwiseDisjoint id ∧ ⋃₀ cells = univ ∧
    (∀ x : E3, ∃ r > 0, {C ∈ cells | (C ∩ ball x r).Nonempty}.Finite) ∧
    ∀ C ∈ cells, (interior C).Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ h) ∧
      (∃ (m : ℕ) (a : Fin m → E3) (b : Fin m → ℝ), closure C = {x | ∀ j, ⟪a j, x⟫ ≤ b j}) ∧
      interior (closure C) ⊆ C ∧ ∃ c : ℝ, ∀ x ∈ C, N x = c

/-- `γ` is a light ray of the step index `N` on the time interval `[0, L]`, parametrized by arc
length and refracted by Snell's law, meeting every interface at an angle whose cosine is at least
`δ`. It is continuous on `[0, L]` and has a finite set `S ⊆ (0, L)` of crossing times. Near every
other time `s ∈ (0, L)` it runs at unit speed along a straight line, and `N` is constant near
`γ s`. Near a crossing time `s`, the index is `n₁` on one side and `n₂` on the other side of the
plane through `γ s` with unit normal `ν`; `γ` arrives along the unit vector `t₁` and leaves along
the unit vector `t₂`, both with cosine at least `δ` against `ν`; and `n₂ t₂ − n₁ t₁` is a multiple
of `ν` (the vector form of Snell's law). -/
def IsSnellRay (N : E3 → ℝ) (L δ : ℝ) (γ : ℝ → E3) : Prop :=
  ContinuousOn γ (Icc 0 L) ∧
    ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Ioo 0 L ∧
      (∀ s ∈ Ioo 0 L, s ∉ S → ∃ t : E3, ‖t‖ = 1 ∧ ∃ r > 0,
          (∀ σ ∈ Ioo (s - r) (s + r), γ σ = γ s + (σ - s) • t) ∧
          ∀ x ∈ ball (γ s) r, N x = N (γ s)) ∧
      ∀ s ∈ S, ∃ (t₁ t₂ ν : E3) (n₁ n₂ r : ℝ), ‖t₁‖ = 1 ∧ ‖t₂‖ = 1 ∧ ‖ν‖ = 1 ∧ 0 < r ∧
          (∀ σ ∈ Ioc (s - r) s, γ σ = γ s + (σ - s) • t₁) ∧
          (∀ σ ∈ Ico s (s + r), γ σ = γ s + (σ - s) • t₂) ∧
          (∀ x ∈ ball (γ s) r, ⟪x - γ s, ν⟫ < 0 → N x = n₁) ∧
          (∀ x ∈ ball (γ s) r, 0 < ⟪x - γ s, ν⟫ → N x = n₂) ∧
          δ ≤ ⟪t₁, ν⟫ ∧ δ ≤ ⟪t₂, ν⟫ ∧ ∃ μ : ℝ, n₂ • t₂ - n₁ • t₁ = μ • ν

/-- `Γ` lies away from caustics of the limit rays of the media `N`: it is the central ray `u = 0`
of a `C¹` two-parameter family `X s u` (`u` in a ball around `0` in `ℝ²`) whose members are
uniform limits on `[0, L]` of Snell rays of `N k` (crossing cosines at least `δ`), and the
derivative of `(s, u) ↦ X s u` at `(s, 0)` is invertible for every `s ∈ (0, L)`, so neighbouring
rays do not focus along `Γ`. -/
def IsCausticFree (N : ℕ → E3 → ℝ) (L δ : ℝ) (Γ : ℝ → E3) : Prop :=
  ∃ (ρ : ℝ) (X : ℝ → (Fin 2 → ℝ) → E3), 0 < ρ ∧ (∀ s ∈ Icc 0 L, X s 0 = Γ s) ∧
    ContDiffOn ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) => X p.1 p.2) (Ioo 0 L ×ˢ ball (0 : Fin 2 → ℝ) ρ) ∧
    (∀ s ∈ Ioo 0 L, ∃ T : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] E3,
      HasFDerivAt (fun p : ℝ × (Fin 2 → ℝ) => X p.1 p.2) (T : ℝ × (Fin 2 → ℝ) →L[ℝ] E3) (s, 0)) ∧
    ∀ u ∈ ball (0 : Fin 2 → ℝ) ρ, ∃ γ : ℕ → ℝ → E3,
      (∀ k, IsSnellRay (N k) L δ (γ k)) ∧ TendstoUniformlyOn γ (fun s => X s u) atTop (Icc 0 L)

/-- Snell's law yields the ray equation in the limit: uniform limits of Snell rays of refined
positive step approximations of a smooth positive bounded index, away from caustics, with crossing
angles uniformly away from grazing, that are `C²` unit-speed curves crossing the level surfaces of
the index transversally, satisfy the ray equation `d/ds (n(Γ) Γ′) = ∇n(Γ)` of the smooth index at
every interior time. -/
theorem main :
    ∀ (n : E3 → ℝ), ContDiff ℝ ∞ n → (∀ x, 0 < n x) → (∃ C, ∀ x, n x ≤ C) →
    ∀ (cells : ℕ → Set (Set E3)) (N : ℕ → E3 → ℝ) (h : ℕ → ℝ),
      (∀ k, IsStepMedium (cells k) (N k) (h k)) → (∀ k x, 0 < N k x) →
      (∀ k, ∀ C ∈ cells (k + 1), ∃ D ∈ cells k, C ⊆ D) →
      Tendsto h atTop (𝓝 0) → TendstoUniformly N n atTop →
    ∀ (L δ : ℝ) (γ : ℕ → ℝ → E3) (Γ : ℝ → E3), 0 < L → 0 < δ →
      (∀ k, IsSnellRay (N k) L δ (γ k)) → TendstoUniformlyOn γ Γ atTop (Icc 0 L) →
      IsCausticFree N L δ Γ →
      ContDiffOn ℝ 2 Γ (Ioo 0 L) → (∀ s ∈ Ioo 0 L, ‖deriv Γ s‖ = 1) →
      (∀ s ∈ Ioo 0 L, ⟪gradient n (Γ s), deriv Γ s⟫ ≠ 0) →
      ∀ s ∈ Ioo 0 L, HasDerivAt (fun σ => n (Γ σ) • deriv Γ σ) (gradient n (Γ s)) s := by
  sorry

end OMA.S_mo_500956
