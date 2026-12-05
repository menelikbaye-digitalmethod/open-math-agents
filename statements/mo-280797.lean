import Mathlib

/-!
# Convergence of semiconcave functions on Alexandrov spaces

Source: https://mathoverflow.net/questions/280797
(terminology: A. Petrunin, https://arxiv.org/pdf/1304.0292.pdf, Def. 1.1.1 and 1.1.2)

Claim (question by asv, answered "yes" by Anton Petrunin): let `n`-dimensional Alexandrov
spaces `X_i` of curvature at least `-1` converge in the Gromov-Hausdorff sense to an
Alexandrov space `X`, and let 1-Lipschitz `λ`-concave functions `f_i : X_i → ℝ` converge to
`f : X → ℝ`. Then `f` is `λ`-concave, including when `X` has non-empty boundary.

Encoding:
* Gromov-Hausdorff convergence is pointed, so non-compact spaces are allowed.
* Dimension is Hausdorff dimension. The limit may have smaller dimension than `n`.
* `λ`-concavity: if the boundary is empty, `f ∘ γ (t) - λ t² / 2` is concave along every
  unit-speed geodesic `γ`. Otherwise the same is required of `f ∘ proj` on the doubling.
* The boundary is defined by induction on dimension through spaces of directions.
  In dimension 1, a point is a boundary point if it has at most one direction.
  In dimension at least 2, it is one if its space of directions has non-empty boundary.
* Spaces of directions and doublings are represented by pseudo-distance functions
  (points at distance zero are not identified).

-- Credit: @max-otc
-/

namespace OMA.S_mo_280797

open Filter Topology

universe u

section Directions

variable {α : Type u} (d : α → α → ℝ)

/-- `γ` is a unit-speed geodesic (shortest path) on `[0, L]` for the distance `d`. -/
def IsGeod (L : ℝ) (γ : ℝ → α) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L, d (γ s) (γ t) = |s - t|

/-- Nontrivial geodesics starting at `x`, stored as (length, path). -/
def GeodFrom (x : α) : Type u :=
  {g : ℝ × (ℝ → α) // 0 < g.1 ∧ IsGeod d g.1 g.2 ∧ g.2 0 = x}

/-- The angle between two geodesics starting at `x`. -/
noncomputable def angle (x : α) (g h : GeodFrom d x) : ℝ :=
  limsup (fun t : ℝ => Real.arccos (1 - d (g.1.2 t) (h.1.2 t) ^ 2 / (2 * t ^ 2)))
    (𝓝[>] (0 : ℝ))

/-- The space of directions at `x`: angle-Cauchy sequences of geodesics (the completion). -/
def Directions (x : α) : Type u :=
  {s : ℕ → GeodFrom d x //
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, angle d x (s j) (s k) < ε}

/-- The angular pseudo-distance on the space of directions. -/
noncomputable def dirDist (x : α) (a b : Directions d x) : ℝ :=
  limsup (fun k : ℕ => angle d x (a.1 k) (b.1 k)) atTop

end Directions

/-- `IsBoundaryPoint n α d x`: `x` is a boundary point of the `n`-dimensional space `(α, d)`. -/
def IsBoundaryPoint : ℕ → (α : Type u) → (α → α → ℝ) → α → Prop
  | 0, _, _, _ => False
  | 1, _, d, x => ∀ a b : Directions d x, dirDist d x a b = 0
  | n + 2, _, d, x =>
      ∃ ξ : Directions d x, IsBoundaryPoint (n + 1) (Directions d x) (dirDist d x) ξ

/-- The distance on the doubling of `X` along the set `B`. -/
noncomputable def doubleDist {X : Type u} [MetricSpace X] (B : Set X)
    (a b : X × Bool) : ℝ :=
  if a.2 = b.2 then dist a.1 b.1
  else sInf ((fun z => dist a.1 z + dist z b.1) '' B)

/-- `f ∘ γ (t) - lam * t² / 2` is concave along every geodesic `γ` of `(α, d)`. -/
def ConcaveAlongGeodesics {α : Type u} (d : α → α → ℝ) (lam : ℝ) (f : α → ℝ) : Prop :=
  ∀ (L : ℝ) (γ : ℝ → α), IsGeod d L γ →
    ConcaveOn ℝ (Set.Icc (0 : ℝ) L) (fun t => f (γ t) - lam * t ^ 2 / 2)

/-- Petrunin's `lam`-concavity on an `n`-dimensional Alexandrov space,
using the doubling when the boundary is non-empty. -/
def IsLambdaConcave (n : ℕ) {X : Type u} [MetricSpace X] (lam : ℝ) (f : X → ℝ) : Prop :=
  let B : Set X := {x | IsBoundaryPoint n X dist x}
  (B = ∅ → ConcaveAlongGeodesics (dist : X → X → ℝ) lam f) ∧
  (B.Nonempty → ConcaveAlongGeodesics (doubleDist B) lam (fun a => f a.1))

/-- An `n`-dimensional Alexandrov space of curvature at least `-1`: a proper geodesic
space of Hausdorff dimension `n` satisfying triangle comparison with the hyperbolic plane
(written using Stewart's formula). -/
def IsAlexandrov (n : ℕ) (X : Type u) [MetricSpace X] : Prop :=
  ProperSpace X ∧
  dimH (Set.univ : Set X) = (n : ENNReal) ∧
  (∀ x y : X, ∃ γ : ℝ → X, IsGeod dist (dist x y) γ ∧ γ 0 = x ∧ γ (dist x y) = y) ∧
  (∀ (p : X) (L : ℝ) (γ : ℝ → X), 0 ≤ L → IsGeod dist L γ →
    ∀ t ∈ Set.Icc (0 : ℝ) L,
      Real.cosh (dist p (γ 0)) * Real.sinh (L - t) +
          Real.cosh (dist p (γ L)) * Real.sinh t ≤
        Real.cosh (dist p (γ t)) * Real.sinh L)

/-- Pointed Gromov-Hausdorff convergence `(Y i, q i) → (X, p)`,
realised by the approximation maps `h i`. -/
def PointedGHApprox {Y : ℕ → Type u} [∀ i, MetricSpace (Y i)] {X : Type u} [MetricSpace X]
    (q : ∀ i, Y i) (p : X) (h : ∀ i, Y i → X) : Prop :=
  Tendsto (fun i => h i (q i)) atTop (𝓝 p) ∧
  ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
    (∀ a b : Y i, dist a (q i) ≤ R → dist b (q i) ≤ R →
      |dist (h i a) (h i b) - dist a b| < ε) ∧
    (∀ x : X, dist x p ≤ R → ∃ a : Y i, dist a (q i) ≤ R + ε ∧ dist (h i a) x < ε)

theorem main :
    ∀ (n m : ℕ) (lam : ℝ)
      (Y : ℕ → Type u) [∀ i, MetricSpace (Y i)] (X : Type u) [MetricSpace X]
      (q : ∀ i, Y i) (p : X) (h : ∀ i, Y i → X)
      (fi : ∀ i, Y i → ℝ) (f : X → ℝ),
      (∀ i, IsAlexandrov n (Y i)) →
      IsAlexandrov m X →
      PointedGHApprox q p h →
      (∀ i, LipschitzWith 1 (fi i)) →
      (∀ i, IsLambdaConcave n lam (fi i)) →
      (∀ (a : ∀ i, Y i) (x : X),
        (∃ R : ℝ, ∀ i, dist (a i) (q i) ≤ R) →
        Tendsto (fun i => h i (a i)) atTop (𝓝 x) →
        Tendsto (fun i => fi i (a i)) atTop (𝓝 (f x))) →
      IsLambdaConcave m lam f := by
  sorry

end OMA.S_mo_280797
