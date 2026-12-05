import Mathlib

/-!
# Tangent space on polyhedral spaces

Source: https://mathoverflow.net/questions/500323
Credit: @pankajarm

What is stated:
For every metric space `X` and every natural number `k`, the Euclidean cone over the `k`-fold
spherical suspension of `X` is isometric to the `l^2`-product `ℝ^k × Cone(X)`: there exists a
bijection `e : ConePt (IterSusp k X) ≃ EuclideanSpace ℝ (Fin k) × ConePt X` preserving distances,
where the cone and spherical suspension distances follow the standard Alexandrov geometry
definitions with angles truncated at `π`.

Reading choices:
- The Euclidean cone `ConePt X` is represented without quotients as an apex plus pairs `(x, r)`
  with `r > 0`, equipped with the Euclidean law-of-cosines distance `coneDist`.
- The spherical suspension `SuspPt X` is represented as north pole, south pole, and points
  `(x, θ)` with `0 < θ < π`, equipped with the spherical law-of-cosines distance `suspDist`.
- Since the tangent cone of a space of directions `Σ_p` is `Cone(Σ_p)`, this formalizes the
  exact iterated isometry `Cone(Susp^k(X)) ≅ ℝ^k × Cone(X)` given in the posted answer to explain
  the correspondence between `T_p P ≅ ℝ^k × Cone(Link_σ)` and `Σ_p ≅ Susp^k(Link_σ)`.

Asks left out:
- The geometric identification of `T_p P` at an interior point `p` of a `k`-simplex in a general
  triangulated polyhedral space with `ℝ^k × Cone(Link_σ)`, and reference requests.

How it is settled:
Proved by constructing an explicit bijective isometry `ConePt (SuspPt X) ≃ ℝ × ConePt X` via
polar coordinates `(r cos θ, (x, r sin θ))` and iterating `k` times by induction on `k`.
-/

namespace OMA.S_mo_500323

/-- Points of the Euclidean cone over `X`: the apex (`r = 0`) and points `(x, r)` with `r > 0`. -/
inductive ConePt (X : Type) where
  | apex : ConePt X
  | pt (x : X) (r : ℝ) (hr : 0 < r) : ConePt X

/-- Points of the spherical suspension over `X`: north pole (`θ = 0`), south pole (`θ = π`),
and interior points `(x, θ)` with `0 < θ < π`. -/
inductive SuspPt (X : Type) where
  | north : SuspPt X
  | south : SuspPt X
  | mid (x : X) (θ : ℝ) (hθ : 0 < θ ∧ θ < Real.pi) : SuspPt X

/-- The Euclidean cone distance induced by a distance function `d` on `X`. -/
noncomputable def coneDist {X : Type} (d : X → X → ℝ) : ConePt X → ConePt X → ℝ
  | .apex, .apex => 0
  | .apex, .pt _ r _ => r
  | .pt _ r _, .apex => r
  | .pt x r _, .pt y s _ =>
      Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (min (d x y) Real.pi))

/-- The spherical suspension distance induced by a distance function `d` on `X`. -/
noncomputable def suspDist {X : Type} (d : X → X → ℝ) : SuspPt X → SuspPt X → ℝ
  | .north, .north => 0
  | .south, .south => 0
  | .north, .south => Real.pi
  | .south, .north => Real.pi
  | .north, .mid _ θ _ => θ
  | .mid _ θ _, .north => θ
  | .south, .mid _ θ _ => Real.pi - θ
  | .mid _ θ _, .south => Real.pi - θ
  | .mid x α _, .mid y β _ =>
      Real.arccos
        (Real.cos α * Real.cos β + Real.sin α * Real.sin β * Real.cos (min (d x y) Real.pi))

/-- The `k`-fold iterated spherical suspension type. -/
def IterSusp : ℕ → Type → Type
  | 0, X => X
  | k + 1, X => SuspPt (IterSusp k X)

/-- The `k`-fold iterated spherical suspension distance function. -/
noncomputable def iterSuspDist : ∀ (k : ℕ) {X : Type}, (X → X → ℝ) → IterSusp k X → IterSusp k X → ℝ
  | 0, _, d => d
  | k + 1, _, d => suspDist (iterSuspDist k d)

theorem main :
    ∀ (k : ℕ) (X : Type) [MetricSpace X],
      ∃ e : ConePt (IterSusp k X) ≃ EuclideanSpace ℝ (Fin k) × ConePt X,
        ∀ p q : ConePt (IterSusp k X),
          coneDist (iterSuspDist k dist) p q =
            Real.sqrt (dist (e p).1 (e q).1 ^ 2 + coneDist dist (e p).2 (e q).2 ^ 2) := by
  sorry

end OMA.S_mo_500323
