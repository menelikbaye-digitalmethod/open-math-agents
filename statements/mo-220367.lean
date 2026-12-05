import Mathlib

/-!
# Constrained absolute orientation of 3D point sets

Source: https://mathoverflow.net/questions/220367
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Given points `p₁, …, pₙ` and `q₁, …, qₙ` in `ℝ³`, the source wants the rotation `R` and the
translation `v` that minimise the least-squares cost `∑ᵢ ‖qᵢ − R pᵢ − v‖²`. Horn's closed form
solves this when `R` is any rotation and `v` is any vector. The source asks how to solve it when the
rotations or the translations are constrained, "for instance, by allowing rotations only on the XY
plane, or translations in the Z direction", and asks for algorithms or references.

`main` is the conjunction of two parts.

Part (1), eliminating the translation, for any constraint on the rotations and any subspace of
translations. Let `G` be any set of linear maps of `ℝ³` (the allowed rotations), for example all of
`SO(3)` or the rotations about the `z`-axis. Let `W` be any linear subspace of `ℝ³`, with orthogonal
projections `P` onto `W` and `P⊥` onto `Wᗮ`. Let `p̄`, `q̄` be the centroids. A pair
`(R, v) ∈ G × W` minimises the cost over `G × W` exactly when
* `v = P (q̄ − R p̄)`, and
* `R` minimises, over `G`, the rotation-only cost
  `F(R) = ∑ᵢ ‖(qᵢ − q̄) − R (pᵢ − p̄)‖² + n ‖P⊥ (q̄ − R p̄)‖²`.

This covers both of the source's examples. With `G = SO(3)` and `W` the `z`-axis (translations in
the `Z` direction), it reduces the problem to minimising `F` over `SO(3)`, a rotation-only problem,
with `P⊥` the projection onto the `XY` plane. With `G` the rotations about the `z`-axis, it allows
any `W`. Part (1) gives no formula for the minimiser of `F`. In general that rotation-only
minimisation has no known elementary closed form, and `main` does not claim one. For example, with
`G = SO(3)` and `W` the `z`-axis, the extra term makes `F` quadratic rather than linear in `R`, so
Horn's eigenvector solution does not apply.

Part (2), the closed form for rotations only on the `XY` plane, that is, for the rotations `R_θ`
about the `z`-axis. Here the translations range over a subspace `W` that every `R_θ` maps into
itself. These subspaces are `{0}`, the `z`-axis, the `XY` plane and all of `ℝ³` (a remark, not
part of `main`). Let
`p'ᵢ = pᵢ − P p̄` and `q'ᵢ = qᵢ − P q̄`, and
* `C = ∑ᵢ (p'ᵢ,ₓ q'ᵢ,ₓ + p'ᵢ,ᵧ q'ᵢ,ᵧ)`,
* `S = ∑ᵢ (p'ᵢ,ₓ q'ᵢ,ᵧ − p'ᵢ,ᵧ q'ᵢ,ₓ)`.

A pair `(θ, v)` with `v ∈ W` minimises the cost over all of `ℝ × W` exactly when
`v = P (q̄ − R_θ p̄)` and, unless `C = S = 0`, `θ = atan2(S, C) + 2πk` for some integer `k`. When
`C = S = 0`, every angle is optimal. Taking `θ = atan2(S, C)` always satisfies the right side,
so a minimiser exists and is given by these formulas. For `W = ℝ³`, `p'` and `q'` are the points
centred at their centroids. For `W` the `z`-axis or `{0}`, the `x` and `y` coordinates in `C` and
`S` are not centred. Part (2) does not cover a subspace `W` that the `R_θ` do not preserve. For such
a `W`, part (1) still applies, but `F(R_θ)` then involves `cos 2θ` and `sin 2θ`, and the `atan2`
formula fails in general.

Not stated:
* A closed form for the minimiser of `F` in part (1) beyond the case of part (2).
* Rotations about another fixed axis in closed form. These reduce to part (2) by an orthonormal
  change of coordinates, but `main` does not state that reduction.
* Translations constrained to sets that are not linear subspaces.
* Other criteria than least squares.

Conventions.
* Points are in `EuclideanSpace ℝ (Fin 3)`, with coordinates `x 0, x 1, x 2` for `x, y, z`.
* In part (1), `G : Set (E3 →ₗ[ℝ] E3)` is an arbitrary set of linear maps. The source's constraint
  sets are subsets of `SO(3)`, and allowing any linear maps only widens the universal claim.
  Part (1) uses only linearity.
* "Rotations only on the XY plane" means the rotations `R_θ (x, y, z) = (x cos θ − y sin θ,
  x sin θ + y cos θ, z)` for `θ ∈ ℝ`. These are exactly the rotations in `SO(3)` that fix the
  `z`-axis pointwise.
* The source's sum `∑_{k=1}^n` has summands indexed by `i`. It is read as the sum over the `n`
  pairs `(pᵢ, qᵢ)`, indexed by `Fin n`.
* `n ≥ 1`. For `n = 0` the cost is `0` and every pair is a minimiser. Lean's centroid, `0⁻¹ • 0`,
  is then `0`, and both characterisations would fail whenever `W ≠ {0}`.
* The centroid is `(1/n) ∑ᵢ xᵢ`. `P` is `W.starProjection` and `P⊥` is `Wᗮ.starProjection`.
  `atan2(S, C)` is written `Complex.arg (C + S i)`, which is Mathlib's argument in `(-π, π]`.
-/

namespace OMA.S_mo_220367

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The rotation by the angle `θ` about the `z`-axis. -/
noncomputable def rotZ (θ : ℝ) (x : E3) : E3 :=
  WithLp.toLp 2
    ![Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2]

/-- The least-squares cost `∑ᵢ ‖qᵢ − R pᵢ − v‖²` of the map `R` and the translation `v`. -/
noncomputable def cost {n : ℕ} (p q : Fin n → E3) (R : E3 → E3) (v : E3) : ℝ :=
  ∑ i, ‖q i - R (p i) - v‖ ^ 2

/-- The centroid `(1/n) ∑ᵢ xᵢ`. -/
noncomputable def centroid {n : ℕ} (x : Fin n → E3) : E3 :=
  (n : ℝ)⁻¹ • ∑ i, x i

/-- The rotation-only cost left after eliminating the translation in `W`:
`F(R) = ∑ᵢ ‖(qᵢ − q̄) − R (pᵢ − p̄)‖² + n ‖P⊥ (q̄ − R p̄)‖²`. -/
noncomputable def rotCost (W : Submodule ℝ E3) {n : ℕ} (p q : Fin n → E3) (R : E3 →ₗ[ℝ] E3) : ℝ :=
  ∑ i, ‖(q i - centroid q) - R (p i - centroid p)‖ ^ 2 +
    (n : ℝ) * ‖Wᗮ.starProjection (centroid q - R (centroid p))‖ ^ 2

/-- The points shifted by the `W`-component of their centroid: `xᵢ − P (x̄)`. -/
noncomputable def shifted (W : Submodule ℝ E3) {n : ℕ} (x : Fin n → E3) (i : Fin n) : E3 :=
  x i - W.starProjection (centroid x)

/-- `C = ∑ᵢ (p'ᵢ,ₓ q'ᵢ,ₓ + p'ᵢ,ᵧ q'ᵢ,ᵧ)`. -/
noncomputable def sumC (W : Submodule ℝ E3) {n : ℕ} (p q : Fin n → E3) : ℝ :=
  ∑ i, (shifted W p i 0 * shifted W q i 0 + shifted W p i 1 * shifted W q i 1)

/-- `S = ∑ᵢ (p'ᵢ,ₓ q'ᵢ,ᵧ − p'ᵢ,ᵧ q'ᵢ,ₓ)`. -/
noncomputable def sumS (W : Submodule ℝ E3) {n : ℕ} (p q : Fin n → E3) : ℝ :=
  ∑ i, (shifted W p i 0 * shifted W q i 1 - shifted W p i 1 * shifted W q i 0)

/-- (1) For any set `G` of linear maps and any subspace `W`, `(R, v)` minimises the cost over
`G × W` exactly when `v = P (q̄ − R p̄)` and `R` minimises `rotCost W p q` over `G`.
(2) For the rotations about the `z`-axis and an invariant `W`, the minimisers are exactly the pairs
with `v = P (q̄ − R_θ p̄)` and, unless `C = S = 0`, `θ ≡ atan2(S, C) (mod 2π)`. -/
theorem main :
    (∀ (n : ℕ), 1 ≤ n → ∀ (p q : Fin n → E3) (G : Set (E3 →ₗ[ℝ] E3)) (W : Submodule ℝ E3),
      ∀ R ∈ G, ∀ v ∈ W,
        ((∀ R' ∈ G, ∀ v' ∈ W, cost p q R v ≤ cost p q R' v') ↔
          (v = W.starProjection (centroid q - R (centroid p)) ∧
            ∀ R' ∈ G, rotCost W p q R ≤ rotCost W p q R'))) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (p q : Fin n → E3) (W : Submodule ℝ E3),
      (∀ (θ : ℝ), ∀ w ∈ W, rotZ θ w ∈ W) →
      ∀ (θ : ℝ) (v : E3), v ∈ W →
        ((∀ (θ' : ℝ), ∀ v' ∈ W, cost p q (rotZ θ) v ≤ cost p q (rotZ θ') v') ↔
          (v = W.starProjection (centroid q - rotZ θ (centroid p)) ∧
            ((sumC W p q, sumS W p q) ≠ (0, 0) →
              ∃ k : ℤ, θ = Complex.arg ((sumC W p q : ℂ) + (sumS W p q : ℂ) * Complex.I) +
                (k : ℝ) * (2 * Real.pi))))) := by
  sorry

end OMA.S_mo_220367
