import Mathlib

/-!
# MathOverflow 82784: Gromov-Hausdorff convergence for locally finite spaces

Source: https://mathoverflow.net/questions/82784
Credit: @YevhenDiachenko0

All metrics `d_n` and `d` live on one fixed finite or countable set `X` and are locally finite
(closed balls are finite). `R_x` is the radius of the smallest closed ball about `x` containing at
least two points, i.e. the infimum of the `r` with some `y ≠ x`, `d x y ≤ r` (junk value 0 when `X`
has one point). `(X, d)` is `δ`-connected when `δ ≥ 0` satisfies conditions 1, 2, 3 of the post.
Question: if every `(X, d_n)` is `δ_n`-connected and `(X, d_n) → (X, d)` in the Gromov-Hausdorff
sense, is it true that `δ_n → δ` and `(X, d)` is `δ`-connected (for some `δ`)?

Conventions. The spaces need not be compact, so Gromov-Hausdorff convergence is stated with
correspondences of distortion tending to 0 (twice the Gromov-Hausdorff distance is the infimum of
the distortions); this implies pointed convergence. Condition 3 is typeset in the post with a
plain `d` next to the radii `R^n`; the natural reading (steps measured in `d_n`) is part of
`DeltaConnected (dn n) (δn n)`, and the literal reading (steps measured in the limit metric `d`)
is assumed as well, as `Chains d (dn n) (δn n)`, so that the statement covers both readings.
-/

namespace OMA.S_mo_82784

/-- `d` is a metric on the set `X`. -/
def IsMetric {X : Type} (d : X → X → ℝ) : Prop :=
  (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y, d x y = d y x) ∧ ∀ x y z, d x z ≤ d x y + d y z

/-- `(X, d)` is locally finite: every closed ball is a finite set. -/
def LocallyFinite {X : Type} (d : X → X → ℝ) : Prop :=
  ∀ (x : X) (r : ℝ), {y : X | d x y ≤ r}.Finite

/-- `R_x`: the radius of the smallest closed ball about `x` that contains at least two points. -/
noncomputable def rad {X : Type} (d : X → X → ℝ) (x : X) : ℝ :=
  sInf {r : ℝ | ∃ y, y ≠ x ∧ d x y ≤ r}

/-- Condition 3 of the question: any two points are joined by a finite chain whose steps, measured
with `ds`, are at most `min (R_{x_i} + δ) (R_{x_{i-1}} + δ)`, the radii `R` being those of `d`. -/
def Chains {X : Type} (ds d : X → X → ℝ) (δ : ℝ) : Prop :=
  ∀ x y, ∃ (m : ℕ) (p : ℕ → X), p 0 = x ∧ p m = y ∧
    ∀ i, i < m → ds (p (i + 1)) (p i) ≤ min (rad d (p (i + 1)) + δ) (rad d (p i) + δ)

/-- `(X, d)` is `δ`-connected: `δ` is non-negative and satisfies conditions 1, 2, 3 of the
question (in condition 3 the steps are measured with `d` itself). -/
def DeltaConnected {X : Type} (d : X → X → ℝ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧
  (∀ x y, |rad d x - rad d y| ≤ δ) ∧
  (∀ δ' : ℝ, 0 ≤ δ' → (∀ x y, |rad d x - rad d y| ≤ δ') → δ ≤ δ') ∧
  Chains d d δ

/-- Gromov-Hausdorff convergence `(X, dn n) → (X, d)`, stated with correspondences: for every
`ε > 0`, eventually there is a correspondence between `(X, dn n)` and `(X, d)` of distortion at
most `ε`. -/
def GHTendsto {X : Type} (dn : ℕ → X → X → ℝ) (d : X → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → ∃ C : X → X → Prop,
    (∀ x, ∃ y, C x y) ∧ (∀ y, ∃ x, C x y) ∧
    ∀ x y x' y', C x y → C x' y' → |dn n x x' - d y y'| ≤ ε

theorem main : ∀ (X : Type) [Countable X] (dn : ℕ → X → X → ℝ) (d : X → X → ℝ) (δn : ℕ → ℝ),
    (∀ n, IsMetric (dn n)) → IsMetric d →
    (∀ n, LocallyFinite (dn n)) → LocallyFinite d →
    (∀ n, DeltaConnected (dn n) (δn n)) → (∀ n, Chains d (dn n) (δn n)) → GHTendsto dn d →
    ∃ δ : ℝ, Filter.Tendsto δn Filter.atTop (nhds δ) ∧ DeltaConnected d δ := by
  sorry

end OMA.S_mo_82784
