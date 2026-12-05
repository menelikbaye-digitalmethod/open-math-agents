import Mathlib

/-!
# MathOverflow 395817: A polar open set in a topological subspace?

Source: https://mathoverflow.net/questions/395817
Credit: @YevhenDiachenko0

The question: `U` is a bounded open set in `ℝ^m` (`m ≥ 2`). Is it possible that a non-empty set
`E ⊆ ∂U` which is open in `∂U` (subspace topology) is polar? As in the post, `E` is polar when some
superharmonic function on an open neighbourhood of `E` takes the value `+∞` at every point of `E`.
`main` states the positive answer for every dimension `m ≥ 2`.

Conventions. `ℝ^m` is `EuclideanSpace ℝ (Fin m)` with Lebesgue measure, `∂U` is `frontier U`, and
`E` open in `∂U` means `E = O ∩ ∂U` for an open `O`. Superharmonic is the standard notion: a function
`u` on an open `Ω` with values in `(-∞, +∞]` (here `EReal`-valued, only values on `Ω` matter) which
is lower semicontinuous, not identically `+∞` on any connected component of `Ω`, and satisfies
`u x ≥ (1/|B|) ∫_B u` for every ball `B = B(x, r)` whose closure lies in `Ω` (the volume-mean form of
the super-mean-value property, equivalent to the spherical-mean form). Since `u` may be `+∞`, the
mean inequality is written for all truncations `min u t`, `t` real (bounded Borel functions on the
ball; their integrability is also recorded), which by monotone convergence is the same as the
inequality for `u` itself.
-/

namespace OMA.S_mo_395817

/-- `u` is superharmonic on the open set `Ω ⊆ ℝ^m`: lower semicontinuous on `Ω`, never `-∞` on `Ω`,
not identically `+∞` on any connected component of `Ω`, and `u x ≥` the volume mean of `u` over
every ball `B(x, r)` with closure in `Ω`. The mean inequality is stated for the truncations
`min u t` (`t` real), which are bounded Borel functions on the ball. -/
def SuperharmonicOn {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → EReal)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  LowerSemicontinuousOn u Ω ∧
  (∀ x ∈ Ω, u x ≠ ⊥) ∧
  (∀ x ∈ Ω, ∃ y ∈ connectedComponentIn Ω x, u y ≠ ⊤) ∧
  ∀ x : EuclideanSpace ℝ (Fin m), ∀ r : ℝ, 0 < r → Metric.closedBall x r ⊆ Ω → ∀ t : ℝ,
    MeasureTheory.IntegrableOn (fun y => (min (u y) (t : EReal)).toReal) (Metric.ball x r)
      MeasureTheory.volume ∧
    ((⨍ y in Metric.ball x r, (min (u y) (t : EReal)).toReal ∂MeasureTheory.volume : ℝ) : EReal)
      ≤ u x

/-- `E` is polar: some superharmonic function on an open neighbourhood of `E` is `+∞` on `E`. -/
def IsPolar {m : ℕ} (E : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∃ Ω : Set (EuclideanSpace ℝ (Fin m)), IsOpen Ω ∧ E ⊆ Ω ∧
    ∃ u : EuclideanSpace ℝ (Fin m) → EReal, SuperharmonicOn u Ω ∧ ∀ x ∈ E, u x = ⊤

theorem main : ∀ m : ℕ, 2 ≤ m →
    ∃ U : Set (EuclideanSpace ℝ (Fin m)), IsOpen U ∧ Bornology.IsBounded U ∧
      ∃ E : Set (EuclideanSpace ℝ (Fin m)), E.Nonempty ∧
        (∃ O : Set (EuclideanSpace ℝ (Fin m)), IsOpen O ∧ E = O ∩ frontier U) ∧ IsPolar E := by
  sorry

end OMA.S_mo_395817
