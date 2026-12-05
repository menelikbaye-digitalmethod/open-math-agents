import Mathlib

/-!
# Number of distinct directions in the integer points of a disc and of a square

Source: https://mathoverflow.net/questions/309218

Question (MathOverflow 309218). Non-zero vectors `v, w ∈ ℝ²` are called equivalent if they span the
same line (`∃ C, v = C w`) and distinct otherwise. For the collections `V(R) := ℤ² ∩ B(0,R)` and
`W(R) := ℤ² ∩ [-R,R]²` (`R > 0`), how many distinct non-zero directions (equivalence classes) are
there in `V(R)`, respectively in `W(R)`? Any known behaviour (estimates, asymptotics) is of interest.

The question asks for a number and not for a yes/no claim, so the claim formalised below is the
known answer, namely the exact count for the square and the leading-order asymptotics for both
collections:
* the number of directions in `W(R)` is exactly `4 ∑_{k ≤ R} φ(k)` (`φ` is Euler's totient);
* as `R → ∞` the number of directions in `V(R)` is `(3/π) R² + o(R²)`;
* as `R → ∞` the number of directions in `W(R)` is `(12/π²) R² + o(R²)`.
(Heuristically: a fraction `6/π²` of the integer vectors are primitive, a primitive vector and its
negative span the same line, and the area is `π R²`, respectively `4 R²`.)

Conventions.
* The plane is `EuclideanSpace ℝ (Fin 2)`; `ℤ²` is the set of vectors whose two coordinates are
  integers.
* `B(0,R)` is read as the closed Euclidean ball `Metric.closedBall 0 R` (the open ball gives the
  same limit), and `[-R,R]²` is the closed square `{v | ∀ i, -R ≤ v i ≤ R}`.
* The number of distinct non-zero directions of a set `A` is the number of distinct lines
  `span ℝ {v}` with `v ∈ A` and `v ≠ 0`, i.e. the number of classes of non-zero vectors of `A` under
  the relation `span ℝ {v} = span ℝ {w}`. It is a `Set.ncard`; the sets involved are finite, so no
  junk value of `Set.ncard` occurs.
* `R` is a real number; the exact count is stated for every real `R > 0` with the sum running over
  `1 ≤ k ≤ ⌊R⌋` (an empty sum, i.e. `0`, when `R < 1`), and the limits are taken as `R → +∞`
  through the reals.
* The remark of the question about higher dimensions (hyperplanes) is not formalised.
-/

namespace OMA.S_mo_309218

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The integer lattice `ℤ² ⊆ ℝ²`: the vectors both of whose coordinates are integers. -/
def IntVec : Set Plane := {v | ∀ i, ∃ z : ℤ, v i = z}

/-- `V(R) = ℤ² ∩ B(0,R)`, with `B(0,R)` the closed Euclidean ball of radius `R` about the origin. -/
def V (R : ℝ) : Set Plane := IntVec ∩ Metric.closedBall 0 R

/-- `W(R) = ℤ² ∩ [-R,R]²`, the integer vectors in the closed square of half-side `R`. -/
def W (R : ℝ) : Set Plane := IntVec ∩ {v | ∀ i, v i ∈ Set.Icc (-R) R}

/-- The number of distinct non-zero directions of `A`: the number of distinct lines `span ℝ {v}`
spanned by non-zero vectors `v ∈ A`. -/
noncomputable def numDirections (A : Set Plane) : ℕ :=
  Set.ncard ((fun v : Plane => Submodule.span ℝ {v}) '' (A \ {0}))

/-- Exact count of directions in `W(R)`: `4 ∑_{1 ≤ k ≤ ⌊R⌋} φ(k)`. As `R → ∞`, `V(R)` has
`(3/π) R² + o(R²)` distinct directions and `W(R)` has `(12/π²) R² + o(R²)` distinct directions. -/
theorem main :
    (∀ R : ℝ, 0 < R →
      numDirections (W R) = 4 * ∑ k ∈ Finset.Icc 1 ⌊R⌋₊, Nat.totient k) ∧
    Filter.Tendsto (fun R : ℝ => (numDirections (V R) : ℝ) / R ^ 2) Filter.atTop
        (nhds (3 / Real.pi)) ∧
    Filter.Tendsto (fun R : ℝ => (numDirections (W R) : ℝ) / R ^ 2) Filter.atTop
        (nhds (12 / Real.pi ^ 2)) := by
  sorry

end OMA.S_mo_309218
