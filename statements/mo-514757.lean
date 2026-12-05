import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Interior initialization for threshold-constrained hit-and-run

Source: https://mathoverflow.net/questions/514757/hit-n-run-sampling-on-a-polytope-defined-by-pairwise-constraints-on-the-coordinates

The mixed weak and strict inequalities use the same threshold as the source.
Moving every coordinate toward one-half by a common, explicitly chosen factor
leaves the comparison matrix unchanged and gives positive clearance in every
coordinate. This provides an interior point for the classical hit-and-run
mixing theorem of Lovász and Vempala.

A raw attempt from the zero corner can have a degenerate chord. For directions
with no zero components, it succeeds exactly when all coordinates have the same
sign. The uniform sign model gives the mean number of direction attempts when
each attempt at a degenerate chord is counted and the draws are independent.
-/

namespace OMA.S_mo_514757

open scoped BigOperators

def inCube {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ 1

noncomputable def comparison (ε d : ℝ) : ℤ :=
  if d < -ε then -1 else if ε < d then 1 else 0

def sameCell {n : ℕ} (ε : ℝ) (x y : Fin n → ℝ) : Prop :=
  inCube y ∧ ∀ i j, comparison ε (y i - y j) = comparison ε (x i - x j)

noncomputable def slackReciprocal (ε d : ℝ) : ℝ :=
  if ε < d then (d - ε)⁻¹ else 0

noncomputable def shrink {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  1 / (2 * (1 + ∑ p : Fin n × Fin n, slackReciprocal ε |x p.1 - x p.2|))

noncomputable def interiorStart {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (1 - shrink ε x) * x i + shrink ε x / 2

def nontrivialChord {n : ℕ} (ε : ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ sameCell ε (0 : Fin n → ℝ) (fun i => t * v i)

def uniformSigns {n : ℕ} (s : Fin n → Bool) : Prop :=
  (∀ i, s i = true) ∨ (∀ i, s i = false)

noncomputable def directionSigns {n : ℕ} (v : Fin n → ℝ) : Fin n → Bool :=
  fun i => decide (0 < v i)

noncomputable def successProbability (n : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun s : Fin n → Bool => uniformSigns s)).card : ℝ) / (2 : ℝ) ^ n

noncomputable def expectedAttempts (n : ℕ) : ℝ :=
  ∑' t : ℕ, (1 - successProbability n) ^ t

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (ε : ℝ), 0 < ε →
      (∀ x : Fin n → ℝ, inCube x →
        0 < shrink ε x ∧ shrink ε x < 1 ∧
        sameCell ε x (interiorStart ε x) ∧
        ∃ r : ℝ, 0 < r ∧ ∀ y : Fin n → ℝ, (∀ i, |y i - interiorStart ε x i| < r) →
          sameCell ε x y) ∧
      (∀ v : Fin n → ℝ, (∀ i, v i ≠ 0) →
        (nontrivialChord ε v ↔ uniformSigns (directionSigns v))) ∧
      successProbability n = 2 / (2 : ℝ) ^ n ∧
      expectedAttempts n = (2 : ℝ) ^ (n - 1) := by
  sorry

end OMA.S_mo_514757
