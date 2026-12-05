import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Cover time of a biased reflected walk on a rectangular lattice

Source: https://mathoverflow.net/questions/67799/cover-time-for-a-biased-random-walk-on-an-n-dimensional-integer-lattice

The axis lengths count edges, so coordinate i ranges from 0 through length i.
A step first samples an axis and sign from the given probabilities, independently
of earlier samples. Both endpoint conventions are modeled: an outward proposal
can stay put, or it can bounce one step inward if the axis has a second vertex.
The initial vertex has already been visited at time zero.

For strictly positive directional probabilities the claim gives a finite
exact expression from killed transition matrices and a multiplicative bound
from the explicit product stationary law. The bound uses the smallest
directional probability δ and the smallest stationary mass πmin. The worst
starting vertex has mean cover time at least 1 / πmin - 1. Zero probabilities
need separate reachability analysis and are not assumed to give finite cover.
-/

namespace OMA.S_mo_67799

open scoped BigOperators ENNReal

inductive Reflection where
  | stay
  | bounce
  deriving DecidableEq

abbrev Vertex {n : ℕ} (length : Fin n → ℕ) := (i : Fin n) → Fin (length i + 1)

abbrev Direction (n : ℕ) := Fin n × Bool

def advance (rule : Reflection) {length : ℕ} (z : Fin (length + 1))
    (up : Bool) : Fin (length + 1) :=
  if up then
    if h : z.val < length then ⟨z.val + 1, Nat.succ_lt_succ h⟩
    else if rule = .bounce then ⟨z.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩
    else z
  else
    if z.val = 0 then
      if rule = .bounce then
        ⟨min length 1, lt_of_le_of_lt (min_le_left _ _) (Nat.lt_succ_self _)⟩
      else z
    else ⟨z.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) z.isLt⟩

def step {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (x : Vertex length) (d : Direction n) : Vertex length :=
  Function.update x d.1 (advance rule (x d.1) d.2)

def position {n : ℕ} {length : Fin n → ℕ} (rule : Reflection) (x : Vertex length) :
    (t : ℕ) → (Fin t → Direction n) → Vertex length
  | 0, _ => x
  | t + 1, path =>
      step rule (position rule x t (fun i => path i.castSucc)) (path (Fin.last t))

noncomputable def visited {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (x : Vertex length) (t : ℕ) (path : Fin t → Direction n) : Finset (Vertex length) := by
  classical
  exact Finset.univ.image (fun j : Fin (t + 1) =>
    position rule x j.val
      (fun i => path ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩))

noncomputable def notCovered {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (prob : Direction n → ℝ) (x : Vertex length) (t : ℕ) : ℝ := by
  classical
  exact ∑ path : Fin t → Direction n,
    if visited rule x t path = Finset.univ then 0 else ∏ j, prob (path j)

noncomputable def expectedCover {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (prob : Direction n → ℝ) (x : Vertex length) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (notCovered rule prob x t)

noncomputable def transitions {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (prob : Direction n → ℝ) : Matrix (Vertex length) (Vertex length) ℝ := by
  classical
  exact fun x y => ∑ d : Direction n, if step rule x d = y then prob d else 0

noncomputable def killed {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (prob : Direction n → ℝ) (target : Finset (Vertex length)) :
      Matrix (Vertex length) (Vertex length) ℝ := by
  classical
  exact fun x y => if x ∈ target ∨ y ∈ target then 0 else transitions rule prob x y

noncomputable def meanHit {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (prob : Direction n → ℝ) (x : Vertex length) (target : Finset (Vertex length)) : ℝ := by
  classical
  let fundamental := (1 - killed rule prob target)⁻¹
  exact if x ∈ target then 0 else ∑ y ∈ Finset.univ \ target, fundamental x y

noncomputable def exactCover {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (prob : Direction n → ℝ) (x : Vertex length) : ℝ := by
  classical
  exact ∑ target ∈ (Finset.univ : Finset (Vertex length)).powerset.erase ∅,
    (-1 : ℝ) ^ (target.card - 1) * meanHit rule prob x target

/-- For the edge from j to j+1, the upward and downward proposal masses.
At a bouncing endpoint both signs on that axis move along the same edge. -/
noncomputable def edgeRatio {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    (prob : Direction n → ℝ) (i : Fin n) (j : ℕ) : ℝ :=
  (if rule = .bounce ∧ j = 0 then prob (i, true) + prob (i, false) else prob (i, true)) /
  (if rule = .bounce ∧ j + 1 = length i then
    prob (i, true) + prob (i, false) else prob (i, false))

noncomputable def axisWeight {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    (prob : Direction n → ℝ) (i : Fin n) (z : Fin (length i + 1)) : ℝ :=
  ∏ j ∈ Finset.range z.val, edgeRatio length rule prob i j

noncomputable def stationary {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (prob : Direction n → ℝ) (x : Vertex length) : ℝ :=
  ∏ i : Fin n, axisWeight length rule prob i (x i) /
    (∑ j : Fin (length i + 1), axisWeight length rule prob i j)

noncomputable def minMass {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (prob : Direction n → ℝ) : ℝ :=
  sInf (Set.range (stationary (length := length) rule prob))

noncomputable def harmonic (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1)

theorem main : ∀ (n : ℕ) (length : Fin n → ℕ) (rule : Reflection)
    (prob : Direction n → ℝ) (δ : ℝ), 0 < n → 0 < δ →
    (∀ d, δ ≤ prob d) → (∑ d, prob d) = 1 →
    0 < minMass (length := length) rule prob ∧
    (∑ x : Vertex length, stationary rule prob x) = 1 ∧
    (∀ x y : Vertex length,
      stationary rule prob x * transitions rule prob x y =
        stationary rule prob y * transitions rule prob y x) ∧
    (∀ target : Finset (Vertex length), target.Nonempty →
      IsUnit (Matrix.det (1 - killed rule prob target))) ∧
    (∀ x : Vertex length,
      expectedCover rule prob x = ENNReal.ofReal (exactCover rule prob x) ∧
      expectedCover rule prob x ≤ ENNReal.ofReal
        (((∑ i, (length i : ℝ)) / (δ * minMass (length := length) rule prob)) *
          harmonic (Fintype.card (Vertex length) - 1))) ∧
    ∃ x : Vertex length,
      ENNReal.ofReal (1 / minMass (length := length) rule prob - 1) ≤ expectedCover rule prob x := by
  sorry

end OMA.S_mo_67799
