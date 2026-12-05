import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# A random walk on integer matrices stopped at singularity

Source: https://mathoverflow.net/questions/453553
Credit: @koganei

Each step independently chooses a uniform entry and increments it. A length-k
path therefore has probability 1/(n²)^k. Tail sums give the expected hitting
time, including paths on which the time is infinite. For the escape probability
we give a series whose coefficients are computed from the current matrix, and
distinguish the dimensions in which escape has probability zero, one, or
strictly between them.
-/

namespace OMA.S_mo_453553

abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def state {n k : ℕ} (w : Fin k → Cell n) (t : ℕ) : Square n :=
  1 + Matrix.of fun i j =>
    ((Finset.univ.filter fun s : Fin k => s.val < t ∧ w s = (i,j)).card : ℤ)

noncomputable def survival (n k : ℕ) : ℝ :=
  ((Finset.univ.filter fun w : Fin k → Cell n =>
    ∀ t : Fin (k+1), (state w t.val).det ≠ 0).card : ℝ) / (n*n : ℝ)^k

def step {n : ℕ} (A : Square n) (c : Cell n) : Square n :=
  A + Matrix.of fun i j => if c = (i,j) then 1 else 0

/-- Number of walks whose first visit to a singular matrix occurs at exactly k
steps, computed by branching from the current state. -/
def firstHits {n : ℕ} : ℕ → Square n → ℕ
  | 0, A => if A.det = 0 then 1 else 0
  | k+1, A => if A.det = 0 then 0 else ∑ c : Cell n, firstHits k (step A c)

noncomputable def escapeSeries (n : ℕ) : ℝ :=
  1 - ∑' k : ℕ, (firstHits k (1 : Square n) : ℝ) / (n*n : ℝ)^k

open Filter Topology in
theorem main : ∀ n : ℕ, 0 < n →
    Tendsto (fun L : ℕ => ∑ k ∈ Finset.range L, survival n k) atTop atTop ∧
    Tendsto (survival n) atTop (𝓝 (escapeSeries n)) ∧
    (n = 1 → escapeSeries n = 1) ∧
    (n = 2 → escapeSeries n = 0) ∧
    (3 ≤ n → escapeSeries n ∈ Set.Ioo 0 1) := by
  sorry

end OMA.S_mo_453553
