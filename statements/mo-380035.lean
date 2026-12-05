import Mathlib

/-!
# On cutting disks from planar regions

Source: https://mathoverflow.net/questions/380035
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Given a planar region `R` of unit area and an integer `n`, cut `n` circular disks (their sizes need
not be equal) from `R` so that the highest fraction of `R` is taken off. The greedy algorithm
repeatedly cuts the biggest disk that can be cut from what remains of `R`. The question asks for a
convex `R` and some `n` for which the greedy algorithm fails to give an optimal result. `main`
states that such `R` and `n` exist. The further remarks of the source (triangles or squares
instead of disks, NP-completeness, covering instead of cutting) are not part of `main`.

What the thread says: the question has no answer post. Comments by J. J. Green (2020-12-30/31)
sketch examples built from three nearly equal touching circles in a row and their convex hull,
with `n = 3` and, in a limiting form, `n = 2`.

Conventions.
* The plane is `EuclideanSpace ℝ (Fin 2)` with its Lebesgue measure `volume`. The region is asked
  to be convex with area `volume R = 1`, and also compact (a convex body). The source does not say
  "compact", but `main` is an existence claim, so requiring a compact region only makes it
  stronger.
* A disk is a closed ball `closedBall c r` with `r > 0`, of area `π r²`.
* Disks are cut one after another. After the disks `(cs i, rs i)`, `i < k`, have been cut, a disk
  can be cut from what remains of `R` when it lies in `R` and does not overlap the interior of an
  earlier disk (disks may touch): `rs i + r ≤ dist (cs i) c` for every `i < k`.
* A greedy run of length `n` cuts disks `k = 0, …, n - 1` in turn, each of maximal radius among
  all disks that can be cut at that stage.
* A cutting of `n` disks is any `n` disks cut in turn as above, so that the disks lie in `R` with
  pairwise disjoint interiors. The fraction of `R` taken off is their total area, `R` having area 1.
* The greedy algorithm fails for `R` and `n` when a greedy run of length `n` exists and some cutting
  of `n` disks takes off strictly more than every greedy run of length `n` (whichever choice the
  algorithm makes among equally big disks). The existence of a greedy run is required: for a disk
  `R` and `n = 2` no greedy run exists (the first cut takes all of `R`), and without this clause
  the failure would hold vacuously.
-/

namespace OMA.S_mo_380035

open MeasureTheory

/-- The disk `closedBall c r` can be cut from what remains of `R` after the disks
`(cs i, rs i)`, `i < k`, have been cut. -/
def CanCut (R : Set (EuclideanSpace ℝ (Fin 2))) (cs : ℕ → EuclideanSpace ℝ (Fin 2)) (rs : ℕ → ℝ)
    (k : ℕ) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  0 < r ∧ Metric.closedBall c r ⊆ R ∧ ∀ i < k, rs i + r ≤ dist (cs i) c

/-- `n` disks cut in turn from `R`. -/
def IsCutting (R : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) (cs : ℕ → EuclideanSpace ℝ (Fin 2))
    (rs : ℕ → ℝ) : Prop :=
  ∀ k < n, CanCut R cs rs k (cs k) (rs k)

/-- A greedy run: each disk has maximal radius among the disks that can be cut at its stage. -/
def IsGreedyRun (R : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) (cs : ℕ → EuclideanSpace ℝ (Fin 2))
    (rs : ℕ → ℝ) : Prop :=
  ∀ k < n, CanCut R cs rs k (cs k) (rs k) ∧ ∀ c r, CanCut R cs rs k c r → r ≤ rs k

/-- The total area of the first `n` disks. -/
noncomputable def takenOff (n : ℕ) (rs : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, Real.pi * rs k ^ 2

/-- There are a convex region of area 1 and a number `n` for which the greedy algorithm fails. -/
theorem main :
    ∃ R : Set (EuclideanSpace ℝ (Fin 2)), IsCompact R ∧ Convex ℝ R ∧ volume R = 1 ∧
      ∃ n : ℕ, (∃ cs rs, IsGreedyRun R n cs rs) ∧
        ∃ cs' rs', IsCutting R n cs' rs' ∧
          ∀ cs rs, IsGreedyRun R n cs rs → takenOff n rs < takenOff n rs' := by
  sorry

end OMA.S_mo_380035
