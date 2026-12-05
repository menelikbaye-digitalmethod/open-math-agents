import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Grid approximation of Euclidean interpoint distance order statistics

Source: https://mathoverflow.net/questions/402676
Credit: @davidNbreslauer

The question asks for the expectation and concentration of the k-th smallest
pairwise distance of independent uniform square points. The theorem gives
finite sums for both quantities with explicit approximation errors. Coordinates
are independent uniform reals in the closed unit interval. The complex plane
carries its Euclidean distance. Each unordered pair of distinct labels occurs
once, so equal distances retain their multiplicity. The index k starts at zero.
-/

namespace OMA.S_mo_402676

open MeasureTheory
open scoped BigOperators ENNReal

abbrev Coordinates (n : ℕ) := Fin n × Fin 2
abbrev Sample (n : ℕ) := Coordinates n → ℝ
abbrev Grid (n q : ℕ) := Coordinates n → Fin q

/-- The law of n independent uniform points in the square. -/
noncomputable def cube (n : ℕ) : Measure (Sample n) :=
  Measure.pi (fun _ : Coordinates n => volume.restrict (Set.Icc (0 : ℝ) 1))

def pairIndices (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

/-- Zero-based order statistic with multiplicity. -/
noncomputable def kth {ι : Type*} (s : Finset ι) (f : ι → ℝ) (k : ℕ) : ℝ :=
  sInf {t : ℝ | k < (s.filter (fun i => f i ≤ t)).card}

def point {n : ℕ} (x : Sample n) (i : Fin n) : ℂ := ⟨x (i,0), x (i,1)⟩

noncomputable def distanceOrder {n : ℕ} (k : ℕ) (x : Sample n) : ℝ :=
  kth (pairIndices n) (fun p => dist (point x p.1) (point x p.2)) k

/-- The right endpoint of the unit interval belongs to the last grid cell. -/
noncomputable def gridIndex (q : ℕ) (hq : 0 < q) (x : ℝ) : Fin q :=
  ⟨min (q-1) ⌊(q:ℝ)*x⌋₊, by have := min_le_left (q-1) ⌊(q:ℝ)*x⌋₊; omega⟩

noncomputable def encode {n : ℕ} (q : ℕ) (hq : 0 < q) (x : Sample n) : Grid n q :=
  fun i => gridIndex q hq (x i)

noncomputable def centers {n q : ℕ} (a : Grid n q) : Sample n :=
  fun i => ((a i : ℝ) + 1/2) / q

noncomputable def gridMean (n k q : ℕ) : ℝ :=
  (∑ a : Grid n q, distanceOrder k (centers a)) / Fintype.card (Grid n q)

noncomputable def gridTail (n k q : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ((Finset.univ.filter (fun a : Grid n q =>
    t ≤ |distanceOrder k (centers a) - gridMean n k q|)).card : ℝ≥0∞) /
    Fintype.card (Grid n q)

/-- The expectation has certified absolute error sqrt(2)/q. The two finite
grid tails enclose the true centered tail with twice this shift, including atoms. -/
theorem main :
    ∀ (n k q : ℕ), 2 ≤ n → k < n.choose 2 → ∀ hq : 0 < q,
    let μ := cube n
    let X := distanceOrder (n := n) k
    let m := ∫ x, X x ∂μ
    let ε := Real.sqrt 2 / q
    (∀ x : Sample n, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      |X x - X (centers (encode q hq x))| ≤ ε) ∧
    |m - gridMean n k q| ≤ ε ∧
    ∀ t : ℝ,
      gridTail n k q (t + 2*ε) ≤ μ {x | t ≤ |X x - m|} ∧
      μ {x | t ≤ |X x - m|} ≤ gridTail n k q (t - 2*ε) := by
  sorry

end OMA.S_mo_402676
