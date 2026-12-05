import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Expected numbers of small clusters in a random binary square

Source: https://mathoverflow.net/questions/306974
Credit: @davidNbreslauer

Sites of an L by L square are independently occupied with probability p. Sites
sharing a side or corner are neighbors. The exterior of the square is omitted.
The source asks how far the observed decrease in mean cluster counts extends
for the first few sizes. We state the size comparisons 1 versus 2, 2 versus 3,
and 3 versus 4 for every fixed interior p in sufficiently large squares, along
with the limiting mean per site for each size. Reflections and rotations with
different orientations represent different placements.
-/

namespace OMA.S_mo_306974
open MeasureTheory Set ProbabilityTheory
open scoped Classical BigOperators

abbrev Site := ℤ × ℤ

abbrev Shape := Finset Site

/-- The eight noncentral offsets of a 3 by 3 square. -/
def offsets : Shape :=
  {(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)}

def shift (d : Site) (A : Shape) : Shape := A.image (d + ·)

def boundary (A : Shape) : Shape := (A.biUnion (fun z => shift z offsets)) \ A

def lower (s : Finset ℤ) : ℤ := if h : s.Nonempty then s.min' h else 0

/-- Translation to the lower left corner of the bounding box. -/
def canon (A : Shape) : Shape :=
  shift (-(lower (A.image Prod.fst)), -(lower (A.image Prod.snd))) A

/-- Each set of animals retains rotations and reflections, and identifies only translates. -/
def animals : ℕ → Finset Shape
  | 0 => ∅
  | 1 => {{(0,0)}}
  | k+2 => (animals (k+1)).biUnion (fun A => (boundary A).image (fun z => canon (insert z A)))

noncomputable def density (k : ℕ) (p : ℝ) : ℝ :=
  ∑ A ∈ animals k, p^k * (1-p)^(boundary A).card

namespace SitePercolation
variable {V : Type*} [Fintype V]

noncomputable def siteLaw (p : unitInterval) : Measure (V → Bool) :=
  Measure.pi fun _ : V => bernoulliMeasure true false p

def prescribed (S T : Finset V) (ω : V → Bool) : Prop :=
  (∀ i ∈ S, ω i = true) ∧ (∀ i ∈ T, ω i = false)

end SitePercolation

namespace AnimalBulk

/-- Normed shape with its left/bottom extrema at zero and tight side lengths. -/
structure Tight (A : Shape) (w h : ℕ) : Prop where
  box : ∀ z ∈ A, 0 ≤ z.1 ∧ z.1 < w ∧ 0 ≤ z.2 ∧ z.2 < h
  xmin : ∃ z ∈ A, z.1 = 0
  ymin : ∃ z ∈ A, z.2 = 0
  xmax : ∃ z ∈ A, z.1+1 = w
  ymax : ∃ z ∈ A, z.2+1 = h

/-- Anchors for which the translated bounding rectangle lies in the L by L square. -/
noncomputable def placements (L w h : ℕ) : Finset Site :=
  (Finset.Ico (0:ℤ) ((L:ℤ)+1-w)) ×ˢ (Finset.Ico (0:ℤ) ((L:ℤ)+1-h))

noncomputable def window (L : ℕ) : Shape :=
  (Finset.Ico (0:ℤ) (L:ℤ)) ×ˢ (Finset.Ico (0:ℤ) (L:ℤ))

/-- Clip prescribed occupied and empty sites to the finite sampling window. -/
noncomputable def event (L : ℕ) (A : Shape) (d : Site) : Set (↥(window L) → Bool) :=
  {ω | SitePercolation.prescribed ((shift d A).subtype (· ∈ window L))
    ((shift d (boundary A)).subtype (· ∈ window L)) ω}

/-- Canonical side lengths (arbitrary values on shapes outside the animal family). -/
noncomputable def sides (A : Shape) : ℕ × ℕ :=
  if h : ∃ w h, Tight A w h then (h.choose, h.choose_spec.choose) else (0,0)

/-- The number of size-k maximal occupied animal placements in a realized square. -/
noncomputable def countAt (k L : ℕ) (ω : ↥(window L) → Bool) : ℕ :=
  ∑ A ∈ animals k, ((placements L (sides A).1 (sides A).2).filter
    (fun d => ω ∈ event L A d)).card

/-- Expected number in one entire L by L Bernoulli square. -/
noncomputable def meanCount (k : ℕ) (p : unitInterval) (L : ℕ) : ℝ :=
  ∫ ω, (countAt k L ω : ℝ) ∂(SitePercolation.siteLaw p)

end AnimalBulk

theorem main :
    (∀ (k : ℕ) (p : unitInterval),
      Filter.Tendsto (fun L : ℕ => AnimalBulk.meanCount k p L / (L : ℝ)^2)
        Filter.atTop (nhds (density k p))) ∧
    ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
      ∀ (k : ℕ), 1 ≤ k → k ≤ 3 →
        density (k+1) p < density k p ∧
          ∀ᶠ L : ℕ in Filter.atTop, AnimalBulk.meanCount (k+1) p L < AnimalBulk.meanCount k p L := by
  sorry

end OMA.S_mo_306974
