import Mathlib

/-!
# Largest spherical surface fraction in a uniformly shifted cubic tessellation

Source: https://mathoverflow.net/questions/256397, etal (CC BY-SA 4.0).
Formalization credit: @brownjasonlee.

The source uses ambient dimension D, with a circle at D=2. Here D=d+1.
For every positive side length the expected largest fraction is the limit of
finite counts of lattice nodes. At side length at least the sphere diameter,
the central cell is largest for almost every shift. The expectation then has
a separate product formula integrated against ordinary uniform surface measure.
-/
namespace OMA.S_mo_256397
open Set MeasureTheory Real Filter Metric
open scoped ENNReal Topology InnerProductSpace Pointwise
noncomputable section
variable {d n : ℕ}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

abbrev Sphere (d : ℕ) := Metric.sphere (0 : Space d) 1

abbrev Coordinates (d : ℕ) := Fin (d+1) → ℝ

abbrev Grid (d q : ℕ) := Fin (d+1) → Fin q

abbrev Label (d : ℕ) := Fin (d+1) → ℤ

abbrev coordinateLaw : Measure ℝ := volume.restrict (Icc (-1:ℝ) 1)

/- Unnormalized volume on the reference shift cube [-1,1] in each coordinate. -/
abbrev cube (d : ℕ) := Measure.pi fun _ : Fin (d+1) => coordinateLaw

def area (d : ℕ) : Measure (Sphere d) := (volume : Measure (Space d)).toSphere

/- Normalized spherical surface measure. -/
def uniform (d : ℕ) : Measure (Sphere d) := ((area d) univ)⁻¹ • area d

def vec {d : ℕ} (x : Coordinates d) : Space d := WithLp.toLp 2 x

def midpoint {q : ℕ} (i : Fin q) : ℝ := (2*(i:ℝ)+1)/q - 1

def center {d q : ℕ} (a : Grid d q) : Space d := vec fun j => midpoint (a j)

def unitVec (x : Space d) : Space d := ‖x‖⁻¹ • x

/- A uniform reference coordinate y becomes a uniform offset L(y+1)/2 in one grid period. -/
def shift (L : ℝ) (y : Coordinates d) (j : Fin (d+1)) := L*((y j+1)/2)

def index (L s x : ℝ) : ℤ := ⌊(x+s)/L⌋

/- Integer cell address of a radially projected point for this grid offset. -/
def labelAt {d : ℕ} (L : ℝ) (s : Coordinates d) (x : Space d) : Label d :=
  fun j => index L (shift L s j) ((unitVec x) j)

def slack (d q : ℕ) : ℝ := 2*((d:ℝ)+1)/q

/- The grid mass in a cell counts ball centers after radial projection. -/
def nodeCell {d q : ℕ} (L : ℝ) (s : Coordinates d) (a : Label d) : Finset (Grid d q) := by
  classical
  exact Finset.univ.filter fun b =>
    ‖center b‖^2 - 1 ≤ slack d q ∧ labelAt L s (center b) = a

/- The slack includes every true ball point after rounding and tends to zero. -/
def ballNodes (d q : ℕ) : Finset (Grid d q) := by
  classical
  exact Finset.univ.filter fun b => ‖center b‖^2-1 ≤ slack d q

def ratio {d q : ℕ} (L : ℝ) (s : Coordinates d) (a : Label d) : ℝ :=
  ((nodeCell (q:=q) L s a).card:ℝ) / (ballNodes d q).card

def bound (L : ℝ) : ℤ := (⌈1/L⌉₊ : ℤ)+2

/- This finite range covers every cell that can meet the sphere. -/
def labels (d : ℕ) (L : ℝ) : Finset (Label d) :=
  Finset.Icc (fun _ => -(bound L)) (fun _ => bound L)

def maxGrid {q : ℕ} (J : Finset (Label d)) (hJ : J.Nonempty) (L : ℝ) (s : Coordinates d) :=
  J.sup' hJ fun a => ratio (q:=q) L s a

def surfaceCell (L : ℝ) (s : Coordinates d) (a : Label d) : Set (Sphere d) :=
  {u | ∀ j, index L (shift L s j) ((u : Space d) j) = a j}

/- The largest normalized surface mass among all integer cell addresses. -/
def largest (d : ℕ) (L : ℝ) (s : Coordinates d) :=
  sSup (Set.range fun a : Label d => (uniform d).real (surfaceCell L s a))

/- Average the largest cell occupancy across all midpoint grid offsets. -/
def gridAverage (d q : ℕ) (L : ℝ) : ℝ :=
  (∑ b : Grid d q, maxGrid (q:=q) (labels d L) (by exact ⟨0,Finset.mem_Icc.mpr ⟨fun j => by simp [bound], fun j => by simp [bound]; omega⟩⟩) L (fun j => midpoint (b j))) / (q:ℝ)^(d+1)


theorem main : ∀ (d : ℕ) (L : ℝ), 0 < L →
    let expected := (∫ s, largest d L s ∂cube d) / (cube d).real univ
    Tendsto (fun k : ℕ => gridAverage d (k+1) L) atTop (𝓝 expected) ∧
    (2 ≤ L → expected = ∫ u : Sphere d, ∏ j, (1-|((u:Space d) j)|/L) ∂uniform d) := by
  sorry

end
end OMA.S_mo_256397
