import Mathlib

/-!
# Folding polygons into vessels

Source: https://mathoverflow.net/questions/395834/folding-polygons-into-vessels
Question by Nandakumar R. Local statement prepared for Vol Case (@volcase).

We use the original one-facet opening. The blank is a simple polygonal disk and
its entire final image is the surface of a convex polytope with an open facet
removed. Raw edges may end below the rim. Positions are normalized by putting
the lid in the horizontal coordinate plane with the solid below it.

The source leaves the physical folding convention implicit. Here the final
crease pattern is finite, a forming motion may use temporary creases or bend
the paper, and exact material arclength is preserved at every time. Layer
contact is allowed with a uniform separation witness for the entire motion.
The small perturbations in that witness serve only to distinguish layers.
This is an explicit modeling convention; equivalence to other layer-order
definitions is not assumed. See Demaine, Devadoss, Mitchell and O'Rourke,
https://erikdemaine.org/papers/PaperReachability_CCCG2004/paper.pdf .

The source asks how to maximize capacity and gives no proposed general value.
`main` is the attainment reading of that goal: exhibit an admissible wrapping
whose capacity dominates every competitor. It leaves attainment itself open.
The supremum is defined independently for the possibility of limiting shapes.
-/

namespace OMA.S_mo_395834

open Set MeasureTheory
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Time := unitInterval

def triangle (v : Fin 3 → Plane) : Set Plane :=
  convexHull ℝ (Set.range v)

/-- Finite unions of filled triangles permit concave blank outlines.
The disk condition excludes holes and components that merely touch. -/
structure Blank where
  region : Set Plane
  polygonal : ∃ (n : ℕ) (v : Fin n → Fin 3 → Plane),
    region = ⋃ i, triangle (v i)
  hasInterior : (interior region).Nonempty
  disk : Nonempty (region ≃ₜ (Time × Time))

def flat (x : Plane) : Space := !₂[x 0, x 1, 0]

def solid (v : Finset Space) : Set Space := convexHull ℝ (v : Set Space)

/-- The intersection with z = 0 is an entire supporting facet. Its planar
interior being nonempty rules out selecting just an edge or a vertex. -/
structure Vessel where
  vertices : Finset Space
  hasInterior : (interior (solid vertices)).Nonempty
  belowLid : ∀ x ∈ solid vertices, x 2 ≤ 0
  lidHasArea : (interior (flat ⁻¹' solid vertices)).Nonempty

def Vessel.lid (K : Vessel) : Set Space :=
  solid K.vertices ∩ {x | x 2 = 0}

/-- The full rim is retained by using the relative interior of the lid. -/
def Vessel.shell (K : Vessel) : Set Space :=
  frontier (solid K.vertices) \ intrinsicInterior ℝ K.lid

noncomputable def Vessel.capacity (K : Vessel) : ℝ≥0∞ :=
  volume (solid K.vertices)

/-- A finite cover by material triangles on which the final placement is
rigid. Intersecting the triangle edges gives a subdivision if refinement is
needed. One map on the whole sheet enforces agreement along every seam. -/
def HasCreasePattern (P : Blank) (f : P.region → Space) : Prop :=
  ∃ (n : ℕ) (v : Fin n → Fin 3 → Plane),
    P.region = ⋃ i, triangle (v i) ∧
    ∀ i, ∃ place : Plane →ᵃⁱ[ℝ] Space,
      ∀ p : P.region, p.val ∈ triangle (v i) → f p = place p.val

/-- Total variation of a parametrized material path is its arclength.
Distances are measured along that path, including when layers coincide. -/
def PreservesMaterialLengths (P : Blank) (f : P.region → Space) : Prop :=
  ∀ γ : C(Time, P.region),
    eVariationOn (fun t => f (γ t)) univ = eVariationOn (fun t => (γ t).val) univ

/-- Arbitrarily small, time-coherent separations into embedded sheets.
Continuous injective slices of a compact polygonal disk are embeddings.
These comparison maps may stretch; the ideal motion itself is inextensible. -/
def AllowsLayerContact (P : Blank) (F : C(Time × P.region, Space)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ G : C(Time × P.region, Space),
    (∀ p : P.region, G (0, p) = flat p.val) ∧
    (∀ t : Time, Function.Injective (fun p : P.region => G (t, p))) ∧
    ∀ tp : Time × P.region, dist (G tp) (F tp) < ε

structure Wrapping (P : Blank) where
  vessel : Vessel
  motion : C(Time × P.region, Space)
  startsFlat : ∀ p : P.region, motion (0, p) = flat p.val
  inextensible : ∀ t : Time, PreservesMaterialLengths P (fun p => motion (t, p))
  noncrossing : AllowsLayerContact P motion
  finalCreases : HasCreasePattern P (fun p => motion (1, p))
  coversExactly : Set.range (fun p : P.region => motion (1, p)) = vessel.shell

def attainable (P : Blank) : Set ℝ≥0∞ :=
  Set.range (fun w : Wrapping P => w.vessel.capacity)

noncomputable def capacitySupremum (P : Blank) : ℝ≥0∞ := sSup (attainable P)

/-- Find a wrapping of maximum capacity for each given polygonal blank. -/
theorem main : ∀ P : Blank, ∃ best : Wrapping P,
    IsGreatest (attainable P) best.vessel.capacity := by
  sorry

end OMA.S_mo_395834
