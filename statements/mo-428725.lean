import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Are the 54 equilateral triangles from Morley's trisector lines exhaustive?

Source: https://mathoverflow.net/questions/428725
Credit: @davidNbreslauer

Spiridon Kuruklis gives 18 Morley and 36 two-angle constructions. His source
paper counts six full trisector lines per vertex and uses intersections of lines
from distinct vertices, giving 108 candidate points for a general triangle.
Normalize A=(0,0), B=(1,0), and place C above the baseline. The parameters are
the positive interior angles at A and B, measured in radians. Every triangle up
to Euclidean similarity and reflection is represented. Directions use the two
ordinary internal trisectors and their rotations through pi/3 and 2*pi/3.
Parallel pairs give no finite point, and coincident intersection points count once.

The conclusion distinguishes configurations that persist for an open dense set
of triangle shapes from additional equilaterals that can occur at a special
scalene triangle or an equilateral input. Each counted equilateral is an unordered set of three points.
-/

namespace OMA.S_mo_428725

abbrev Point := ℝ × ℝ

def shapes : Set Point := {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < Real.pi}

noncomputable def vertex (z : Point) (v : Fin 3) : Point :=
  if v = 0 then (0,0) else if v = 1 then (1,0) else
    (Real.sin z.2 / Real.sin (z.1 + z.2) * Real.cos z.1,
     Real.sin z.2 / Real.sin (z.1 + z.2) * Real.sin z.1)

noncomputable def direction (z : Point) (v : Fin 3) (k : Fin 6) : Point :=
  let m : ℝ := (k.val % 2 + 1 : ℕ)
  let offset : ℝ := (k.val / 2 : ℕ) * Real.pi / 3
  let theta := if v = 0 then m*z.1/3 else if v = 1 then Real.pi-m*z.2/3
    else Real.pi+z.1+m*(Real.pi-z.1-z.2)/3
  (Real.cos (theta+offset), Real.sin (theta+offset))

noncomputable def det (u v : Point) : ℝ := u.1*v.2-u.2*v.1

noncomputable def meet (a u b v : Point) : Option Point :=
  if det u v = 0 then none else
    let t := det (b-a) v / det u v
    some (a.1+t*u.1,a.2+t*u.2)

noncomputable def crossings (z : Point) : Finset Point := by
  classical
  let pairs := (Finset.univ : Finset ((Fin 3 × Fin 6) × (Fin 3 × Fin 6))).filter
    fun p => p.1.1 < p.2.1
  exact (pairs.image fun p => meet (vertex z p.1.1) (direction z p.1.1 p.1.2)
    (vertex z p.2.1) (direction z p.2.1 p.2.2)).eraseNone

noncomputable def sqDist (x y : Point) : ℝ := (x.1-y.1)^2 + (x.2-y.2)^2

noncomputable def numEquilateral (z : Point) : ℕ := by
  classical
  exact (((crossings z).powersetCard 3).filter fun s =>
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → sqDist x y = r).card

theorem main :
    (∃ good : Set Point, IsOpen good ∧ good ⊆ shapes ∧ shapes ⊆ closure good ∧
      ∀ z ∈ good, numEquilateral z = 54) ∧
    numEquilateral (Real.pi/6, Real.pi/3) = 92 ∧
    numEquilateral (Real.pi/3, Real.pi/3) = 188 := by
  sorry

end OMA.S_mo_428725
