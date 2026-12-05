import Mathlib

/-!
# Four disk pieces as the faces of a tetrahedron

Source: https://mathoverflow.net/questions/284119
Credit: @strickvl

The four numbers are the planar Lebesgue areas of the regions made by two
uniform independent line directions. Realization uses the cross-product areas
of a nondegenerate Euclidean tetrahedron. The two intersection laws are
uniform planar area and uniform radius. Both probabilities have explicit
integrals, and the second probability is strictly higher.
-/

namespace OMA.S_mo_284119
open Real Set MeasureTheory Matrix
open scoped ENNReal

namespace DiskCDF


noncomputable def cap (v : ℝ) := (v*sqrt (1-v^2)+arcsin v)/2

noncomputable def F (r x : ℝ) := x/2 + r^2*(sin x*cos x)/2 + cap (r*sin x)
end DiskCDF

namespace DiskWedge


def wedge (r x : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1^2+z.2^2 ≤ 1 ∧
    ∃ ρ>0, ∃ u∈Ioo (0:ℝ) x, z = (ρ*cos u-r, ρ*sin u)}

def reflectedWedge (r x : ℝ) : Set (ℝ × ℝ) :=
  (fun z : ℝ × ℝ => (z.1, -z.2)) ⁻¹' wedge r x

def centerRay (r : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 = 0 ∧ -r < p.1 ∧ p.1^2 ≤ 1}

def inwardWedge (r a b : ℝ) : Set (ℝ × ℝ) :=
  (wedge r a ∪ reflectedWedge r b) ∪ centerRay r
end DiskWedge

namespace DiskOtherPieces
open DiskWedge

def disk : Set (ℝ × ℝ) := {p | p.1^2+p.2^2 ≤ 1}

def upperPiece (r a b : ℝ) := wedge r (π-b) \ wedge r a

def lowerPiece (r a b : ℝ) := reflectedWedge r (π-a) \ reflectedWedge r b

def oppositePiece (r a b : ℝ) := disk \ inwardWedge r (π-b) (π-a)
end DiskOtherPieces

namespace TetraAreas


abbrev Point := Fin 3 → ℝ

noncomputable def length (v : Point) : ℝ := Real.sqrt (v ⬝ᵥ v)

noncomputable def faceArea (p q r : Point) : ℝ := length ((q-p) ⨯₃ (r-p)) / 2

def Realizes (a b c d : ℝ) : Prop := ∃ u v w : Point,
  u ⬝ᵥ (v ⨯₃ w) ≠ 0 ∧ faceArea 0 v w = a ∧ faceArea 0 w u = b ∧
    faceArea 0 u v = c ∧ faceArea u v w = d
end TetraAreas

namespace DiskRadialLaw


noncomputable def radius (z : ℝ×ℝ) : ℝ := Real.sqrt (z.1^2+z.2^2)

def disk (r : ℝ) : Set (ℝ×ℝ) := radius ⁻¹' Iic r

noncomputable def areaLaw : Measure (ℝ×ℝ) :=
  (ENNReal.ofReal π)⁻¹ • volume.restrict (disk 1)

noncomputable def rotate (u : Circle) (z : ℝ×ℝ) : ℝ×ℝ :=
  Complex.measurableEquivRealProd (_root_.rotation u (Complex.measurableEquivRealProd.symm z))
end DiskRadialLaw

namespace DiskModel


abbrev Sample := ℝ × ℝ × ℝ

def cube : Set Sample := Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1)
end DiskModel

namespace DiskAnswer
open DiskModel DiskOtherPieces DiskWedge DiskCDF TetraAreas

def realizesCut (r a b : ℝ) : Prop :=
  Realizes (volume.real (inwardWedge r a b)) (volume.real (upperPiece r a b))
    (volume.real (lowerPiece r a b)) (volume.real (oppositePiece r a b))

def physicalEvent (f : ℝ → ℝ) : Set Sample :=
  {z | z∈cube ∧ z.2.1≠z.2.2 ∧ realizesCut (f z.1) (π*(1-max z.2.1 z.2.2)) (π*min z.2.1 z.2.2)}

noncomputable def chance (f : ℝ → ℝ) := volume.real (physicalEvent f)

noncomputable def integralValue (f : ℝ → ℝ) : ℝ := 2 *
  ∫ u in Ioo (0:ℝ) 1, ∫ x in Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1,
    if F (f u) (π*x) + F (f u) (π*y) < π/2 then (1:ℝ) else 0
end DiskAnswer

open DiskAnswer

theorem main :
    (∀ a b c d : ℝ, TetraAreas.Realizes a b c d ↔
      0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a<b+c+d ∧ b<a+c+d ∧ c<a+b+d ∧ d<a+b+c) ∧
    (∀ r a b : ℝ, 0 ≤ r → r < 1 → 0 < a → 0 < b → a+b < π →
      (realizesCut r a b ↔ DiskCDF.F r a + DiskCDF.F r b < π/2)) ∧
    (Measure.map DiskRadialLaw.radius DiskRadialLaw.areaLaw =
      Measure.map Real.sqrt (volume.restrict (Ioo (0:ℝ) 1))) ∧
    (∀ (shift : ℝ×ℝ → UnitAddCircle), Measurable shift →
      let U := (volume : Measure ℝ).restrict (Ioo 0 1)
      MeasurePreserving (fun z : (ℝ×ℝ) × ℝ × ℝ =>
        (DiskRadialLaw.radius z.1,shift z.1+(z.2.1 : UnitAddCircle),shift z.1+(z.2.2 : UnitAddCircle)))
        (DiskRadialLaw.areaLaw.prod (U.prod U)) ((Measure.map Real.sqrt U).prod (volume.prod volume))) ∧
    chance sqrt = integralValue sqrt ∧ chance id = integralValue id ∧ chance sqrt < chance id := by
  sorry

end OMA.S_mo_284119
