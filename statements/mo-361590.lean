import Mathlib

/-!
# Minimum enclosing semicircles, circular segments and circular sectors

Source: https://mathoverflow.net/questions/361590, R. Nandakumar.
Credit: @strickvl

The orientation is a unit axis. The aperture is 16 atan(t), with a polynomial
constraint giving exactly the interval from zero through a full turn. A full
disk has its ordinary perimeter. Area, perimeter and containment refer to the
actual shape. The polynomial certificate has a feasible witness and relative
precision 2^(-bits). The semidisk center may be chosen on the hull boundary.
-/

namespace OMA.S_mo_361590

namespace SemidiskOpt
open Set Metric Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Oriented (S : Set E) (c : E) : Prop :=
  ∃ u : E, u ≠ 0 ∧ ∀ x∈S, ⟪u,x-c⟫_ℝ ≤ 0

def Encloses (S : Set E) (c : E) (r : ℝ) : Prop :=
  Oriented S c ∧ ∀ x∈S, dist c x ≤ r

noncomputable def radius (S : Finset E) (hne : S.Nonempty) (c : E) : ℝ := S.sup' hne (dist c)
end SemidiskOpt

namespace ApertureBounds
open Finset

noncomputable def angle (t : ℝ) : ℝ := 16 * Real.arctan t

noncomputable def error (k : ℕ) : ℝ := 16 * (1/16:ℝ)^k

inductive ShapeCost
  | sectorArea | sectorPerimeter | segmentArea | segmentPerimeter
  deriving DecidableEq

noncomputable def shapeFactor (s : ShapeCost) (t a : ℝ) : ℝ := match s with
  | .sectorArea => a
  | .sectorPerimeter => 2+a
  | .segmentArea => a-Real.sin (angle t)
  | .segmentPerimeter => a+2*Real.sin (angle t/2)

noncomputable def upperPolynomial (k : ℕ) : Polynomial ℚ :=
  ∑ i ∈ range (2*k+1), Polynomial.monomial (2*i+1) (16*(-1:ℚ)^i/((2*i+1:ℕ):ℚ))
end ApertureBounds

namespace ApertureEncoding
open Real Polynomial

noncomputable def numerators : ℕ → Polynomial ℤ × Polynomial ℤ
  | 0 => (1, 0)
  | k + 1 =>
    let (c, s) := numerators k
    (c * (1 - X ^ 2) - s * (X + X), s * (1 - X ^ 2) + c * (X + X))

noncomputable def peval (t : ℝ) (p : Polynomial ℤ) : ℝ := aeval t p

def sectorTest (z q D : ℝ) : Prop :=
  (0 ≤ q ∧ 0 ≤ z ∧ q^2*D ≤ z^2) ∨ (q ≤ 0 ∧ (0 ≤ z ∨ z^2 ≤ q^2*D))
end ApertureEncoding

namespace Containers
open ApertureBounds

abbrev Point := ℝ × ℝ

structure Pose where
  center : Point
  axis : Point
  radius : ℝ
  t : ℝ

def axial (p : Pose) (x : Point) : ℝ :=
  p.axis.1*(x.1-p.center.1)+p.axis.2*(x.2-p.center.2)

def transverse (p : Pose) (x : Point) : ℝ :=
  -p.axis.2*(x.1-p.center.1)+p.axis.1*(x.2-p.center.2)

def normSq (p : Pose) (x : Point) : ℝ := (axial p x)^2+(transverse p x)^2

def isSegment : ShapeCost → Bool
  | .segmentArea | .segmentPerimeter => true
  | _ => false

def isArea : ShapeCost → Bool
  | .segmentArea | .sectorArea => true
  | _ => false

def regularPose (p : Pose) : Prop := 0≤p.radius ∧ p.axis.1^2+p.axis.2^2=1 ∧
  0≤p.t ∧ p.t^2+2*p.t≤1

def contains (s : ShapeCost) (p : Pose) (x : Point) : Prop :=
  normSq p x ≤ p.radius^2 ∧
    (if isSegment s then p.radius else Real.sqrt (normSq p x)) *
      Real.cos (angle p.t/2) ≤ axial p x

def feasible (s : ShapeCost) (S : Finset Point) (p : Pose) : Prop :=
  regularPose p ∧ ∀ x∈S, contains s p x

noncomputable def scale (s : ShapeCost) (p : Pose) : ℝ :=
  if isArea s then p.radius^2 / 2 else p.radius

noncomputable def cost (s : ShapeCost) (p : Pose) : ℝ :=
  scale s p * shapeFactor s p.t (angle p.t)
end Containers

namespace Containers


def detAt (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def noncollinear (S : Finset Point) : Prop :=
  ∃ a∈S, ∃ b∈S, ∃ c∈S, detAt a b c ≠ 0
end Containers

namespace Containers
open ApertureBounds ApertureEncoding
noncomputable section

def allowed (s a : ShapeCost) (p : Pose) : Prop :=
  a=s ∨ (s=.sectorPerimeter ∧ a=.segmentPerimeter ∧ p.t^2+2*p.t=1)

def polyContains (s : ShapeCost) (p : Pose) (x : Point) : Prop :=
  normSq p x ≤ p.radius^2 ∧
  if isSegment s then p.radius * peval p.t (numerators 4).1 ≤ axial p x * (1+p.t^2)^4
  else sectorTest (axial p x*(1+p.t^2)^4) (peval p.t (numerators 4).1) (normSq p x)

def polyFeasible (s a : ShapeCost) (S : Finset Point) (p : Pose) : Prop :=
  allowed s a p ∧ regularPose p ∧ ∀ x∈S, polyContains a p x

def polyValue (k : ℕ) (s : ShapeCost) (p : Pose) : ℝ :=
  let t := p.t
  let A := (upperPolynomial k).eval₂ (algebraMap ℚ ℝ) t
  scale s p * (match s with
    | .sectorArea => A
    | .sectorPerimeter => 2 + A
    | .segmentArea => A - peval t (numerators 8).2/(1+t^2)^8
    | .segmentPerimeter => A + 2*(peval t (numerators 4).2/(1+t^2)^4))

def certificate (s : ShapeCost) (S : Finset Point) (bits : ℕ) (a : ShapeCost) (p : Pose) : Prop :=
  polyFeasible s a S p ∧ ∀ a' p', polyFeasible s a' S p' →
    polyValue (bits+2) a p ≤ (1+error (bits+2))*polyValue (bits+2) a' p'
end
end Containers

open SemidiskOpt Containers ApertureBounds

theorem main :
    (∀ (S : Finset Plane) (hS : S.Nonempty), ∃ b ∈ frontier (convexHull ℝ (S : Set Plane)),
      Encloses (S : Set Plane) b (radius S hS b) ∧
      ∀ (c : Plane) (r : ℝ), Encloses (S : Set Plane) c r → radius S hS b ≤ r) ∧
    (∀ (S : Finset Plane), S.Nonempty → ∀ c : Plane,
      Oriented (S : Set Plane) c ↔ c ∉ interior (convexHull ℝ (S : Set Plane))) ∧
    (∀ (s : ShapeCost) (S : Finset Point), noncollinear S →
      ∃ a p, (allowed s a p ∧ feasible a S p) ∧ ∀ a' q,
        allowed s a' q → feasible a' S q → cost a p ≤ cost a' q) ∧
    (∀ k (s : ShapeCost) (S : Finset Point), noncollinear S →
      ∃ a p, polyFeasible s a S p ∧ ∀ a' q, polyFeasible s a' S q →
        polyValue k a p ≤ polyValue k a' q) ∧
    (∀ (s : ShapeCost) (S : Finset Point), noncollinear S → ∀ bits : ℕ,
      (∃ a p, certificate s S bits a p) ∧
      ∀ a p, certificate s S bits a p → allowed s a p ∧ feasible a S p ∧
        ∀ a' p', allowed s a' p' → feasible a' S p' →
          cost a p ≤ (1+(1/2:ℝ)^bits)*cost a' p') ∧
    (∀ k, (upperPolynomial k).natDegree ≤ 4*k+1) := by
  sorry

end OMA.S_mo_361590
