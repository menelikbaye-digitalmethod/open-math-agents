import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Real.Sqrt

/-!
# Area common to the three focal ellipses of a triangle

Source: https://mathoverflow.net/questions/359735, Manfred Weis (CC BY-SA).
Formalization: @davidNbreslauer.

For side lengths a=BC, b=CA, c=AB place A at the origin, B at (c,0), and
C above the horizontal axis. This covers every nondegenerate triangle up to
Euclidean isometry. The three filled ellipses use the three different focal
pairs, as specified in words in the source. The formula is a one-dimensional
quadrature in side lengths with an explicit algebraic integrand.
-/

namespace OMA.S_mo_359735
open MeasureTheory Set
noncomputable section

abbrev Pt := ℝ × ℝ

/-- Center, displacement from first to second focus, and focal sum on the boundary. -/
structure Oval where
  mx : ℝ
  my : ℝ
  hx : ℝ
  hy : ℝ
  major : ℝ

def oval (P Q : Pt) (L : ℝ) : Oval :=
  ⟨(P.1+Q.1)/2, (P.2+Q.2)/2, Q.1-P.1, Q.2-P.2, L⟩

/-- Both distances are measured from the actual foci, at center ± displacement/2. -/
def filled (e : Oval) (p : Pt) : Prop :=
  Real.sqrt ((p.1-e.mx+e.hx/2)^2 + (p.2-e.my+e.hy/2)^2) +
  Real.sqrt ((p.1-e.mx-e.hx/2)^2 + (p.2-e.my-e.hy/2)^2) ≤ e.major

def common (e f g : Oval) : Set Pt := {p | filled e p ∧ filled f p ∧ filled g p}

def apexX (a b c : ℝ) := (b^2+c^2-a^2)/(2*c)
def apexY (a b c : ℝ) := Real.sqrt (b^2-(apexX a b c)^2)

def abOval (a b c : ℝ) := oval (0,0) (c,0) (a+b)
def bcOval (a b c : ℝ) := oval (c,0) (apexX a b c, apexY a b c) (b+c)
def caOval (a b c : ℝ) := oval (apexX a b c, apexY a b c) (0,0) (c+a)

/-- Endpoints of a vertical section. A negative discriminant is encoded by a reversed interval. -/
def bounds (e : Oval) (x : ℝ) : ℝ × ℝ :=
  let X := x-e.mx
  let A := e.major^2-e.hy^2
  let K := e.major^2-e.hx^2-e.hy^2
  let D := e.major^2*K*(A/4-X^2)
  if D < 0 then (1,0) else
    (e.my+(e.hx*e.hy*X-Real.sqrt D)/A, e.my+(e.hx*e.hy*X+Real.sqrt D)/A)

def width (e f g : Oval) (x : ℝ) : ENNReal :=
  let E := bounds e x
  let F := bounds f x
  let G := bounds g x
  ENNReal.ofReal (min E.2 (min F.2 G.2) - max E.1 (max F.1 G.1))

def areaFromSides (a b c : ℝ) : ENNReal :=
  ∫⁻ x : ℝ, width (abOval a b c) (bcOval a b c) (caOval a b c) x

end
end OMA.S_mo_359735

namespace OMA.S_mo_359735
open MeasureTheory
/-- The area of the intersection of the three filled ellipses is given by the
side-length quadrature, for all positive side lengths obeying the strict triangle inequalities. -/
theorem main :
    ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → c < a+b → a < b+c → b < c+a →
    volume (common (abOval a b c) (bcOval a b c) (caOval a b c)) = areaFromSides a b c := by
  sorry
end OMA.S_mo_359735
