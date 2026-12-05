import Mathlib

/-!
# Centroids of nested spherical triangles

Source: https://mathoverflow.net/questions/429458

The norm of the surface-area mean can increase when a spherical triangle is enlarged.
We give explicit triangles in the upper hemisphere of the unit two-sphere. Gnomonic
projection sends their great-circle sides to straight line segments.

A triangle with parameters d,c,h has planar vertices (0,0), (d,0), (dc,dh).
Using barycentric coordinates (1-s,s(1-t),st), its planar area element is
d² h s ds dt. Radial projection of (x,y,1) to the sphere multiplies this by
(1+x²+y²)^(-3/2). The area constant cancels in the normalized centroid.
-/
namespace OMA.S_mo_429458
open MeasureTheory
structure Triangle where
  scale : ℝ
  tipX : ℝ
  tipY : ℝ

noncomputable def liftPoint (x y:ℝ) : Fin 3 → ℝ :=
  fun i => (![x,y,1] : Fin 3 → ℝ) i / Real.sqrt (1+x^2+y^2)

def region (T:Triangle) : Set (Fin 3 → ℝ) :=
  {z | ∃ u v:ℝ, 0≤u ∧ 0≤v ∧ u+v≤1 ∧ z=liftPoint (T.scale*(u+T.tipX*v)) (T.scale*T.tipY*v)}

def square : Set (ℝ×ℝ) := Set.Icc (0,0) (1,1)
noncomputable def avg (f:ℝ×ℝ→ℝ) :=
  ∫ p in square, 2*p.1*f p ∂(volume.prod volume)

def px (c:ℝ) (p:ℝ×ℝ) := p.1*(1+(c-1)*p.2)
def py (h:ℝ) (p:ℝ×ℝ) := p.1*h*p.2
noncomputable def radius (T:Triangle) (p:ℝ×ℝ) :=
  Real.sqrt (1+T.scale^2*(px T.tipX p^2+py T.tipY p^2))

/-- The expected direction under uniform surface area on the spherical triangle. -/
noncomputable def centroid (T:Triangle) : Fin 3→ℝ :=
  let Z := avg fun p => 1/(radius T p)^3
  ![T.scale*(avg fun p => px T.tipX p/(radius T p)^4)/Z,
    T.scale*(avg fun p => py T.tipY p/(radius T p)^4)/Z,
    (avg fun p => 1/(radius T p)^4)/Z]

def normSq (z:Fin 3→ℝ) := z 0^2+z 1^2+z 2^2
noncomputable def inner : Triangle := ⟨1/100,1/10,1/50⟩
noncomputable def outer : Triangle := ⟨1/100,1/2,1/10⟩

theorem main : region inner ⊂ region outer ∧
    (∀ z∈region outer, normSq z=1 ∧ 0<z 2) ∧
    normSq (centroid inner)<normSq (centroid outer) := by
  sorry
end OMA.S_mo_429458
