import Mathlib

/-! Reconstruction of a finite polyhedral convex response on the full plane.
Source: Ben, https://mathoverflow.net/questions/37266. Credit @thomasharvey94. -/

noncomputable section
namespace OMA.S_mo_37266
abbrev Pt := ℝ × ℝ
structure Plane where
  a : ℝ
  b : ℝ
  c : ℝ

def val (p : Plane) (x : Pt) : ℝ := p.a*x.1 + p.b*x.2 + p.c
def mix (x y : Pt) (t : ℝ) : Pt :=
  ((1-t)*x.1+t*y.1,(1-t)*x.2+t*y.2)

def skeleton (s : Finset Plane) (x : Pt) : Prop :=
  x.1 = 0 ∨ x.2 = 0 ∨ ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ val p x = val q x

def represented (f : Pt → ℝ) (s : Finset Plane) (x : Pt) : Prop :=
  ∃ p ∈ s, f x = val p x

def hasSupport (f : Pt → ℝ) : Prop :=
  ∀ x, ∃ p : Plane, val p x = f x ∧ ∀ y, val p y ≤ f y

def sx (x : Pt) (h : ℝ) : Pt := (x.1+h,x.2)
def sy (x : Pt) (k : ℝ) : Pt := (x.1,x.2+k)
def touches (f : Pt → ℝ) (p : Plane) (x : Pt) : Prop :=
  val p x=f x ∧ ∀ y, val p y ≤ f y
def flatX (f : Pt → ℝ) (x : Pt) (h : ℝ) : Prop :=
  2*f (sx x h)=f x+f (sx x (2*h))
def flatY (f : Pt → ℝ) (z : Pt) (k : ℝ) : Prop :=
  2*f (sy z k)=f z+f (sy z (2*k))


/-! A complete-line oracle for a finite convex piecewise-affine surface allows a candidate
maximum of affine lower planes to be certified over the entire unbounded plane. Test both axes
and the equality lines of candidate planes. On each line check the union of both functions'
breakpoints and one witness on each unbounded tail (two samples if there are no knots).
The second conclusion supports finding a genuine new facet after any failed test. Take a
positive horizontal step and then a positive vertical step, each before the next break and
at the midpoint of a segment with affine restriction. Every oracle subgradient at the final
point gives the same supporting plane and that plane touches at the initial point.
Iterate from the origin, then from a failed test. Each failure adds a distinct facet.
Source: Ben, MathOverflow question 37266, licensed CC BY-SA. -/
theorem main :
    (∀ (f : Pt → ℝ) (s : Finset Plane) (_ : s.Nonempty) (_ : hasSupport f)
      (_ : ∀ p ∈ s, ∀ x, val p x ≤ f x)
      (_ : ∀ x, skeleton s x → represented f s x), ∀ x, represented f s x) ∧
    (∀ (f : Pt → ℝ) (x : Pt) (h k : ℝ) (_ : 0<h) (_ : 0<k)
      (_ : flatX f x h) (_ : flatY f (sx x h) k)
      (p : Plane) (_ : touches f p (sy (sx x h) k)),
      touches f p x ∧ ∀ q, touches f q (sy (sx x h) k) → p=q) := by
  sorry

end OMA.S_mo_37266
