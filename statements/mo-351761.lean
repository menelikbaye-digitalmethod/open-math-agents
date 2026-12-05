import Mathlib

/-!
# Four-point lower comparison on a positively curved model sphere
Source: https://mathoverflow.net/questions/351761
Credit: @RGerhardt-Pressmind

Normalize distances by multiplying by sqrt κ. With base endpoints (1,0,0), (c,s,0),
s>0, the first two coordinates of each comparison vertex are u=cos(a) and
v=(cos(b)-c*u)/s. Only its last coordinate is undetermined. The source's minimum
runs over both signs for each comparison vertex. Round spheres with curvature
at least κ are standard examples of CBB(κ) spaces.
-/
namespace OMA.S_mo_351761
open Real
noncomputable section

abbrev V := Fin 3 → ℝ
def dot (p q : V) := p 0*q 0 + p 1*q 1 + p 2*q 2
def sphere (p : V) : Prop := dot p p = 1
def separation (r : ℝ) (p q : V) := r * arccos (dot p q)
def height (u v : ℝ) := sqrt (1-u^2-v^2)
def maximumDot (u v U V' : ℝ) := u*U + v*V' + height u v * height U V'

def comparisons (c s a b A B : ℝ) : Set ℝ :=
  {d | ∃ p q : V, sphere p ∧ sphere q ∧ p 0 = a ∧ c*p 0+s*p 1 = b ∧
    q 0 = A ∧ c*q 0+s*q 1 = B ∧ d = arccos (dot p q)}

/-- Unit vectors for the radius-one-half sphere: pole, and three points on one great
circle at longitudes 0, π/3, 2π/3. Their CBB(1) comparisons belong to the unit sphere. -/
def pole : V := ![0,0,1]
def first : V := ![1,0,0]
def middle : V := ![1/2,sqrt 3/2,0]
def last : V := ![-1/2,sqrt 3/2,0]

theorem main :
    (∀ c s a b A B δ : ℝ, c^2+s^2=1 → 0<s → 0≤δ →
      let v := (b-c*a)/s
      let w := (B-c*A)/s
      a^2+v^2≤1 → A^2+w^2≤1 →
      let m := maximumDot a v A w
      IsLeast (comparisons c s a b A B) (arccos m) ∧
        (arccos m ≤ δ ↔ π ≤ δ ∨ cos δ ≤ m)) ∧
    (∀ α β : ℝ, 0≤α → α≤π → 0≤β → β≤π →
      arccos (cos α*cos β + sin α*sin β) = |α-β|) ∧
    (sphere pole ∧ sphere first ∧ sphere middle ∧ sphere last ∧
      separation (1/2) pole first = π/4 ∧ separation (1/2) pole middle = π/4 ∧
      separation (1/2) pole last = π/4 ∧ separation (1/2) first middle = π/6 ∧
      separation (1/2) first last = π/3 ∧ separation (1/2) middle last = π/6 ∧
      ∃ δmin : ℝ, IsLeast (comparisons (cos (π/4)) (sin (π/4))
        (cos (π/4)) (cos (π/6)) (cos (π/4)) (cos (π/3))) δmin ∧
        separation (1/2) middle last < δmin) := by
  sorry
end
end OMA.S_mo_351761
