import Mathlib
/-! # Pairs of J-holomorphic curves
Source: https://mathoverflow.net/questions/324135

A counterexample in standard symplectic real four-space. The planes are the
images of (s,t) ↦ (s,t,0,0) and (s,t) ↦ (s,0,s,t). Their displayed bases
are symplectic; the symplectic volume of their concatenation is positive.
Thus the unique transverse intersection has local intersection number +1.
No compatible complex structure even on the tangent space preserves both.
-/
namespace OMA.S_mo_324135
abbrev V := Fin 4 → ℝ
def omega (x y : V) : ℝ := x 0*y 1-x 1*y 0+x 2*y 3-x 3*y 2
def a : V := ![1,0,0,0]
def f : V := ![0,1,0,0]
def b : V := ![1,0,1,0]
def g : V := ![0,0,0,1]
def A (x : V) : Prop := x 2 = 0 ∧ x 3 = 0
def B (x : V) : Prop := x 0 = x 2 ∧ x 1 = 0
def volume (w x y z : V) : ℝ :=
  omega w x * omega y z - omega w y * omega x z + omega w z * omega x y
def Compatible (J : V →ₗ[ℝ] V) : Prop :=
  (∀ x, J (J x) = -x) ∧
  (∀ x y, omega (J x) (J y) = omega x y) ∧
  (∀ x, x ≠ 0 → 0 < omega x (J x))
theorem main :
  omega a f = 1 ∧ omega b g = 1 ∧
  (∀ x, A x → B x → x = 0) ∧
  (∀ x : V, ∃ s t u v : ℝ, x = s • a + t • f + u • b + v • g) ∧
  volume a f b g > 0 ∧
  ¬ ∃ J : V →ₗ[ℝ] V, Compatible J ∧
    (∀ x, A x → A (J x)) ∧ (∀ x, B x → B (J x)) := by sorry
end OMA.S_mo_324135
