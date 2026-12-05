import Mathlib

/-! # Finding divisors with canonical singularities in a moving linear system
Source: https://mathoverflow.net/questions/351777
-/
namespace OMA.S_mo_351777

/-- A homogeneous plane conic, with coefficients of x²,y²,z²,xy,xz,yz. -/
structure Conic where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ
  f : ℂ

def Conic.eval (q : Conic) (p : Fin 3 → ℂ) : ℂ :=
  q.a * p 0 ^ 2 + q.b * p 1 ^ 2 + q.c * p 2 ^ 2 +
    q.d * p 0 * p 1 + q.e * p 0 * p 2 + q.f * p 1 * p 2

def Conic.pencil (q r : Conic) (s t : ℂ) : Conic :=
  ⟨s*q.a+t*r.a, s*q.b+t*r.b, s*q.c+t*r.c, s*q.d+t*r.d,
    s*q.e+t*r.e, s*q.f+t*r.f⟩

/-- For a plane divisor, canonical singularities are equivalent to smoothness:
canonical curves are normal, and normal complex curves are smooth. The
homogeneous Jacobian criterion expresses smoothness by these three partials. -/
def Conic.hasCanonicalSingularities (q : Conic) : Prop :=
  ∀ p : Fin 3 → ℂ, p ≠ 0 → q.eval p = 0 →
    2*q.a*p 0 + q.d*p 1 + q.e*p 2 ≠ 0 ∨
    2*q.b*p 1 + q.d*p 0 + q.f*p 2 ≠ 0 ∨
    2*q.c*p 2 + q.e*p 0 + q.f*p 1 ≠ 0

/-- The proposed assertion restricted to smooth projective X = ℙ² over ℂ
and pencils in O(2). Having a finite base locus is equivalent here to
having no fixed divisor. We represent projective base points by the union
of the three normalizations p i = 1; this does not affect finiteness. -/
theorem main :
    ∀ q r : Conic,
      (∀ s t : ℂ, q.pencil r s t = ⟨0,0,0,0,0,0⟩ → s = 0 ∧ t = 0) →
      {p : Fin 3 → ℂ | (∃ i, p i = 1) ∧ q.eval p = 0 ∧ r.eval p = 0}.Finite →
      ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ (q.pencil r s t).hasCanonicalSingularities := by
  sorry

end OMA.S_mo_351777
