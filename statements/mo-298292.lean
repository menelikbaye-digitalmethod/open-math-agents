import Mathlib
/-! # Semistability of parabolic bundles
https://mathoverflow.net/questions/298292

Coordinate counterexample on the complex projective line. Use the trivial rank two bundle
with three marked affine points 0,1,2. The flag at i is spanned by (1,s i),
with weights 0,w. A line O(-n) mapping into the trivial bundle is a pair of
polynomials of degree at most n (homogenized to degree n). Testing all nonzero
maps, even nonsaturated ones, gives a sufficient stability test; zero fibers are
counted as matches, which only strengthens the test. Positive-degree lines have no maps.

For the ordinary endomorphism sheaf we certify failure by a split-bundle presentation:
a constant invertible change of the four matrix coordinates takes the flag conditions
to independent point ideals on three coordinates. Constant changes extend over infinity,
so the resulting line summands are O, O(-[0]), O(-[1]), O(-[2]). The predicate below
compares the first summand's degree with their mean degree. -/
namespace OMA.S_mo_298292
open Polynomial
abbrev V := Fin 4 → ℂ
noncomputable def matchSet (s : Fin 3 → ℂ) (p q : ℂ[X]) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter (fun i => q.eval (i.val : ℂ) = s i * p.eval (i.val : ℂ))
def StableTest (s : Fin 3 → ℂ) (w : ℚ) := ∀ (n : ℕ) (p q : ℂ[X]), p.natDegree ≤ n → q.natDegree ≤ n → (p ≠ 0 ∨ q ≠ 0) →
  -(n : ℚ) + w * ((matchSet s p q).card : ℚ) < 3*w/2
def Pres (s : ℂ) (a : V) := a 2 + s*a 3 = s*(a 0 + s*a 1)
theorem main : ∃ (s : Fin 3 → ℂ) (w : ℚ), 0 < w ∧ w < 1 ∧ StableTest s w ∧
  ∃ T : V ≃ₗ[ℂ] V, (∀ i : Fin 3, ∀ a, Pres (s i) a ↔ T a i.succ = 0) ∧
    (let degrees : Fin 4 → ℤ := ![0,-1,-1,-1]; (degrees 0 : ℚ) > (∑ i, (degrees i : ℚ))/4) := by sorry
end OMA.S_mo_298292
