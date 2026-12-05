import Mathlib

/-! # A complex limit cycle not intersecting the real plane(2)
https://mathoverflow.net/questions/327721

An explicit certificate for the real polynomial field `(x²+1,y)`. The central
solution is entire in complex time and covers the punctured invariant line,
whose missing point is singular. For holonomy we use a disk transversal in
`w=1` parametrized by `chart`. The two derivative equations certify the lifts
of the loop in the second coordinate; their endpoints specify the return map.
-/
namespace OMA.S_mo_327721

noncomputable def chart (u : ℂ) : ℂ := Complex.I * ((1+u)/(1-u))

theorem main :
  let V : ℂ × ℂ → ℂ × ℂ := fun p => (p.1^2+1,p.2)
  let L : Set (ℂ × ℂ) := {p | p.1 = Complex.I ∧ p.2 ≠ 0}
  let c : ℂ := 2 * Real.pi * Complex.I
  (V (Complex.I,0) = 0) ∧
  Set.range (fun s : ℂ => (Complex.I, Complex.exp s)) = L ∧
  (∀ s : ℂ, HasDerivAt (fun _ : ℂ => Complex.I) (V (Complex.I, Complex.exp s)).1 s ∧
    HasDerivAt Complex.exp (V (Complex.I, Complex.exp s)).2 s) ∧
  (∀ p ∈ L, V p ≠ 0 ∧ ¬(p.1.im = 0 ∧ p.2.im = 0)) ∧
  chart 0 = Complex.I ∧ HasDerivAt chart (2*Complex.I) 0 ∧
  ∃ (Z W : ℂ → ℂ → ℂ) (k : ℂ), ‖k‖ < 1 ∧ k ≠ 0 ∧
    ∀ u : ℂ, ‖u‖ < 1 →
      Z u 0 = chart u ∧ W u 0 = 1 ∧ Z u 1 = chart (k*u) ∧ W u 1 = 1 ∧
      (u ≠ 0 → Z u 1 ≠ Z u 0) ∧
      ∀ t : ℝ, t ∈ Set.Icc 0 1 → W u t = Complex.exp (c*t) ∧
        (u = 0 → Z u t = Complex.I) ∧
        HasDerivAt (Z u) (c * (V (Z u t,W u t)).1) (t : ℂ) ∧
        HasDerivAt (W u) (c * (V (Z u t,W u t)).2) (t : ℂ) := by sorry

end OMA.S_mo_327721
