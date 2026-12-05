import Mathlib

/-!
# A lattice-point estimate for Gaussian integers in an angular strip

Stanley Yao Xiao, “Counting Gaussian integers with an angle condition”,
MathOverflow 349735 (2020), https://mathoverflow.net/questions/349735 .
The question asks for an estimate of the finite number of pairs `(x,z)` of
Gaussian integers in two dyadic annuli with `|Re (x z^k)| ≤ M`, `k ≥ 2`.
This is a uniform upper bound, not an asymptotic formula. It counts lattice
points themselves; user44143's answer computes a continuous volume instead,
and Xiao notes the issue with lower-dimensional projections. Slicing at fixed
`z` gives the order predicted by Davenport's planar Lipschitz principle
(J. London Math. Soc. 26 (1951), 179–183, doi:10.1112/jlms/s1-26.3.179).
No asymptotic improvement on the fixed-slice principle is claimed. The square box
in `annulus` merely enumerates candidates: each integer coordinate of an
element of norm at most `2T` has absolute value at most `⌊2T⌋`.
Formalization: AndrewG179. Source licensed CC BY-SA 4.0.
-/
namespace OMA.S_mo_349735

noncomputable def annulus (T : ℝ) : Finset GaussianInt := by
  classical
  let B := (⌊2*T⌋₊ : ℤ)
  let I := Finset.Icc (-B) B
  let G := (I ×ˢ I).image (fun p : ℤ × ℤ => (⟨p.1,p.2⟩ : GaussianInt))
  exact G.filter (fun x => T < ‖(x : ℂ)‖ ∧ ‖(x : ℂ)‖ ≤ 2*T)

noncomputable def count (T₁ T₂ M : ℝ) (k : ℕ) : ℕ := by
  classical
  exact ∑ z ∈ annulus T₂, ((annulus T₁).filter
    (fun x : GaussianInt => |((x : ℂ) * (z : ℂ)^k).re| ≤ M)).card

theorem main : ∀ (T₁ T₂ M : ℝ) (k : ℕ), 0 < T₁ → 0 < T₂ →
    0 ≤ M → 2 ≤ k →
    count T₁ T₂ M k ≤ (annulus T₂).card *
      ((2 * ⌊2*T₁⌋₊ + 1) * (⌊2 * Real.sqrt 2 * M / T₂^k⌋₊ + 1)) := by sorry

end OMA.S_mo_349735
