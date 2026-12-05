import Mathlib

/-! # How linearly independent are orthonormal wavelet systems (Daubechies wavelets)?
https://mathoverflow.net/questions/478801 -/

open scoped BigOperators
namespace OMA.S_mo_478801

/-- Pairing the normalized Haar atom at scale `j`, translation `k`, with a test. -/
noncomputable def haar (j : ℕ) (k : ℤ) (g : ℝ → ℝ) : ℝ :=
  let r : ℝ := (1 / 2) ^ j
  Real.sqrt ((2 : ℝ) ^ j) *
    ((∫ x in (k : ℝ) * r..((k : ℝ) + 1 / 2) * r, g x) -
     (∫ x in ((k : ℝ) + 1 / 2) * r..((k : ℝ) + 1) * r, g x))

/-- Weak tempered-distribution convergence of the scale partial sums of the
inhomogeneous Haar expansion (Daubechies db1), with finite translation support
at each scale. The scale-zero father functions are the unit interval indicators. -/
theorem main : ∀ (a : ℤ →₀ ℝ) (c : ℕ → ℤ →₀ ℝ),
    (∀ g : SchwartzMap ℝ ℝ,
      Filter.Tendsto (fun n : ℕ =>
        (a.sum fun k b => b * (∫ x in (k : ℝ)..(k : ℝ) + 1, g x)) +
        ∑ j ∈ Finset.range n, (c j).sum (fun k b => b * haar j k g))
        Filter.atTop (nhds 0)) → a = 0 ∧ c = 0 := by sorry

end OMA.S_mo_478801
