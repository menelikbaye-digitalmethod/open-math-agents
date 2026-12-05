import Mathlib
/-! # Swapping sums and integration for a kernel in Fourier space
https://mathoverflow.net/questions/212946

Use the difference coordinate `t=q-p` on the periodic domain and normalized Haar integration (so extraction is `fourierCoeff`). -/
namespace OMA.S_mo_212946
open Filter MeasureTheory
open scoped Topology
noncomputable section
abbrev T := AddCircle (2 * Real.pi)
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
def modes (r : ℕ) := ((Finset.Icc (-(r : ℤ)) (r : ℤ)).filter fun m => (r : ℤ) % 2 = m % 2)
def shell (c : ℕ → ℤ → ℂ) (r : ℕ) (t : T) : ℂ := ∑ m ∈ modes r, c r m * fourier m t
abbrev H := MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle : Measure T)
noncomputable def row (c : ℕ → ℤ → ℂ) (r : ℕ) : H := ∑ m ∈ modes r, c r m • fourierLp 2 m
 theorem main : ∀ (c : ℕ → ℤ → ℂ) (a : ℤ → ℂ),
 (∀ r m, m ∉ modes r → c r m = 0) →
 (∀ m, Tendsto (fun N => ∑ r ∈ Finset.range N, c r m) atTop (𝓝 (a m))) →
 Summable (fun m => ‖a m‖ ^ 2) → ∃ k : H,
 Tendsto (fun N => ∑ r ∈ Finset.range N, row c r) atTop (𝓝 k) ∧ ∀ n, fourierCoeff (k : T → ℂ) n = a n := by sorry
end
end OMA.S_mo_212946
