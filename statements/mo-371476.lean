import Mathlib
/-! # Hilbert transform on a Besov space
Source: https://mathoverflow.net/questions/371476

Fourier coefficient model on the circle. We use an inhomogeneous smooth dyadic resolution with the two components of each annulus as separate patches. The constant mode is the low-frequency patch; the nonzero integral frequencies start at radius one. Splitting each annulus into its two components gives an admissible smooth resolution for the usual Besov norm (equivalence of smooth dyadic resolutions). -/
namespace OMA.S_mo_371476

def Cutoff (χ : ℝ → ℝ) : Prop := ContDiff ℝ (⊤ : WithTop ℕ∞) χ ∧ (∀ x, x ≤ 1 → χ x = 1) ∧ (∀ x, 2 ≤ x → χ x = 0) ∧ Antitone χ

noncomputable def block (χ : ℝ → ℝ) (a : ℤ → ℂ) (s : Bool) (j : ℕ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (2^(j+1)), let k : ℤ := if s then (m : ℤ) else -(m : ℤ); ((χ ((m : ℝ) / 2^j) - χ (2*(m : ℝ) / 2^j) : ℝ) : ℂ) * a k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

/-- The Besov norm (with the split dyadic resolution) is at most M. -/
def Bound (χ : ℝ → ℝ) (a : ℤ → ℂ) (M : ℝ) : Prop := ‖a 0‖ ≤ M ∧ ∀ s j x, ‖block χ a s j x‖ ≤ M

/-- Fourier multiplier of the periodic principal value Hilbert transform. -/
noncomputable def H (a : ℤ → ℂ) (k : ℤ) : ℂ := (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) * a k

theorem main : ∀ χ, Cutoff χ → ∃ C : ℝ, 0 < C ∧ ∀ a M, Bound χ a M → Bound χ (H a) (C*M) := by sorry
end OMA.S_mo_371476
