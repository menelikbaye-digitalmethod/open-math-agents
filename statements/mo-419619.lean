import Mathlib

/-! # On the convergence of the spectral decomposition of a harmonic function
https://mathoverflow.net/questions/419619

Counterexample to the asserted boundary pairing estimate on the smooth flat
cylinder [0,π] × (ℝ/ℤ), in product coordinates on its periodic cover. The
boundary datum is 1 on the left circle and 0 on the right (harmonic extension
1-x/π). Already k=1 would give a uniform bound on the pairing, since the
fixed smooth datum has fixed Sobolev norm and the claimed exponent is zero.
-/
namespace OMA.S_mo_419619

noncomputable def mode (m : ℕ) (x _y : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin (m * x)

noncomputable def lap (v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t => deriv (fun s => v s y) t) x + deriv (deriv (v x)) y

noncomputable def pairing (v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1, -deriv (fun x => v x y) 0

theorem main :
    (∀ m : ℕ, 0 < m →
      (∀ x y, mode m x (y+1) = mode m x y) ∧
      (∀ y, mode m 0 y = 0 ∧ mode m Real.pi y = 0) ∧
      (∀ x y, -lap (mode m) x y = (m:ℝ)^2 * mode m x y) ∧
      (∫ x in (0:ℝ)..Real.pi, ∫ y in (0:ℝ)..1, (mode m x y)^2) = 1) ∧
    ¬ ∃ C : ℝ, ∀ m : ℕ, 0 < m → |pairing (mode m)| ≤ C := by sorry

end OMA.S_mo_419619
