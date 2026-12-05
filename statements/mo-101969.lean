import Mathlib

/-!
# L^1-convergence of convolution exponential

Source: https://mathoverflow.net/questions/101969 (Marcin Peski, 2012-07-11; CC BY-SA).
Credit: @Toolbloxindex

Under the boundedness, integrability, differential equation, and spectral hypotheses in
the question, is there a solution with no limit in the L^1 norm as time tends to infinity?
Is it possible
that $q^{\tau}$ does not converge in $L^{1}$?

Conventions: Space, time, and Fourier frequency are real. Time runs over the nonnegative
reals, with the pointwise time derivative taken within that half-line and no prescribed
initial value. A natural number `n` indexes real vectors and real square matrices by `Fin n`.
Boundedness means a bounded range for each time slice and for the kernel, using the
finite-dimensional elementwise norms. Kernel integrability is expressed entrywise. All
integrals are Mathlib Bochner integrals for Lebesgue measure. Convolution uses matrix-vector
multiplication with kernel argument `x - u`. The Fourier transform integrates each complexified
entry with the factor `exp(i t x)` and no normalizing factor. The complex matrix spectra encode
eigenvalues, with a single strictly
positive gap for the real parts for the constant matrix and every real frequency.
An L^1 limit is an integrable vector function for which the integral of the norm of the
difference tends to zero along `atTop`.

Not stated here: The Dirac-delta convolution exponential decomposition, the regularity and
L^2 decay of its kernel remainder, the separate L^1 question about that remainder, and the
answer announced in the source comment.
-/

namespace OMA.S_mo_101969

open Filter MeasureTheory
open scoped Matrix.Norms.Elementwise Topology

/-- Matrix-vector convolution on the real line with respect to Lebesgue measure. -/
noncomputable def convolution {n : ℕ} (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (f : ℝ → Fin n → ℝ) (x : ℝ) : Fin n → ℝ :=
  ∫ u, (h (x - u)).mulVec (f u)

/-- The entrywise Fourier transform of the real matrix kernel with phase `exp(i t x)`. -/
noncomputable def fourier {n : ℕ} (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (h x i j : ℂ)

theorem main :
    ∃ (n : ℕ) (q : ℝ → ℝ → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
      (h : ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ τ ∈ Set.Ici (0 : ℝ), ∀ x : ℝ,
        HasDerivWithinAt (fun s => q s x) (A.mulVec (q τ x) + convolution h (q τ) x)
          (Set.Ici 0) τ) ∧
      (∀ τ ∈ Set.Ici (0 : ℝ), Bornology.IsBounded (Set.range (q τ)) ∧ Integrable (q τ)) ∧
      Continuous h ∧ Bornology.IsBounded (Set.range h) ∧
      (∀ i j : Fin n, Integrable (fun x => h x i j)) ∧
      (∃ ε : ℝ, 0 < ε ∧
        (∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), z.re ≤ -ε) ∧
        (∀ t : ℝ, ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ) + fourier h t), z.re ≤ -ε)) ∧
      (¬ ∃ g : ℝ → Fin n → ℝ, Integrable g ∧
        Tendsto (fun τ => ∫ x, ‖q τ x - g x‖) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_101969
