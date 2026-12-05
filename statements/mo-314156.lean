import Mathlib

/-!
# Trace of the integral operator with kernel min(x,y)

Source: https://mathoverflow.net/questions/314156
Credit: @joaonevess

Question: Let $\pi$ denote a probability measure on $[0,+\infty)$ and let us
assume that $m:=\int_0^\infty x\,\mathrm d\pi(x)<+\infty$.
Let us consider the integral operator $\mathcal L$ on $L_2(\pi)$ defined
by $(\mathcal L f)(x)=\int_0^\infty(x\wedge y)f(y)\,\mathrm d\pi(y)$.
The question asks, of its trace and $m$, Is it actually equal to $m$?

The affirmative answer invokes the diagonal trace formula for continuous
kernels. The proof here specializes to this kernel using indicators of
upper level sets, Fubini, and Parseval.

The half-line is the nonnegative reals. The nonnegative moment is assumed
finite using the extended integral, and its value in the conclusion is the
real integral. The trace is expressed as the convergent diagonal sum in
an arbitrary Hilbert basis of the real $L^2(\pi)$. The diagonal matrix
element $\langle f,\mathcal L f\rangle$ uses precisely the displayed kernel
and the real $L^2$ inner product. There are no numerical data to check.
-/

namespace OMA.S_mo_314156

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable def kernelDiagonal (π : Measure ℝ≥0) (f : Lp ℝ 2 π) : ℝ :=
  ∫ x, f x * (∫ y, min (x : ℝ) (y : ℝ) * f y ∂π) ∂π

theorem main : ∀ (π : Measure ℝ≥0) [IsProbabilityMeasure π],
    (∫⁻ x, (x : ℝ≥0∞) ∂π) < ∞ →
    ∀ (ι : Type) (b : HilbertBasis ι ℝ (Lp ℝ 2 π)),
      HasSum (fun i ↦ kernelDiagonal π (b i)) (∫ x, (x : ℝ) ∂π) := by
  sorry

end OMA.S_mo_314156
