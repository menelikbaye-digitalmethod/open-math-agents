import Mathlib

/-!
# Hilbert–Pólya conjecture

Source: https://en.wikipedia.org/wiki/Hilbert%E2%80%93P%C3%B3lya_conjecture

"The Hilbert–Pólya conjecture states that the non-trivial zeros of the Riemann
zeta function correspond to eigenvalues of a self-adjoint operator."
Pólya's formulation (per the page): "the imaginary parts t of the zeros
1/2 + it of the Riemann zeta function corresponded to eigenvalues of a
self-adjoint operator."

Faithful encoding (per task spec): there exists a self-adjoint operator H
whose spectrum is exactly {Im ρ : ζ(ρ) = 0, 0 < Re ρ < 1}.

Mathlib audit:
* `riemannZeta` (Mathlib.NumberTheory.LSeries.RiemannZeta),
  `riemannZetaZeros` (Mathlib.NumberTheory.LSeries.ZetaZeros).
* `IsSelfAdjoint` for `E →L[ℂ] E` (Mathlib.Analysis.InnerProductSpace.Adjoint).
* `spectrum` for an algebra element (Mathlib.Algebra.Algebra.Spectrum.Basic).
Encoding: a continuous ℂ-linear operator on a complex inner product space,
self-adjoint (`IsSelfAdjoint`), with `spectrum H` equal (as a set of
complex numbers, via the real embedding) to the prescribed set.
-/

namespace OMA.S_wp_hilbert_polya_conjecture

/-- The non-trivial zeros of the Riemann zeta function: zeros ρ in the
critical strip 0 < Re ρ < 1. -/
def nontrivialZetaZeros : Set ℂ :=
  { ρ | ρ ∈ riemannZetaZeros ∧ 0 < ρ.re ∧ ρ.re < 1 }

/-- The set of imaginary parts of the non-trivial zeta zeros:
{Im ρ : ζ(ρ) = 0, 0 < Re ρ < 1}. -/
def hilbertPolyaSpectrum : Set ℝ :=
  Set.image (fun ρ => ρ.im) nontrivialZetaZeros

/-- A complex Hilbert space `E` carries a self-adjoint operator whose
spectrum is exactly the prescribed set (the imaginary parts of the
non-trivial zeta zeros, embedded in `ℂ`). -/
def HasHilbertPolyaSpectrum (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : Prop :=
  ∃ H : E →L[ℂ] E, IsSelfAdjoint H ∧
    spectrum ℂ H = Set.image (fun t : ℝ => (t : ℂ)) hilbertPolyaSpectrum

/-- Hilbert–Pólya conjecture: there exists a self-adjoint operator whose
spectrum is exactly the set of imaginary parts of the non-trivial zeros of
the Riemann zeta function. -/
theorem main :
    ∃ (E : Type) (iE : NormedAddCommGroup E) (ipE : InnerProductSpace ℂ E)
      (hc : CompleteSpace E), @HasHilbertPolyaSpectrum E iE ipE hc := by
  sorry

end OMA.S_wp_hilbert_polya_conjecture
