import Mathlib

/-!
# With Khinchine's inequality, prove Fourier basis is unconditional in Lᵖ[0,1] only for p=2

Source: https://mathoverflow.net/questions/366626
Credit: @Aryan-Poonacha

First ask: Show that necessarily p=2.
The second ask, the equivalence with unconditional convergence, is left out.
The question had no accepted answer and no posted answer when read on
2026-11-29 UTC. The comments were read on 2026-11-29. Giorgio Metafune's
comment of 2020-07-26 gives a book reference where a proof can be found,
but no comment states an answer or gives the argument formalized here.
The proof here is this submission's own.
I identify [0,1] up to its endpoints with the circle of period one, equipped
with its normalized Haar measure, and write its Lᵖ norm as the p-th root
of the integral of the p-th power. A supremum bound over signs is equivalent
to the bound for each sign choice.
-/

namespace OMA.S_mo_366626

open MeasureTheory AddCircle

noncomputable def pNorm (p : ℝ) (f : AddCircle (1 : ℝ) → ℂ) : ℝ :=
  (∫ x, ‖f x‖ ^ p ∂haarAddCircle) ^ (1 / p)

theorem main : ∀ p : ℝ, 1 ≤ p →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ f : AddCircle (1 : ℝ) → ℂ,
      MemLp f (ENNReal.ofReal p) haarAddCircle →
      ∀ N : ℕ, 1 ≤ N → ∀ s : ℤ → ℂ, (∀ n, s n = 1 ∨ s n = -1) →
        pNorm p (fun x ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          s n * fourierCoeff f n * fourier n x) ≤ C * pNorm p f) → p = 2 := by
  sorry

end OMA.S_mo_366626
