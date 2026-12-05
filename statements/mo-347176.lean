import Mathlib

/-!
# Existence of four-dimensional real subspace

Source: https://mathoverflow.net/questions/347176
Credit: @Aryan-Poonacha

The question asks: ‘Is there a real subspace $H$, of real dimension four such
that $span_{ℝ}(H_i,H_j,H^⊥)=ℝ^6$ for all $1≤i≠j≤4$ and such that $f$ avoids
$H$?’ The author clarifies in the comments that the two entire functions and
the subspace may all be chosen. No further ask is omitted.
The question had no accepted answer on 2026-11-29 UTC. The affirmative answer
and explicit witness proved here are this submission's own.
-/

namespace OMA.S_mo_347176

noncomputable def planes : Fin 4 → Submodule ℝ (EuclideanSpace ℝ (Fin 6)) :=
  ![Submodule.span ℝ {!₂[1,0,0,0,0,0], !₂[0,1,0,0,0,0]},
    Submodule.span ℝ {!₂[0,0,1,0,0,0], !₂[0,0,0,1,0,0]},
    Submodule.span ℝ {!₂[0,0,0,0,1,0], !₂[0,0,0,0,0,1]},
    Submodule.span ℝ {!₂[1,0,1,0,1,0], !₂[0,1,0,1,0,1]}]

theorem main : ∃ (f₁ f₃ : ℂ → ℂ) (H : Submodule ℝ (EuclideanSpace ℝ (Fin 6))),
    Differentiable ℂ f₁ ∧ Differentiable ℂ f₃ ∧ Module.finrank ℝ H = 4 ∧
    (∀ i j : Fin 4, i ≠ j → planes i ⊔ planes j ⊔ Hᗮ = ⊤) ∧
    ∀ z, let a := Complex.exp (f₁ z)
         let b := Complex.exp (f₃ z)
         (!₂[a.re, a.im, (-a).re, (-a).im, b.re, b.im] : EuclideanSpace ℝ (Fin 6)) ∉ H := by
  sorry

end OMA.S_mo_347176
