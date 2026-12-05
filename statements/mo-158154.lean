import Mathlib

/-! # Anderson localization for non-i.i.d. potentials
https://mathoverflow.net/questions/158154

Index the edges by their left endpoints. For the resulting discrete Schrödinger
operator, even the pure-point part of universal localization is in question. -/

namespace OMA.S_mo_158154

open MeasureTheory
open scoped NNReal

noncomputable def eigenspan (V : ℤ → ℝ) : Submodule ℂ (lp (fun _ : ℤ => ℂ) 2) :=
  Submodule.span ℂ {u | ∃ E : ℝ, ∀ n : ℤ, u (n + 1) + u (n - 1) + (V n : ℂ) * u n = (E : ℂ) * u n}

theorem main :
    ∀ (p : ℝ≥0) (hp : p ≤ 1) (_ : 0 < p) (_ : p < 1)
      (l : ℕ) (_ : 0 < l) (F : (Fin l → Bool) → ℝ),
      ∀ᵐ ω : ℤ → Bool ∂Measure.infinitePi (fun _ : ℤ => (PMF.bernoulli p hp).toMeasure),
        Dense (eigenspan (fun n => F (fun j => ω (n + (j.val : ℤ)))) : Set (lp (fun _ : ℤ => ℂ) 2)) := by
  sorry

end OMA.S_mo_158154
