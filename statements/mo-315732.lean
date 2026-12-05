import Mathlib

/-!
# Expectation of exponential of a function of independent Rademacher variables

Source: https://mathoverflow.net/questions/315732
Credit: @Aryan-Poonacha

But I'm unclear if the above qualitative behavior still holds for n ≫ √d:
do we still get that n² dependence in the exponent? I take this to ask
whether the displayed upper bound with an absolute constant persists when
n(d)/√d tends to infinity. The moment is the uniform average over both
independent sign vectors. The small-n approximation and the separate product
expression in the final note are left out. The question had no accepted
answer on 2026-11-29. The counterexample to the bound for the exponential
expression and its proof are this submission's own.
-/

namespace OMA.S_mo_315732

open Filter MeasureTheory

noncomputable def erf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ u in (0 : ℝ)..x, Real.exp (-(u^2))

noncomputable def deviation {n : ℕ} (d : ℕ) (ε : ℝ) (z : Fin n → Bool) : ℝ :=
  Real.exp (∑ j, erf ((if z j then ε else -ε) / Real.sqrt (d : ℝ))) - 1

noncomputable def moment (n d k : ℕ) (ε : ℝ) : ℝ :=
  (∑ z : Fin n → Bool, ∑ w : Fin n → Bool,
    Real.exp ((k : ℝ) * deviation d ε z * deviation d ε w)) / (4 : ℝ)^n

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ) (k : ℕ), 0 < ε → ε ≤ 1 → 1 ≤ k →
      ∀ n : ℕ → ℕ, (∀ d, 1 ≤ d → 1 ≤ n d ∧ n d ≤ d) →
        Tendsto (fun d : ℕ => (n d : ℝ) / Real.sqrt (d : ℝ)) atTop atTop →
        ∀ᶠ d : ℕ in atTop, moment (n d) d k ε ≤
          Real.exp (C * ε^4 * (k : ℝ)^2 / (d : ℝ)^2 * (n d : ℝ)^2) := by
  sorry

end OMA.S_mo_315732
