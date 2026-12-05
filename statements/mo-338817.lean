import Mathlib

namespace OMA.S_mo_338817

open MeasureTheory Set

noncomputable def weight (a p y : ℝ) : ℝ := Real.exp (-a*y^2) * (1+y^2)^(-p)

noncomputable def scaledU (s v a : ℝ) : ℝ :=
  2 * ∫ y in Ioi (0 : ℝ), y^(2*s-1) * Real.exp (-a*y^2) * (1+y^2)^(v-s-1)

noncomputable def coefficient (a p : ℝ) (k : ℕ) : ℝ :=
  let s : ℝ := (k+1)/2
  ((1 + (-1 : ℝ)^k)/2) * scaledU s (s+1-p) a

noncomputable def terms (a p b : ℝ) (r n : ℕ) : ℝ :=
  b^n / n.factorial * coefficient a p (r+n)

theorem main : ∀ (x m τ σ ν : ℝ), 0 < τ → 0 < σ → 0 < ν →
    let s := Real.sqrt ν * σ
    let a := s^2 / (2*τ^2)
    let p := (ν+1)/2
    let b := s*(m-x)/τ^2
    let posterior := fun y => weight a p y * Real.exp (b*y)
    0 < ∫ y, posterior y ∧
    Summable (terms a p b 0) ∧ Summable (terms a p b 1) ∧
    x + s * ((∫ y, y * posterior y) / ∫ y, posterior y) =
    x + s * ((∑' n, terms a p b 1 n) / ∑' n, terms a p b 0 n) := by
  sorry

end OMA.S_mo_338817
