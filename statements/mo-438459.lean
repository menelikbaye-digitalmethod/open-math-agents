import Mathlib

/-! # L²-extension of solutions of elliptic equations
https://mathoverflow.net/questions/438459 -/

namespace OMA.S_mo_438459

open MeasureTheory
noncomputable section

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Global (n : ℕ) := Lp ℂ 2 (volume : Measure (Ambient n))
abbrev Local (n : ℕ) (R : ℝ) :=
  Lp ℂ 2 ((volume : Measure (Ambient n)).restrict (Metric.ball 0 R))

noncomputable def restrict {n : ℕ} (R : ℝ) (u : Global n) : Local n R :=
  ((Lp.memLp u).mono_measure Measure.restrict_le_self).toLp u

/-- `H` models the finite-dimensional space of global solutions. The injectivity
hypothesis is the consequence of unique continuation needed here. The test works
on the whole local L² space, in particular on its subspace of local solutions. -/
theorem main :
    ∀ {n : ℕ} (R : ℝ) (H : Submodule ℂ (Global n)) [FiniteDimensional ℂ H],
    Function.Injective (fun u : H => restrict R (u : Global n)) →
    ∀ (m : ℕ) (b : Module.Basis (Fin m) ℂ H) (ψ : Local n R),
      (∃ u : H, restrict R (u : Global n) = ψ) ↔
        (Matrix.gram ℂ (Fin.cons ψ (fun j => restrict R (b j : Global n)))).det = 0 := by
  sorry

end
end OMA.S_mo_438459
