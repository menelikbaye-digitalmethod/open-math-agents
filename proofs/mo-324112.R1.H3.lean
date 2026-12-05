import OMAReductions.R_mo_324112_R1
/-! Exact scalar coordinate minimization by the fundamental theorem of calculus.
Credit: @RGerhardt-Pressmind. -/
open OMA.R_mo_324112_R1 MeasureTheory Filter
theorem OMA.solution : OMA.R_mo_324112_R1.H3 := by
  intro f u a mono cont
  constructor
  · intro eq s
    by_cases h : u ≤ s
    · apply intervalIntegral.integral_nonneg h
      intro x hx; exact sub_nonneg.mpr (eq ▸ mono hx.1)
    · have h' : s≤u := le_of_lt (lt_of_not_ge h)
      rw [intervalIntegral.integral_symm,← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg h'
      intro x hx;have := mono hx.2;linarith
  · intro hm
    let g := fun x => f x-a
    have cg : Continuous g := cont.sub continuous_const
    have hmin : IsLocalMin (fun s => ∫ x in u..s, g x) u :=
      Filter.Eventually.of_forall (fun s => by simpa [g] using hm s)
    have z := hmin.hasDerivAt_eq_zero (cg.integral_hasStrictDerivAt u u).hasDerivAt
    exact sub_eq_zero.mp z
