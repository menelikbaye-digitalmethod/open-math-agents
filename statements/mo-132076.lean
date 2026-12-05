import Mathlib

/-!
# Uniqueness of classical solution with degenerate boundary

Source: https://mathoverflow.net/questions/132076
Credit: @Aryan-Poonacha

Is there different classical solution in $C^{2,1}(\Omega) \cap C(\bar \Omega)$
other than the trivial one?
Q2, asking for a uniqueness criterion for general coefficients, is omitted. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_132076

theorem main :
    let Ω : Set (ℝ × ℝ) := (Set.Ioo 0 1).prod (Set.Ioo 0 1)
    ∃ u ux uxx ut : ℝ × ℝ → ℝ,
      ContinuousOn u ((Set.Icc 0 1).prod (Set.Icc 0 1)) ∧
      ContinuousOn ux Ω ∧ ContinuousOn uxx Ω ∧ ContinuousOn ut Ω ∧
      (∀ p ∈ Ω,
        HasDerivAt (fun x => u (x, p.2)) (ux p) p.1 ∧
        HasDerivAt (fun x => ux (x, p.2)) (uxx p) p.1 ∧
        HasDerivAt (fun t => u (p.1, t)) (ut p) p.2 ∧
        ut p = (1 / 2 : ℝ) * p.1 ^ 3 * (1 - p.1) * uxx p) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, u (x, 0) = x) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, u (0, t) = 0) ∧
      ∃ p ∈ Ω, u p ≠ p.1 := by
  sorry

end OMA.S_mo_132076
