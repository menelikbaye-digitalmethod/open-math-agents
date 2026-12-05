import Mathlib
/-! # Decomposition of tensor invariant under SO(n)
https://mathoverflow.net/questions/497886

Counterexample on the circle with normalized angular measure: take the real degree zero and one harmonics. The cubic moment is not invariant under even sign changes of its three harmonic labels, a necessary condition for any expression in label-space metric and volume tensors. -/
namespace OMA.S_mo_497886
open Real
noncomputable def h : Fin 3 → ℝ → ℝ := ![fun _ => 1, fun x => √2 * cos x, fun x => √2 * sin x]
noncomputable def avg (f : ℝ → ℝ) : ℝ := (∫ x in 0..2*π, f x) / (2*π)
noncomputable def T (i j k : Fin 3) := avg fun x => h i x * h j x * h k x
theorem main : (∀ i j, avg (fun x => h i x * h j x) = if i = j then 1 else 0) ∧
  (∀ a : ℝ, ∃ D : Matrix (Fin 3) (Fin 3) ℝ, ∀ i x, ∑ j, D i j * h j x = h i (a+x)) ∧
  ¬ (∀ s : Fin 3 → ℝ, (∀ i, s i ^ 2 = 1) → (∏ i, s i) = 1 → ∀ i j k, s i * s j * s k * T i j k = T i j k) := by sorry
end OMA.S_mo_497886
