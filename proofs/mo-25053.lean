import OMAStatements.S_mo_25053
import Mathlib

/-! Disproof: a = b = 0 satisfies the hypothesis (a - b = 0 is rational), and then T f = f, so the
iterates T^n f x = f x converge at every x for every f. -/

open MeasureTheory Filter Topology

open OMA.S_mo_25053

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25053.main) := by
  intro h
  obtain ⟨f, -, hf⟩ := h 1 le_rfl 0 0 ⟨0, by simp⟩
  apply hf
  have hT : ∀ g : AddCircle (1 : ℝ) → ℝ, T 0 0 g = g := by
    intro g; funext x; simp only [T, add_zero]; ring
  have hit : ∀ n : ℕ, (T 0 0)^[n] f = f := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hT]
  refine Filter.Eventually.of_forall fun x => ⟨f x, ?_⟩
  simp only [hit]
  exact tendsto_const_nhds
