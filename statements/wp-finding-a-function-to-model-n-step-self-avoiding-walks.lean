import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi

open Filter

namespace OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

def step (a : Fin 4) : ℤ × ℤ :=
  match a.val with
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | _ => (0, -1)

def vertex {n : ℕ} (w : Fin n → Fin 4) (j : Fin (n + 1)) : ℤ × ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), step (w i)

noncomputable def walkCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Fin n → Fin 4 => Function.Injective (vertex w)).card

/-- The predicted exponent 11/32 for square-lattice self-avoiding walks. -/
theorem main :
    ∃ μ : ℝ, 1 < μ ∧
      Tendsto (fun n : ℕ => Real.log (walkCount n : ℝ) / (n : ℝ)) atTop (nhds (Real.log μ)) ∧
      Tendsto (fun n : ℕ =>
        (Real.log (walkCount n : ℝ) - (n : ℝ) * Real.log μ) / Real.log (n : ℝ))
        atTop (nhds (11 / 32 : ℝ)) := by
  sorry

end OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks
