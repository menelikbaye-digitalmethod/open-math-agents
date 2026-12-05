import OMAStatements.S_mo_231738
import Mathlib

open Filter OMA.S_mo_231738
open scoped Matrix Topology

section Helpers

private def v : Fin 4 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]
  | 3 => ![1, -1]

private lemma v_injective : Function.Injective v := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals simp [v] at h0 h1 <;> norm_num at h0 h1

private lemma v_ne_zero : ∀ a : Fin 4, v a ≠ 0 := by
  intro a h
  fin_cases a
  · exact absurd (congrFun h 0) (by norm_num [v])
  · exact absurd (congrFun h 1) (by norm_num [v])
  · exact absurd (congrFun h 0) (by norm_num [v])
  · exact absurd (congrFun h 0) (by norm_num [v])

private lemma v_span : Submodule.span ℝ (Set.range v) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = x 0 • v 0 + x 1 • v 1 := by
    ext i
    fin_cases i <;> simp [v]
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ (x 0) (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ (x 1) (Submodule.subset_span ⟨1, rfl⟩))

private lemma v_not_pairwise_orth : ¬ Pairwise (fun a b => v a ⬝ᵥ v b = 0) := by
  intro h
  have h02 : v 0 ⬝ᵥ v 2 = 0 := h (by decide : (0 : Fin 4) ≠ 2)
  norm_num [v, dotProduct, Fin.sum_univ_two] at h02

private lemma step_initial : step v (initial 2) = initial 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [step, initial, v, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;>
    norm_num

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_231738.main := by
  intro h
  obtain ⟨L, _, hL2, _, hLim⟩ :=
    h 2 4 (by norm_num) (by norm_num) v v_injective v_ne_zero v_span v_not_pairwise_orth
  have hiter : ∀ k : ℕ, (step v)^[k] (initial 2) = initial 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, step_initial]
  have hLim' : Tendsto (fun _ : ℕ => initial 2) atTop (𝓝 L) := by
    simpa [hiter] using hLim
  have hEq : L = initial 2 := tendsto_nhds_unique hLim' tendsto_const_nhds
  rw [hEq] at hL2
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hL2
  simp [initial, Matrix.mul_apply, Fin.sum_univ_two] at h00
