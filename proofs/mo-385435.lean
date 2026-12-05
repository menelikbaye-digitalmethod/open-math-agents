import OMAStatements.S_mo_385435
import Mathlib
open OMA.S_mo_385435

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385435.main) := by
  intro claim
  have k (c : ℝ) (x : Phase) : ham (fun x => c * (x.2 ^ 2 - 1) + 1) x = (c * (2 * x.2), 0) := by simp [ham]
  have D (c : ℝ) (hc : c ≠ 0) : Defines (fun x => c * (x.2 ^ 2 - 1) + 1) (fun _ => -1) (fun _ => 1) :=
    ⟨by fun_prop, fun x => by simp [hc, sub_eq_zero, or_comm], fun x hx h0 => by
      rw [k] at h0; simp [hc] at hx h0; simp [h0] at hx⟩
  have F (c : ℝ) : FlowOf (fun x => c * (x.2 ^ 2 - 1) + 1) (fun t x => (x.1 + t * (c * (2 * x.2)), x.2)) :=
    ⟨fun x => by simp, fun t x => by rw [k]; simpa using ((hasDerivAt_id t).mul_const _).const_add x.1 |>.prodMk (hasDerivAt_const t x.2)⟩
  obtain ⟨σ, hs⟩ := claim _ _ contDiff_const contDiff_const (fun _ => by norm_num) _ _ _ _ (D 1 one_ne_zero) (D (-1) (by norm_num)) (F 1) (F (-1))
  obtain ⟨p, e⟩ := (hs (fun _ => 1) (by simp)).2 1 0
  have := congrArg Prod.fst e; simp at this; linarith [p one_pos]
