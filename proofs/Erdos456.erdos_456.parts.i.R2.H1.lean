import OMAReductions.R_Erdos456_erdos_456_parts_i_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_i_R2.H1 := fun h => by
  have := fun N => Nat.count_le (fun n ↦ Erdos456.m n < Erdos456.p n) (n := N)
  generalize Nat.count (fun n ↦ Erdos456.m n < Erdos456.p n) = c at *
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => eventually_atTop.2 ⟨1, fun N hN => ?_⟩⟩
  · obtain ⟨M, hM⟩ := exists_nat_gt (1 / (1 - a))
    obtain ⟨K, hK⟩ := h M
    refine eventually_atTop.2 ⟨K + 1, fun N hN => ?_⟩
    rw [div_lt_iff₀ (by linarith)] at hM
    have : (M : ℝ) * N ≤ M * c N + N := by exact_mod_cast hK N (by omega)
    have : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    rw [lt_div_iff₀ this]
    nlinarith
  · have : (c N : ℝ) ≤ N := by exact_mod_cast this N
    have : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    rw [div_lt_iff₀ this]
    nlinarith
