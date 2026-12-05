import OMAReductions.R_Erdos385_erdos_385_parts_ii_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos385_erdos_385_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos385_erdos_385_parts_ii_R2.H1
  intro h
  rw [Filter.tendsto_atTop]
  intro M
  filter_upwards [h M] with n hn
  obtain ⟨m, hm, hmn, hle⟩ := hn
  have hbdd : BddAbove {m + m.minFac | (m < n) (_ : m.Composite)} := by
    refine ⟨2 * n + 2, ?_⟩
    intro x hx
    obtain ⟨m', hm', _, rfl⟩ := hx
    have : m'.minFac ≤ m' + 2 := by
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · subst h0
        simp
      · have := Nat.minFac_le h0
        omega
    omega
  have hF : m + m.minFac ≤ Erdos385.F n := by
    unfold Erdos385.F
    apply le_csSup hbdd
    first
      | exact ⟨m, hmn, hm, rfl⟩
      | exact ⟨m, ⟨hmn, hm⟩, rfl⟩
  show M ≤ Erdos385.F n - n
  omega
