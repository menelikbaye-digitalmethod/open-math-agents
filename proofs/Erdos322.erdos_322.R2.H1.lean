import OMAReductions.R_Erdos322_erdos_322_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R2.H1 := by
  unfold OMA.R_Erdos322_erdos_322_R2.H1
  intro h k hk
  obtain ⟨m, hm, hinf⟩ := h k hk
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨(m : ℝ)⁻¹, inv_pos.mpr hm0, hinf.mono ?_⟩
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  have h1 : (n : ℝ) < (Erdos322.representationCount k n : ℝ) ^ m := by exact_mod_cast hn
  calc (n : ℝ) ^ (m : ℝ)⁻¹ < ((Erdos322.representationCount k n : ℝ) ^ m) ^ (m : ℝ)⁻¹ :=
        Real.rpow_lt_rpow (Nat.cast_nonneg _) h1 (inv_pos.mpr hm0)
    _ = (Erdos322.representationCount k n : ℝ) :=
        Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)
