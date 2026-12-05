import OMAStatements.S_mo_457345
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457345.main) := by
  intro h
  obtain ⟨C, hC⟩ := h
  have hreg : OMA.S_mo_457345.RegularFlow (fun p : ℝ × ℝ => p.2) :=
    ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => (0 : ℝ), contDiff_const,
      fun t x => hasDerivAt_const t x⟩
  obtain ⟨G, -, ⟨hbij, -⟩, hlip⟩ := hC ℝ 1 (∅ : Set ℝ) 0 (fun p : ℝ × ℝ => p.2) one_pos hreg
    (by simp)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have hx : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ) := ⟨h0, trivial⟩
  have hy : ((0 : ℝ), (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ) := ⟨h0, trivial⟩
  have he := hlip hx hy
  simp only [mul_zero, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, edist_eq_zero] at he
  have := (hbij 0 h0).1 he
  simp at this
