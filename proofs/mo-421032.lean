import OMAStatements.S_mo_421032
import Mathlib

open OMA.S_mo_421032 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421032.main) := by
  rintro ⟨s, f, hs, hm, h1, h⟩
  have h0 := h 0
  have hz : OMA.S_mo_421032.zipfMass s 0 = 0 := by simp [OMA.S_mo_421032.zipfMass]
  rw [hz] at h0
  have hmeas : AEMeasurable (fun l : ℝ => ENNReal.ofReal (Real.exp (-l) * l ^ (0:ℕ) / ((Nat.factorial 0 : ℕ) : ℝ)) * f l)
      (MeasureTheory.volume.restrict (Set.Ici 0)) := by
    apply AEMeasurable.mul _ hm
    exact (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
  have hae := (MeasureTheory.lintegral_eq_zero_iff' hmeas).mp h0
  have hf0 : f =ᵐ[MeasureTheory.volume.restrict (Set.Ici 0)] 0 := by
    filter_upwards [hae] with l hl
    rcases mul_eq_zero.mp hl with h | h
    · exfalso
      have hpos : 0 < Real.exp (-l) * l ^ (0:ℕ) / ((Nat.factorial 0 : ℕ) : ℝ) := by
        simpa using Real.exp_pos (-l)
      exact absurd (ENNReal.ofReal_eq_zero.mp h) (not_le.mpr hpos)
    · exact h
  rw [MeasureTheory.lintegral_congr_ae hf0] at h1
  simp at h1
