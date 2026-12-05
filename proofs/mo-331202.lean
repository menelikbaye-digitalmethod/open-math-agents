import OMAStatements.S_mo_331202
import Mathlib

open OMA.S_mo_331202
open scoped ComplexConjugate

namespace OMA.P_mo_331202

lemma at_two : MaxRootUnit 2 (1 / 6) (3 / 5) := by
  let w : ℂ := ⟨5 / 6, Real.sqrt 11 / 6⟩
  have hsq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hn : ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (5 / 6 : ℝ) * (5 / 6) + (Real.sqrt 11 / 6) * (Real.sqrt 11 / 6) = 1
    nlinarith
  have hw : ‖w‖ = 1 := by
    have hnon := norm_nonneg w
    nlinarith
  have hadd : w + conj w = (5 / 3 : ℂ) := by
    apply Complex.ext <;> norm_num [w]
  have hmul : w * conj w = 1 := by
    rw [Complex.mul_conj', hw]
    norm_num
  have hf (z : ℂ) : p 2 (1 / 6) (3 / 5) z =
      (z + 1 / 2) * ((z - w) * (z - conj w)) := by
    norm_num [p]
    linear_combination (z + 1 / 2) * (z * hadd - hmul)
  refine ⟨⟨w, by rw [hf]; simp, hw⟩, ?_⟩
  intro z hz
  rw [hf] at hz
  rcases mul_eq_zero.mp hz with hz | hz
  · have h : z = -(1 / 2 : ℂ) := by linear_combination hz
    norm_num [h]
  · rcases mul_eq_zero.mp hz with hz | hz
    · simp [sub_eq_zero.mp hz, hw]
    · simp [sub_eq_zero.mp hz, hw]

lemma no_unit_at_three : ¬ MaxRootUnit 3 (1 / 6) (3 / 7) := by
  rintro ⟨⟨z, hz, hn⟩, _⟩
  have hp : 84 * z ^ 4 - 98 * z ^ 3 + 14 * z ^ 2 + 30 = 0 := by
    norm_num [p] at hz
    linear_combination 84 * hz
  have hpc : 84 * (conj z) ^ 4 - 98 * (conj z) ^ 3 + 14 * (conj z) ^ 2 + 30 = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] using
      congrArg (starRingEnd ℂ) hp
  have hzz : z * conj z = 1 := by
    rw [Complex.mul_conj', hn]
    norm_num
  have hfour : z ^ 4 * (conj z) ^ 4 = 1 := by rw [← mul_pow, hzz, one_pow]
  have hthree : z ^ 4 * (conj z) ^ 3 = z := by
    calc
      _ = z * (z * conj z) ^ 3 := by ring
      _ = _ := by simp [hzz]
  have htwo : z ^ 4 * (conj z) ^ 2 = z ^ 2 := by
    calc
      _ = z ^ 2 * (z * conj z) ^ 2 := by ring
      _ = _ := by simp [hzz]
  have hq' : 84 * (z ^ 4 * (conj z) ^ 4) - 98 * (z ^ 4 * (conj z) ^ 3) +
      14 * (z ^ 4 * (conj z) ^ 2) + 30 * z ^ 4 = 0 := by
    linear_combination z ^ 4 * hpc
  rw [hfour, hthree, htwo] at hq'
  have hfact : (z ^ 2 - 1) * (27 * z ^ 2 - 49 * z + 27) = 0 := by
    linear_combination (hp - hq') / 2
  rcases mul_eq_zero.mp hfact with hunit | hquad
  · have hzfact : (z - 1) * (z + 1) = 0 := by linear_combination hunit
    rcases mul_eq_zero.mp hzfact with heq | heq
    · have h : z = 1 := sub_eq_zero.mp heq
      norm_num [h] at hp
    · have h : z = -1 := by linear_combination heq
      norm_num [h] at hp
  · have h : z = 27 / 49 := by
      linear_combination ((20412 * z ^ 2 + 13230 * z + 7000) * hquad - 6561 * hp) / 14210
    norm_num [h] at hquad

end OMA.P_mo_331202

open OMA.P_mo_331202

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331202.main) := by
  rintro ⟨slope, _, _, h⟩
  have htwo := (h 2 (1 / 6) (3 / 5) (by decide) (by norm_num) (by norm_num)
    (by norm_num)).mp at_two
  have hs : slope (1 / 6) = 2 / 3 := by
    norm_num at htwo
    linarith
  apply no_unit_at_three
  apply (h 3 (1 / 6) (3 / 7) (by decide) (by norm_num) (by norm_num) (by norm_num)).mpr
  rw [hs]
  norm_num
