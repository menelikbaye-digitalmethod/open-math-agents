import OMAStatements.S_oeis_a257379
import Mathlib
-- Credit: @AkiRA-COM-FP
theorem OMA.solution : type_of% @OMA.S_oeis_a257379.main := by
  intro n hn
  have ht : 0 < n * 2 ^ n := Nat.mul_pos hn (by positivity)
  have h2 : 2 ∣ n * 2 ^ n := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) n
  simp only [mul_assoc]
  generalize n * 2 ^ n = t at *
  have h := (Nat.coprime_self_sub_left ht).2 (Nat.coprime_one_left t)
  obtain ⟨p, hp, hq, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (t - 1) (q := 2 * t) (by omega) ((h.coprime_dvd_right h2).mul_right h)
  obtain ⟨m, hm⟩ := hm.symm.dvd'
  refine ⟨2 * m + 1, odd_two_mul_add_one m, ?_⟩
  convert hq using 1
  have : (2 * m + 1) * t = 2 * t * m + t := by ring
  omega
