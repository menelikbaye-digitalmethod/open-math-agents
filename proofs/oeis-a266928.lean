import OMAStatements.S_oeis_a266928

open OMA.S_oeis_a266928

private def good (n : ℕ) : Prop := ∀ m : ℕ, n ≠ 2 ^ (2 * m + 1)

private theorem even_step {n : ℕ} (he : n % 2 = 0) (hn : 4 ≤ n) (hg : good n) :
    1 ≤ f n ∧ 4 * f n ≤ n ∧ good (f n) := by
  let p := (n / 2).minFac
  have hp : 2 ≤ p := (Nat.minFac_prime (by omega : n / 2 ≠ 1)).two_le
  have hd : 2 * p ∣ n := by
    have := Nat.mul_dvd_mul_left 2 (Nat.minFac_dvd (n / 2))
    convert this using 1
    omega
  have hstep : f n = n / (2 * p) := by
    simp [f, he, show ¬ n / 2 ≤ 1 by omega, p]
  have hprod : 2 * (p * f n) = n := by
    rw [← Nat.mul_assoc, hstep, Nat.mul_div_cancel' hd]
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hprod; omega
  · nlinarith
  · intro m hm
    have heven : 2 ∣ f n := by rw [hm, pow_succ]; exact dvd_mul_left _ _
    have hh : n / 2 = p * f n := by omega
    have hp2 : p = 2 := (Nat.minFac_eq_two_iff _).mpr (hh ▸ dvd_mul_of_dvd_right heven p)
    apply hg (m + 1)
    rw [← hprod, hp2, hm, show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
    ring

private theorem odd_image_good (n : ℕ) : good (3 * n + 1) := by
  intro m hm
  have hpow : (2 : ℕ) ^ (2 * m + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a266928.main := fun n =>
  Nat.strong_induction_on n fun n ih hn hg => by
    by_cases h1 : n = 1
    · exact ⟨0, h1⟩
    have := hg 0
    norm_num at this
    by_cases he : n % 2 = 0
    · obtain ⟨ha, hb, hc⟩ := even_step he (by omega) hg
      obtain ⟨k, hk⟩ := ih (f n) (by omega) ha hc
      exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩
    · have hodd : f n = 3 * n + 1 := by simp [f, show n % 2 = 1 by omega]
      obtain ⟨ha, hb, hc⟩ := even_step (by omega) (by omega) (hodd ▸ odd_image_good n)
      obtain ⟨k, hk⟩ := ih (f (f n)) (by omega) ha hc
      exact ⟨k + 1 + 1, by simpa only [Function.iterate_succ_apply] using hk⟩
