import OMAReductions.R_oeis_a253261_R1
open Nat List

theorem OMA.solution : OMA.R_oeis_a253261_R1.H2 := by
  intro p b d hp hodd hb1 hbp hd1 hall
  have hp2 : 2 ≤ p := hp.two_le
  have hpos : 0 < p ^ 2 := by positivity
  set L := digits b (p ^ 2) with hL
  have hLne : L ≠ [] := digits_ne_nil_iff_ne_zero.2 hpos.ne'
  have hrep : L = replicate L.length d := eq_replicate_iff.2 ⟨rfl, hall⟩
  have hdlt : d < b := digits_lt_base hb1 (hall _ (getLast_mem hLne) ▸ getLast_mem hLne)
  have hd0 : d ≠ 0 := by
    have hne' : digits b (p ^ 2) ≠ [] := digits_ne_nil_iff_ne_zero.2 hpos.ne'
    have h := getLast_digit_ne_zero b hpos.ne'
    rwa [hall _ (getLast_mem hne')] at h
  have hof : ∀ k : ℕ, ofDigits b (replicate k d) = d * ofDigits b (replicate k 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => simp only [replicate_succ, ofDigits_cons, ih]; ring
  have hval : p ^ 2 = d * ofDigits b (replicate L.length 1) := by
    conv_lhs => rw [← ofDigits_digits b (p ^ 2)]
    rw [← hL, hrep, length_replicate, hof]
  have hdvd : d ∣ p ^ 2 := ⟨_, hval⟩
  obtain ⟨i, hi, rfl⟩ := (dvd_prime_pow hp).1 hdvd
  interval_cases i
  · simp at hd1
  · -- d = p, so the repunit equals p
    have hR : ofDigits b (replicate L.length 1) = p := by
      have : p * p = p * ofDigits b (replicate L.length 1) := by rw [← pow_two, hval, pow_one]
      exact (Nat.eq_of_mul_eq_mul_left hp.pos this).symm
    have hk : 1 ≤ L.length := length_pos_iff.2 hLne
    obtain ⟨k, hk'⟩ : ∃ k, L.length = k + 1 := ⟨L.length - 1, by omega⟩
    rw [hk', replicate_succ, ofDigits_cons] at hR
    rcases k with _ | k
    · simp at hR; omega
    · have : 1 ≤ ofDigits b (replicate (k + 1) 1) := by
        rw [replicate_succ, ofDigits_cons]; omega
      have : b ≤ b * Nat.ofDigits b (List.replicate (k + 1) 1) := Nat.le_mul_of_pos_right b this
      simp only [pow_one] at hdlt
      omega
  · omega
