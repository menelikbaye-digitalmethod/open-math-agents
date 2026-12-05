import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R2

namespace OMA.W2Zsig

lemma three_pow (k : ℕ) : 2 * (k + 3) ≤ 3 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

lemma size (q e : ℕ) (hq : 3 ≤ q) (he : 3 ≤ e) : (q + 1) * e < q ^ e + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 3 := ⟨e - 3, by omega⟩
  have h1 : 3 ^ (k + 2) ≤ q ^ (k + 2) := Nat.pow_le_pow_left hq _
  have h2 := three_pow k
  have h3 : q * (2 * (k + 3)) ≤ q * q ^ (k + 2) := Nat.mul_le_mul_left q (h2.trans h1)
  have : q ^ (k + 3) = q * q ^ (k + 2) := by ring
  rw [this]
  nlinarith

lemma val_le (q e p : ℕ) (he : Odd e) (hp : p.Prime) (hpq : p ∣ q + 1) :
    padicValNat p (q ^ e + 1) ≤ padicValNat p ((q + 1) * e) := by
  have hfact := Fact.mk hp
  have hpq' : ¬ p ∣ q := fun h => by
    have : p ∣ 1 := (Nat.dvd_add_right h).mp hpq
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have he0 : e ≠ 0 := by rintro rfl; exact Nat.not_odd_zero he
  rw [padicValNat.mul (by omega) he0]
  by_cases hpe : p ∣ e
  · have hpodd : Odd p := hp.odd_of_ne_two (by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr he) (even_iff_two_dvd.mpr hpe))
    have := padicValNat.pow_add_pow (p := p) (x := q) (y := 1) hpodd (by simpa using hpq) hpq' he
    simp only [one_pow] at this
    omega
  · obtain ⟨G, hG⟩ : q + 1 ∣ q ^ e + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow q 1 he
    have hG0 : G ≠ 0 := by rintro rfl; simp at hG
    have hGnd : ¬ p ∣ G := by
      intro hdvd
      have hz : (G : ℤ) * ((q : ℤ) - (-1)) = (q : ℤ) ^ e - (-1) ^ e := by
        have : ((q ^ e + 1 : ℕ) : ℤ) = ((q + 1) * G : ℕ) := by rw [hG]
        push_cast at this
        rw [Odd.neg_one_pow he]
        linear_combination -this
      have hgs := geom_sum₂_mul (q : ℤ) (-1) e
      have hne : ((q : ℤ) - (-1)) ≠ 0 := by omega
      have hGeq : (G : ℤ) = ∑ i ∈ Finset.range e, (q : ℤ) ^ i * (-1) ^ (e - 1 - i) := by
        apply mul_right_cancel₀ hne
        rw [hz, hgs]
      have hnot := not_dvd_geom_sum₂ (p := (p : ℤ)) (x := (q : ℤ)) (y := -1) (n := e)
        (Nat.prime_iff_prime_int.mp hp)
        (by rw [sub_neg_eq_add]; exact_mod_cast hpq)
        (by exact_mod_cast hpq')
        (by exact_mod_cast hpe)
      apply hnot
      rw [← hGeq]
      exact_mod_cast hdvd
    rw [hG, padicValNat.mul (by omega) hG0, padicValNat.eq_zero_of_not_dvd hGnd]
    omega

end OMA.W2Zsig

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R2.H1
  intro q e hq hq2 he he3
  by_contra H
  push_neg at H
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hN0 : q ^ e + 1 ≠ 0 := by positivity
  have hM0 : (q + 1) * e ≠ 0 := by
    have : e ≠ 0 := by omega
    positivity
  have hdvd : q ^ e + 1 ∣ (q + 1) * e := by
    rw [← Nat.factorization_prime_le_iff_dvd hN0 hM0]
    intro p hp
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpN : p ∣ q ^ e + 1
    · exact OMA.W2Zsig.val_le q e p he hp (H p hp hpN)
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Nat.zero_le _
  have h1 := Nat.le_of_dvd (by positivity) hdvd
  have h2 := OMA.W2Zsig.size q e hq3 he3
  omega
