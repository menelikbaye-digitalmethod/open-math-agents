import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2_H2_R3

theorem aux1052H3 (P : ℕ → Prop) (inst : DecidablePred P) (hP : ∀ p, P p → p % 4 = 3)
    (S : Finset ℕ) (hodd : ∀ p ∈ S, p % 2 = 1) :
    2 ^ ((S.filter P).card + S.card) ∣ ∏ p ∈ S, (1 + p) := by
  have hK : (S.filter P).card + S.card = ∑ p ∈ S, (if P p then 2 else 1) := by
    rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> rfl
  have hE : (2 : ℕ) ^ (∑ p ∈ S, (if P p then 2 else 1)) =
      ∏ p ∈ S, (2 : ℕ) ^ (if P p then 2 else 1) :=
    (Finset.prod_pow_eq_pow_sum S _ 2).symm
  rw [hK, hE]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have h1 := hodd p hp
  show 2 ^ (if P p then 2 else 1) ∣ 1 + p
  split_ifs with h
  · have h2 := hP p h
    show 4 ∣ 1 + p
    omega
  · show 2 ∣ 1 + p
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R2_H2_R3.H3 := by
  intro c a S hc ha hS heq
  have hodd : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    rcases (hS p hp).1.eq_two_or_odd with h2 | h2
    · exfalso
      apply (hS p hp).2
      rw [h2]
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
    · exact h2
  have hcop : ∀ n, Nat.Coprime (2 ^ n) (c * ∏ p ∈ S, p) := by
    intro n
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.coprime_two_left.mpr hc
    · exact Nat.Coprime.prod_right fun p hp =>
        Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (hodd p hp))
  have hB : ∏ p ∈ S, (1 + p) ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    obtain ⟨k, hk⟩ := Dvd.intro_left _ heq
    exact ⟨k, by rw [← hk]; ring⟩
  apply (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp
  apply (hcop _).dvd_of_dvd_mul_right
  exact dvd_trans (aux1052H3 _ _ (fun p h => h) S hodd) hB
