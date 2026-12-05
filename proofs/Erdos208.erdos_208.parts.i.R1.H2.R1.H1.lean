import OMAReductions.R_Erdos208_erdos_208_parts_i_R1_H2_R1

namespace A7E208

lemma sqfree_of (y : ℕ) (hy : 0 < y) (h : ∀ p : ℕ, p.Prime → p * p ≤ y → ¬ p * p ∣ y) :
    Squarefree y := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  exact h p hp (Nat.le_of_dvd hy hdvd) hdvd

theorem step : OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1.H1 := by
  intro hH k hk
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have : k = 1 := by omega
    subst this
    refine ⟨1, fun x hx => ?_⟩
    obtain ⟨p, hp, hxp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
    exact ⟨p, hxp, hp.squarefree, by rw [pow_one]; omega⟩
  · obtain ⟨M, hM⟩ := hH k hk2
    refine ⟨(2 * max M 2) ^ k, fun x hx => ?_⟩
    have hk0 : k ≠ 0 := by omega
    have hself : ∀ a : ℕ, a ≤ a ^ k := fun a => Nat.le_self_pow hk0 a
    have hM'x : max M 2 ≤ x := by
      have := hself (2 * max M 2)
      omega
    have hmP : (2 * Nat.findGreatest (fun m => (2 * m) ^ k ≤ x) x) ^ k ≤ x :=
      Nat.findGreatest_spec (P := fun m => (2 * m) ^ k ≤ x) hM'x hx
    have hMm : max M 2 ≤ Nat.findGreatest (fun m => (2 * m) ^ k ≤ x) x :=
      Nat.le_findGreatest (P := fun m => (2 * m) ^ k ≤ x) hM'x hx
    have hm1 : x < (2 * (Nat.findGreatest (fun m => (2 * m) ^ k ≤ x) x + 1)) ^ k := by
      by_contra h
      push Not at h
      have hle : Nat.findGreatest (fun m => (2 * m) ^ k ≤ x) x + 1 ≤ x := by
        have := hself (2 * (Nat.findGreatest (fun m => (2 * m) ^ k ≤ x) x + 1))
        omega
      exact Nat.findGreatest_is_greatest (P := fun m => (2 * m) ^ k ≤ x)
        (Nat.lt_succ_self _) hle h
    generalize Nat.findGreatest (fun m => (2 * m) ^ k ≤ x) x = m at hmP hMm hm1
    have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hMm
    have hmpos : 0 < m := by omega
    obtain ⟨t, htm1, htm2⟩ : ∃ t, x ≤ m * t ∧ m * t + 1 ≤ x + m := by
      obtain ⟨z, hz⟩ : ∃ z, z = x + m - 1 := ⟨_, rfl⟩
      have hdm := Nat.div_add_mod z m
      have hmod : z % m < m := Nat.mod_lt _ hmpos
      exact ⟨z / m, by omega, by omega⟩
    have hpowk : m ^ (k - 1) * m = m ^ k := by
      rw [← pow_succ]
      congr 1
      omega
    have hmk : m ^ k ≤ x := by
      have : m ^ k ≤ (2 * m) ^ k := Nat.pow_le_pow_left (by omega) k
      omega
    have ht1 : m ^ (k - 1) ≤ t := by
      apply Nat.le_of_mul_le_mul_right _ hmpos
      rw [hpowk, mul_comm t m]
      omega
    have ht2 : t ≤ 4 ^ k * m ^ (k - 1) := by
      have h3 : (2 * (m + 1)) ^ k ≤ 3 ^ k * m ^ k := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by omega) k
      have h4 : 3 ^ k + 1 ≤ 4 ^ k := Nat.pow_lt_pow_left (by norm_num) hk0
      have h5 : (3 ^ k + 1) * m ^ k ≤ 4 ^ k * m ^ k := Nat.mul_le_mul_right _ h4
      rw [add_mul, one_mul] at h5
      have h6 := hself m
      have h7 : m * t < m * (4 ^ k * m ^ (k - 1)) := by
        have : m * (4 ^ k * m ^ (k - 1)) = 4 ^ k * m ^ k := by
          rw [← hpowk]
          ring
        rw [this]
        omega
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h7)
    obtain ⟨d, hd1, hdm', hsq⟩ := hM m (le_trans (le_max_left _ _) hMm) t ht1 ht2
    have hy : x < t * m + d := by
      rw [mul_comm t m]
      omega
    refine ⟨t * m + d, hy, sqfree_of _ (by omega) hsq, ?_⟩
    have hdiff : t * m + d - x ≤ 2 * m := by
      rw [mul_comm t m]
      omega
    exact le_trans (Nat.pow_le_pow_left hdiff k) hmP

end A7E208

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R1.H1 := A7E208.step
