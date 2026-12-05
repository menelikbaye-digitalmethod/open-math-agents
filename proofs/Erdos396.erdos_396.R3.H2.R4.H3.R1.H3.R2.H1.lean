import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2

-- Step Erdos396.erdos_396.R3.H2.R4.H3.R1.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R4.H3.R1.H3.R2
-- Credit: @josusanmartin
-- Near any a there is x with x congruent to 2 ^ M (2 ^ M - 1) modulo 2 ^ (2 M); then for 1 <= r <= K < 2 ^ M the number x + r has 2-adic valuation below M while n + n has a carry at every position M + 1 .. 2 M, so Kummer gives at least M factors of 2 in the central binomial coefficient.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2.H1 := by
  intro K
  refine ⟨2 ^ (K + 1) * 2 ^ (K + 1) + K, fun a => ?_⟩
  set M := K + 1 with hM
  set P := 2 ^ M with hP
  have hPpos : 0 < P := by positivity
  have hMP : M < P := Nat.lt_two_pow_self
  obtain ⟨P1, hP1⟩ : ∃ P1, P = P1 + 1 := ⟨P - 1, by omega⟩
  have hQ : 0 < P * P := by positivity
  obtain ⟨s, z, hs, hz⟩ : ∃ s z, s < P * P ∧ a + s = P * P * z + P * P1 := by
    have hd := Nat.div_add_mod a (P * P)
    have hm := Nat.mod_lt a hQ
    have hx0 : P * P1 < P * P := Nat.mul_lt_mul_of_pos_left (by omega) hPpos
    by_cases ht : a % (P * P) ≤ P * P1
    · exact ⟨P * P1 - a % (P * P), a / (P * P), by omega, by omega⟩
    · refine ⟨P * P + P * P1 - a % (P * P), a / (P * P) + 1, by omega, ?_⟩
      rw [mul_add, mul_one]
      omega
  refine ⟨s, by omega, ?_⟩
  intro j hj e he
  have hn' : a + s + 1 + j = P * P * z + P * P1 + (j + 1) := by omega
  have heM : e < M := by
    by_contra hcon
    have h1 : P ∣ a + s + 1 + j := (Nat.pow_dvd_pow 2 (by omega : M ≤ e)).trans he
    rw [hn'] at h1
    have h2 : P ∣ P * P * z + P * P1 := ⟨P * z + P1, by ring⟩
    have h3 : P ∣ j + 1 := (Nat.dvd_add_right h2).mp h1
    have := Nat.le_of_dvd (by omega) h3
    omega
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)]
  suffices hM' : M ≤ ((a + s + 1 + j).centralBinom).factorization 2 by omega
  rw [hn']
  set n := P * P * z + P * P1 + (j + 1) with hn
  have hb : Nat.log 2 (n + n) < n + n + 1 := by
    have := Nat.log_le_self 2 (n + n)
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' Nat.prime_two hb]
  have hP1pos : 1 ≤ P1 := by omega
  have hPP1 : P ≤ P * P1 := Nat.le_mul_of_pos_right P hP1pos
  have hMn : 2 * M < n + n + 1 := by omega
  calc M = (Finset.Icc (M + 1) (2 * M)).card := by simp; omega
    _ ≤ _ := by
      apply Finset.card_le_card
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨g, rfl⟩ : ∃ g, i = M + g := ⟨i - M, by omega⟩
      have hg2 : 2 ≤ 2 ^ g := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
      obtain ⟨G1, hG⟩ : ∃ G1, 2 ^ g = G1 + 1 := ⟨2 ^ g - 1, by omega⟩
      have hG1 : 1 ≤ G1 := by omega
      have hDpos : 0 < 2 ^ (M - g) := by positivity
      obtain ⟨D1, hD⟩ : ∃ D1, 2 ^ (M - g) = D1 + 1 := ⟨2 ^ (M - g) - 1, by omega⟩
      have hPGD : P = (G1 + 1) * (D1 + 1) := by
        rw [← hG, ← hD, ← pow_add, hP]
        congr 1
        omega
      have hi2 : 2 ^ (M + g) = P * (G1 + 1) := by rw [pow_add, hG]
      have hP1' : P1 = G1 * (D1 + 1) + D1 := by
        rw [hP1] at hPGD
        have : (G1 + 1) * (D1 + 1) = G1 * (D1 + 1) + D1 + 1 := by ring
        omega
      have hrepr : n = P * (G1 + 1) * ((D1 + 1) * z + D1) + (P * G1 + (j + 1)) := by
        rw [hn, hP1']
        rw [hPGD]
        ring
      have hlt : P * G1 + (j + 1) < P * (G1 + 1) := by
        rw [mul_add, mul_one]
        omega
      rw [hi2, hrepr, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have : P ≤ P * G1 := Nat.le_mul_of_pos_right P hG1
      rw [mul_add, mul_one]
      omega
