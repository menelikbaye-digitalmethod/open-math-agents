import OMAReductions.R_oeis_a391269_R1
-- Step oeis-a391269.R1.H1: hypothesis H1 of reduction oeis-a391269.R1
-- Credit: @ehsanmok

open OMA.S_oeis_a391269

lemma a391269_g_pos_dvd (x : ℕ) (hx : 0 < x) : 0 < g x ∧ g x ∣ 2 * x + 1 := by
  unfold g gpf
  have hne : (Nat.primeFactors (2 * x + 1)).Nonempty :=
    Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [hpe]
  exact ⟨(Nat.prime_of_mem_primeFactors hp).pos, Nat.dvd_of_mem_primeFactors hp⟩

lemma a391269_key (k : ℕ) :
    2 ^ k * (k * (2 ^ k + 1) + 1) ^ k < (2 ^ k + 1) * (k * (2 ^ k + 1)) ^ k := by
  have h : ((2:ℝ) ^ k * ((k:ℝ) * (2 ^ k + 1) + 1) ^ k
      < (2 ^ k + 1) * ((k:ℝ) * (2 ^ k + 1)) ^ k) := by
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 ^ k := ⟨_, rfl⟩
    rw [← hT]
    have hTpos : 0 < T := by rw [hT]; positivity
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (k:ℝ) * (T + 1) := ⟨_, rfl⟩
    rw [← hM]
    have hM0 : 0 ≤ M := by rw [hM]; positivity
    have hle1 : 1 / (M + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hb := one_add_mul_le_pow (a := -(1 / (M + 1))) (by linarith) k
    have e : 1 + -(1 / (M + 1)) = M / (M + 1) := by field_simp; ring
    rw [e, div_pow, le_div_iff₀ (by positivity)] at hb
    have hBpos : 0 < (M + 1) ^ k := by positivity
    have h3 : (M + 1 - k) * (M + 1) ^ k ≤ M ^ k * (M + 1) := by
      have e3 : (M + 1 - k) * (M + 1) ^ k
          = (1 + (k:ℝ) * -(1 / (M + 1))) * (M + 1) ^ k * (M + 1) := by
        field_simp
        ring
      rw [e3]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    have h4 : (T + 1) * (M + 1 - k) = T * (M + 1) + 1 := by rw [hM]; ring
    have h5 : T * (M + 1) ^ k * (M + 1) < (T + 1) * M ^ k * (M + 1) := by
      calc T * (M + 1) ^ k * (M + 1) < (T * (M + 1) + 1) * (M + 1) ^ k := by
            have : (T * (M + 1) + 1) * (M + 1) ^ k
                = T * (M + 1) ^ k * (M + 1) + (M + 1) ^ k := by ring
            linarith
        _ = (T + 1) * ((M + 1 - k) * (M + 1) ^ k) := by rw [← h4]; ring
        _ ≤ (T + 1) * (M ^ k * (M + 1)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (T + 1) * M ^ k * (M + 1) := by ring
    exact lt_of_mul_lt_mul_right h5 (by positivity)
  exact_mod_cast h

theorem OMA.solution : OMA.R_oeis_a391269_R1.H1 := by
  intro n k hn hk hper
  have hpos : ∀ i, 0 < g^[i] n := by
    intro i
    induction i with
    | zero => simpa using hn
    | succ i ih => rw [Function.iterate_succ_apply']; exact (a391269_g_pos_dvd _ ih).1
  have hdvd : ∀ i, g^[i+1] n ∣ 2 * g^[i] n + 1 := by
    intro i
    rw [Function.iterate_succ_apply']
    exact (a391269_g_pos_dvd _ (hpos i)).2
  by_contra hcon
  push Not at hcon
  have hbig : ∀ i ∈ Finset.range k, k * (2 ^ k + 1) ≤ 2 * g^[i] n := fun i hi => by
    have := hcon i (Finset.mem_range.mp hi) (hpos i)
    omega
  have hkey := a391269_key k
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = k * (2 ^ k + 1) := ⟨_, rfl⟩
  rw [← hM] at hbig hkey
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ∏ i ∈ Finset.range k, g^[i] n := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ∏ i ∈ Finset.range k, (2 * g^[i] n + 1) := ⟨_, rfl⟩
  have hPpos : 0 < P := by rw [hP]; exact Finset.prod_pos (fun i _ => hpos i)
  have hshift : ∏ i ∈ Finset.range k, g^[i+1] n = P := by
    have h1 := Finset.prod_range_succ (fun i => g^[i] n) k
    have h2 := Finset.prod_range_succ' (fun i => g^[i] n) k
    simp only [Function.iterate_zero, id_eq] at h2
    rw [h1, hper, ← hP] at h2
    exact (Nat.eq_of_mul_eq_mul_right hn h2).symm
  have hPQ : P ∣ Q := by
    rw [← hshift, hQ]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => hdvd i)
  obtain ⟨C, hC⟩ := hPQ
  have h2P : ∏ i ∈ Finset.range k, (2 * g^[i] n) = 2 ^ k * P := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hP]
  have hlt : 2 ^ k * P < Q := by
    rw [← h2P, hQ]
    exact Finset.prod_lt_prod_of_nonempty (fun i _ => by have := hpos i; omega)
      (fun i _ => by omega) (Finset.nonempty_range_iff.mpr hk.ne')
  have hA : (2 ^ k + 1) * P ≤ Q := by
    have hc : 2 ^ k < C := by
      have : P * 2 ^ k < P * C := by rw [← hC, mul_comm]; exact hlt
      exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
    calc (2 ^ k + 1) * P = P * (2 ^ k + 1) := mul_comm _ _
      _ ≤ P * C := Nat.mul_le_mul_left _ hc
      _ = Q := hC.symm
  have hB : Q * M ^ k ≤ 2 ^ k * P * (M + 1) ^ k := by
    have h := Finset.prod_le_prod (s := Finset.range k)
      (f := fun i => (2 * g^[i] n + 1) * M) (g := fun i => (2 * g^[i] n) * (M + 1))
      (fun i _ => Nat.zero_le _)
      (fun i hi => by have := hbig i hi; nlinarith)
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at h
    rw [← hP, ← hQ] at h
    exact h
  have h1 : (2 ^ k + 1) * P * M ^ k ≤ Q * M ^ k := Nat.mul_le_mul_right _ hA
  have h2 : P * (2 ^ k * (M + 1) ^ k) < P * ((2 ^ k + 1) * M ^ k) :=
    (Nat.mul_lt_mul_left hPpos).mpr hkey
  have e1 : 2 ^ k * P * (M + 1) ^ k = P * (2 ^ k * (M + 1) ^ k) := by ring
  have e2 : (2 ^ k + 1) * P * M ^ k = P * ((2 ^ k + 1) * M ^ k) := by ring
  omega
