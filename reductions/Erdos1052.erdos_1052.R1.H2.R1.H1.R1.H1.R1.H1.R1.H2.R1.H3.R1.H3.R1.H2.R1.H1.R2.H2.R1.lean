import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2

/-!
The weighted bound with weight 71/70 forces 17 into Q. If 67 also belongs
to Q, the indicated six additional primes would already overshoot the required
product. The remaining cases split on membership of 67.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts B_nonneg two_pow_of_no_odd_prime
  two_pow_mul_pow_of_odd_primes_eq mersenne_bound prime_dvd_prime_pow)

private theorem parent_cut {p c n : ℕ} (hc : c.Prime) (hc2 : c ≠ 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hd : c ∣ p + 1) (P : ℕ → Prop)
    (hcheck : ∀ k : Fin n, (2 * c * (k : ℕ) - 1).Prime → P (2 * c * (k : ℕ) - 1)) :
    P p ∨ 2 * c * n - 1 ≤ p := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
  by_cases hkn : k < n
  · have he : 2 * c * k - 1 = p := by omega
    exact Or.inl (by simpa [he] using hcheck ⟨k, hkn⟩ (by simpa [he] using hp))
  · right
    have hm := Nat.mul_le_mul_left (2 * c) (Nat.le_of_not_gt hkn)
    omega

private theorem small_three_leaf {q : ℕ} (hp : q.Prime) (h2 : q ≠ 2) (h3 : 3 ∣ q + 1)
    (honly : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3) (hlt : q < 141) :
    q ∈ ({5, 11, 17, 23, 47, 53, 71, 107} : Finset ℕ) := by
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 3) (by omega) honly
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hodd : Odd q := hp.odd_of_ne_two h2
    have h3o : Odd (3 ^ j) := Odd.pow (by decide)
    rw [hk0, pow_zero, one_mul] at hkj
    rw [← hkj] at h3o
    rcases hodd with ⟨u, hu⟩; rcases h3o with ⟨v, hv⟩; omega
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hkj
    rw [hkj] at h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow h3)
    omega
  have hk6 : k < 6 := by
    by_contra hge
    have h2p : 64 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 6 ≤ k))
    have h3p : 3 ≤ 3 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj1)
    nlinarith
  have hj5 : j < 5 := by
    by_contra hge
    have h2p : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk1)
    have h3p : 243 ≤ 3 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 5 ≤ j))
    nlinarith
  have hqeq : q = 2 ^ k * 3 ^ j - 1 := by omega
  rw [hqeq] at hp hlt ⊢
  interval_cases k <;> interval_cases j <;>
    first | (decide; done) | (norm_num at hp; done) | norm_num at hlt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem no_seventeen_weighted {m : ℕ} {Q F : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (h13Q : 13 ∉ Q) (h17Q : 17 ∉ Q) (h23Q : 23 ∉ Q)
    (E : (2 ^ m + 1) * 256 * ∏ q ∈ Q, (q + 1) = 2 ^ (m + 1) * 243 * ∏ q ∈ Q, q)
    (hm64 : 2 ^ 64 ≤ m)
    (hFQ : F ⊆ Q) (h5F : 5 ∉ F) (h7F : 7 ∉ F)
    (hFcl : ∀ q ∈ Q \ F, ∀ c ∈ F, ¬ c ∣ q + 1)
    (hrem : ∑ p ∈ Q \ F, padicValNat 3 (p + 1) ≤ 4)
    (hKK : (((256 * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((243 * ∏ p ∈ F, p : ℕ) : ℚ)) ≤
      (256 / 243 : ℚ) * ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) ^ 2) : False := by
  classical
  have EPow : (2 ^ m + 1) * 256 * ∏ q ∈ Q, (q + 1) =
      2 ^ (m + 1) * 3 ^ 5 * ∏ q ∈ Q, q := by
    simpa [show (3 ^ 5 : ℕ) = 243 by norm_num] using E
  have hQ' : ∀ p ∈ Q \ F, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hQ p (Finset.mem_sdiff.mp hp).1).1, (hQ p (Finset.mem_sdiff.mp hp).1).2.1⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 5 → c ∈ ({3} : Finset ℕ) :=
    fun _ hc hd => prime_dvd_prime_pow (by norm_num) _ hc hd
  obtain ⟨_, _, _, _, _, hsquare, _, _⟩ :=
    facts (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) hK EPow
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (hQ p (hFQ hp)).1
  have hK0 : 0 < 3 ^ 5 * ∏ p ∈ F, p :=
    mul_pos (by positivity) (Finset.prod_pos fun p hp => (hFp p hp).pos)
  let W : ℚ := 71 / 70
  let b163 : ℚ := (164 / 163) * (978 / 976)
  let b127 : ℚ := (128 / 127) * (1016 / 1014)
  let b73 : ℚ := (74 / 73) * (1022 / 1020)
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b47 : ℚ := (48 / 47 / W) * (752 / 750)
  let b43 : ℚ := (44 / 43) * (860 / 858)
  let b41 : ℚ := (42 / 41 / W) * b163
  let b37 : ℚ := (38 / 37) * b73
  let b31 : ℚ := (32 / 31) * b61
  let b19 : ℚ := (20 / 19) * b37
  let b11 : ℚ := (12 / 11 / W) * b43
  let b7 : ℚ := (8 / 7) * b41
  let b5 : ℚ := (6 / 5 / W) * b19
  let β : ℕ → ℚ := fun x =>
    if x = 5 then b5 else
    if x = 7 then b7 else
    if x = 11 then b11 else
    if x = 19 then b19 else
    if x = 31 then b31 else
    if x = 37 then b37 else
    if x = 41 then b41 else
    if x = 43 then b43 else
    if x = 47 then b47 else
    if x = 61 then b61 else
    if x = 73 then b73 else
    if x = 127 then b127 else
    if x = 163 then b163 else
    (((x : ℚ) + 1) / ((x : ℚ) - 1)) / W ^ padicValNat 3 (x + 1)
  have v5 : padicValNat 3 6 = 1 := v3_eq (r := 2) (by decide) (by norm_num)
  have v7 : padicValNat 3 8 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have v11 : padicValNat 3 12 = 1 := v3_eq (r := 4) (by decide) (by norm_num)
  have v19 : padicValNat 3 20 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have v31 : padicValNat 3 32 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have v37 : padicValNat 3 38 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have v41 : padicValNat 3 42 = 1 := v3_eq (r := 14) (by decide) (by norm_num)
  have v43 : padicValNat 3 44 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have v47 : padicValNat 3 48 = 1 := v3_eq (r := 16) (by decide) (by norm_num)
  have v61 : padicValNat 3 62 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have v73 : padicValNat 3 74 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have v127 : padicValNat 3 128 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have v163 : padicValNat 3 164 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hBd : ∀ p ∈ Q \ F, (1 + 1 / (p : ℚ)) / W ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / W ^ padicValNat 3 (p + 1) := by
    intro p hp
    by_cases h : p ∈ ({5, 7, 11, 19, 31, 37, 41, 43, 47, 61, 73, 127, 163} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [β, W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5, v5, v7, v11, v19, v31, v37, v41, v43, v47, v61, v73, v127, v163]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨e5, e7, e11, e19, e31, e37, e41, e43, e47, e61, e73, e127, e163⟩ := h
      simp only [β, if_neg e5, if_neg e7, if_neg e11, if_neg e19, if_neg e31, if_neg e37, if_neg e41, if_neg e43, if_neg e47, if_neg e61, if_neg e73, if_neg e127, if_neg e163]
      refine ⟨div_le_div_of_nonneg_right ?_ (pow_nonneg (by norm_num [W]) _), le_rfl⟩
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast (hQ' p hp).1.two_le
      have hp0 : (0 : ℚ) < p := by linarith
      have hsub : 0 < (p : ℚ) - 1 := by linarith
      rw [one_add_div hp0.ne', div_le_div_iff₀ hp0 hsub]
      nlinarith
  have h4 : ∀ p ∈ Q \ F, ∀ c ∈ Q \ F, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 3 F → c' ∣ p + 1 → c ≤ c') →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / W ^ padicValNat 3 (c + 1) →
      ((1 + 1 / (c : ℚ)) / W ^ padicValNat 3 (c + 1)) * β p ≤ β c := by
    intro p hp c _ hd hmin hne
    have ⟨hpp, hp2⟩ := hQ' p hp
    have hwp := (hBd p hp).2
    have hpQ := (Finset.mem_sdiff.mp hp).1
    have h : c ∈ ({5, 7, 11, 19, 31, 37, 41, 43, 47, 61, 73, 127, 163} : Finset ℕ) := by
      by_contra hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      obtain ⟨e5, e7, e11, e19, e31, e37, e41, e43, e47, e61, e73, e127, e163⟩ := hn
      exact hne (by simp only [β, if_neg e5, if_neg e7, if_neg e11, if_neg e19, if_neg e31, if_neg e37, if_neg e41, if_neg e43, if_neg e47, if_neg e61, if_neg e73, if_neg e127, if_neg e163])
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show β 5 = b5 by norm_num [β], show (5 : ℕ) + 1 = 6 by decide, v5]
      rcases nx5_e5 hpp hd with rfl | hfar
      · rw [show β 19 = b19 by norm_num [β]]
        norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5]
      · exact far_step_t (N := 29) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [W]) (Nat.zero_le _) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    · rw [show β 7 = b7 by norm_num [β], show (7 : ℕ) + 1 = 8 by decide, v7]
      rcases parent_cut (c := 7) (n := 10) (by decide) (by decide) hpp hp2 hd
        (fun p => p = 13 ∨ p = 41 ∨ p = 83 ∨ p = 97) (by decide) with (rfl | rfl | rfl | rfl) | hfar
      · exact (h13Q hpQ).elim
      · rw [show β 41 = b41 by norm_num [β]]
        norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5]
      · exact far_step_t (N := 83) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [W]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
      · exact (hsquare 7 (by decide) (by decide) (by simp) 97 hpQ (by decide)).elim
      · exact far_step_t (N := 139) (vc := 0) (vp := 0) (by norm_num) (by norm_num at hfar; exact hfar)
          (by norm_num [W]) (Nat.zero_le _) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    · rw [show β 11 = b11 by norm_num [β], show (11 : ℕ) + 1 = 12 by decide, v11]
      have h5n : ¬ 5 ∣ p + 1 := fun h5d => by
        have hle := hmin 5 Nat.prime_five (by decide) (by simp [h5F]) h5d
        omega
      rcases nx11_e5 hpp hd h5n with rfl | hfar
      · rw [show β 43 = b43 by norm_num [β]]
        norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5]
      · exact far_step_t (N := 131) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [W]) (Nat.zero_le _) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    · rw [show β 19 = b19 by norm_num [β], show (19 : ℕ) + 1 = 20 by decide, v19]
      rcases nx19_e5 hpp hd with rfl | hfar
      · rw [show β 37 = b37 by norm_num [β]]
        norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5]
      · exact far_step_t (N := 113) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [W]) (Nat.zero_le _) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    · rw [show β 31 = b31 by norm_num [β], show (31 : ℕ) + 1 = 32 by decide, v31]
      rcases nx31_rs hpp hd with rfl | hfar
      · rw [show β 61 = b61 by norm_num [β]]
        norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5]
      · exact far_step_t (N := 433) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [W]) (Nat.zero_le _) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    · rw [show β 37 = b37 by norm_num [β], show (37 : ℕ) + 1 = 38 by decide, v37]
      rcases nx37_e5 hpp hd with rfl | hfar
      · rw [show β 73 = b73 by norm_num [β]]
        norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5]
      · exact far_step_t (N := 221) (vc := 0) (vp := 0) (by norm_num) hfar
          (by norm_num [W]) (Nat.zero_le _) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    · rw [show β 41 = b41 by norm_num [β], show (41 : ℕ) + 1 = 42 by decide, v41]
      rcases parent_cut (c := 41) (n := 5) (by decide) (by decide) hpp hp2 hd
        (fun p => p = 163) (by decide) with rfl | hfar
      · rw [show β 163 = b163 by norm_num [β]]
        norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5]
      · exact far_step_t (N := 409) (vc := 1) (vp := 0) (by norm_num) (by norm_num at hfar; exact hfar)
          (by norm_num [W]) (Nat.zero_le _) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    · rw [show β 43 = b43 by norm_num [β], show (43 : ℕ) + 1 = 44 by decide, v43]
      rcases parent_cut (c := 43) (n := 10) (by decide) (by decide) hpp hp2 hd
        (fun p => p = 257 ∨ p = 601 ∨ p = 773) (by decide) with (rfl | rfl | rfl) | hfar
      · exact far_step_t (N := 257) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [W]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
      · have hle := hmin 7 (by decide) (by decide) (by simp [h7F]) (by decide)
        omega
      · exact far_step_t (N := 773) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [W]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
      · exact far_step_t (N := 859) (vc := 0) (vp := 0) (by norm_num) (by norm_num at hfar; exact hfar)
          (by norm_num [W]) (Nat.zero_le _) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    · rw [show β 47 = b47 by norm_num [β], show (47 : ℕ) + 1 = 48 by decide, v47]
      have h5n : ¬ 5 ∣ p + 1 := fun h5d => by
        have hle := hmin 5 Nat.prime_five (by decide) (by simp [h5F]) h5d
        omega
      rcases nx47_rs hpp hd h5n with rfl | rfl | hfar
      · exact far_step_t (N := 281) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [W]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
      · exact far_step_t (N := 563) (vc := 1) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [W]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
      · exact far_step_t (N := 751) (vc := 1) (vp := 0) (by norm_num) hfar
          (by norm_num [W]) (Nat.zero_le _) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    · rw [show β 61 = b61 by norm_num [β], show (61 : ℕ) + 1 = 62 by decide, v61]
      exact far_step_t (N := 487) (vc := 0) (vp := 0) (by norm_num) (nx61_rs hpp hd)
          (by norm_num [W]) (Nat.zero_le _) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    · rw [show β 73 = b73 by norm_num [β], show (73 : ℕ) + 1 = 74 by decide, v73]
      rcases parent_cut (c := 73) (n := 7) (by decide) (by decide) hpp hp2 hd
        (fun _ => False) (by decide) with hbad | hfar
      · exact hbad.elim
      · exact far_step_t (N := 1021) (vc := 0) (vp := 0) (by norm_num) (by norm_num at hfar; exact hfar)
          (by norm_num [W]) (Nat.zero_le _) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    · rw [show β 127 = b127 by norm_num [β], show (127 : ℕ) + 1 = 128 by decide, v127]
      rcases parent_cut (c := 127) (n := 4) (by decide) (by decide) hpp hp2 hd
        (fun p => p = 761) (by decide) with rfl | hfar
      · exact far_step_t (N := 761) (vc := 0) (vp := 1) (by norm_num) (le_refl _)
          (by norm_num [W]) (one_le_v3_of_dvd (by norm_num) (by decide)) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
      · exact far_step_t (N := 1015) (vc := 0) (vp := 0) (by norm_num) (by norm_num at hfar; exact hfar)
          (by norm_num [W]) (Nat.zero_le _) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    · rw [show β 163 = b163 by norm_num [β], show (163 : ℕ) + 1 = 164 by decide, v163]
      rcases parent_cut (c := 163) (n := 3) (by decide) (by decide) hpp hp2 hd
        (fun _ => False) (by decide) with hbad | hfar
      · exact hbad.elim
      · exact far_step_t (N := 977) (vc := 0) (vp := 0) (by norm_num) (by norm_num at hfar; exact hfar)
          (by norm_num [W]) (Nat.zero_le _) hwp (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
  obtain ⟨L, hLQ', hLleaf, hmain⟩ := master_gen_t hQ' (hK_strip3 hFp) hK0 (strip_subset hFQ EPow)
    (t := W) (by norm_num [W]) hrem β hBd h4
  have hleaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc h2 hd
    rcases Finset.mem_insert.mp (hLleaf q hq c hc h2 hd) with rfl | hcF
    · rfl
    · exact absurd hd (hFcl q (hLQ' hq) c hcF)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (div_pos (by positivity) (pow_pos (by norm_num [W]) _)) (hBd x (hLQ' hx)).1
  let βM : ℕ → ℚ := fun x => if x = 3 then 1 else β x
  have hM : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x ≤ b7 * b31 * b127 * (2048 / 2047) := by
    have hE : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), βM x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxQ := (Finset.mem_sdiff.mp (hLQ' (Finset.mem_filter.mp hx).1)).1
      simp [βM, (hQ x hxQ).2.2]
    rw [hE]
    have h := mersenne_bound βM (L.filter (fun x => ¬ 3 ∣ x + 1))
      (fun x hx => (hQ' x (hLQ' (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn3 (hleaf3 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
        have hxQ := (Finset.mem_sdiff.mp (hLQ' hxL)).1
        have hv0 : padicValNat 3 (x + 1) = 0 := padicValNat.eq_zero_of_not_dvd hn3
        simpa [βM, (hQ x hxQ).2.2, hv0] using And.intro (hpos x hxL) (hBd x (hLQ' hxL)).2)
      (by norm_num [βM, β, W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    simpa [βM, β] using h
  let A : Finset ℕ := {5, 11, 47}
  have hZ : ∏ x ∈ L.filter (fun x => 3 ∣ x + 1), β x ≤ b5 * b11 * b47 := by
    have h := prod_le_active (A := A) (S := L.filter (fun x => 3 ∣ x + 1))
      (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx hxA => by
        obtain ⟨hxL, hx3⟩ := Finset.mem_filter.mp hx
        have hxQ := (Finset.mem_sdiff.mp (hLQ' hxL)).1
        have hB5 : x ≠ 5 := fun he => hxA (by simp [A, he])
        have hB11 : x ≠ 11 := fun he => hxA (by simp [A, he])
        have hB47 : x ≠ 47 := fun he => hxA (by simp [A, he])
        refine (hBd x (hLQ' hxL)).2.trans ?_
        by_cases hge : 141 ≤ x
        · have hz := leaf3_tail_le_one (d := 70) (by decide) hge hx3
          have hW : (((70 : ℕ) : ℚ) + 1) / ((70 : ℕ) : ℚ) = W := by norm_num [W]
          rwa [hW] at hz
        · have hposs := small_three_leaf (hQ x hxQ).1 (hQ x hxQ).2.1 hx3
            (hleaf3 x hxL) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hposs
          rcases hposs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hB5 rfl).elim
          · exact (hB11 rfl).elim
          · exact (h17Q hxQ).elim
          · exact (h23Q hxQ).elim
          · exact (hB47 rfl).elim
          · have v : padicValNat 3 54 = 3 := v3_eq (r := 2) (by decide) (by norm_num)
            norm_num [W, v]
          · have v : padicValNat 3 72 = 2 := v3_eq (r := 8) (by decide) (by norm_num)
            norm_num [W, v]
          · have v : padicValNat 3 108 = 3 := v3_eq (r := 4) (by decide) (by norm_num)
            norm_num [W, v])
      (fun x hx => by
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> norm_num [β, W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    simpa [A, β, mul_assoc] using h
  let R := ((b7 * b31 * b127 * (2048 / 2047)) * (b5 * b11 * b47))
  have hprod : ∏ q ∈ L, β q ≤ R := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 3 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by norm_num [W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
  let Ksmall : ℚ := (256 / 243) * ((2 ^ 64 + 2) / (2 ^ 64 + 1)) ^ 2
  have hraw : 2 ≤ (1 + 1 / (2 : ℚ) ^ m) *
      (((256 * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((243 * ∏ p ∈ F, p : ℕ) : ℚ)) *
      W ^ 4 * ∏ q ∈ L, β q := by
    simpa only [show (3 ^ 5 : ℕ) = 243 by norm_num] using hmain
  have hlimit : 2 ≤ (1 + 1 / (2 : ℚ) ^ m) * (Ksmall * W ^ 4) * R := by
    refine hraw.trans ?_
    rw [← mul_assoc (1 + 1 / (2 : ℚ) ^ m) Ksmall (W ^ 4)]
    have hz : 0 ≤ ∏ q ∈ L, β q := Finset.prod_nonneg fun x hx => (hpos x hx).le
    gcongr
  exact close_64 hm64 hlimit (by norm_num [Ksmall, W]) (by norm_num [R, W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])
    (by norm_num [Ksmall, R, W, b163, b127, b73, b61, b47, b43, b41, b37, b31, b19, b11, b7, b5])

private theorem seventeen_mem {t : ℕ} {Q : Finset ℕ} (ht512 : 512 ≤ t)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) (h23Q : 23 ∉ Q) (h13Q : 13 ∉ Q)
    (E : (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q))
    (hdata : ∃ r ∈ Q, ∃ s ∈ Q, r ≠ s ∧ r ∣ 2 ^ (2 ^ t) + 1 ∧ s ∣ 2 ^ (2 ^ t) + 1 ∧
      2 ^ (t + 2) ∣ r - 1 ∧ 2 ^ (t + 2) ∣ s - 1 ∧ r % 3 = 2) : 17 ∈ Q := by
  by_contra h17Q
  obtain ⟨r, hrQ, s, hsQ, hrs, hrF, hsF, hr2, hs2, hr3⟩ := hdata
  set m : ℕ := 2 ^ t
  have hQ' : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 243 → c ∈ ({3} : Finset ℕ) := by
    have h243 : (243 : ℕ) = 3 ^ 5 := by norm_num
    rw [h243]
    exact prime_dvd_prime_pow (by norm_num)
  obtain ⟨-, -, -, F4, -, -, -, -⟩ := facts hQ' hK E
  have hr3ne : r ≠ 3 := (hQ r hrQ).2.2
  have hs3ne : s ≠ 3 := (hQ s hsQ).2.2
  have hrcl : ∀ p ∈ Q, ¬ r ∣ p + 1 := F4 r (hQ r hrQ).1 (hQ r hrQ).2.1 (by simp [hr3ne]) hrF
  have hscl : ∀ p ∈ Q, ¬ s ∣ p + 1 := F4 s (hQ s hsQ).1 (hQ s hsQ).2.1 (by simp [hs3ne]) hsF
  set Fset : Finset ℕ := {r, s}
  have hFQ : Fset ⊆ Q := by
    intro x hx
    simp only [Fset, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hFcl : ∀ q ∈ Q \ Fset, ∀ c ∈ Fset, ¬ c ∣ q + 1 := by
    intro q hq c hc
    have hqQ := (Finset.mem_sdiff.mp hq).1
    simp only [Fset, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact hrcl q hqQ
    · exact hscl q hqQ
  have ht64 : 64 ≤ t := by omega
  have hm64 : 2 ^ 64 ≤ m := Nat.pow_le_pow_right (by norm_num) ht64
  have h2t2 : 2 ^ 64 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hrbig : 2 ^ 64 + 1 ≤ r := by
    have hr1 : 0 < r - 1 := by have := (hQ r hrQ).1.two_le; omega
    have hle := Nat.le_of_dvd hr1 hr2
    omega
  have hsbig : 2 ^ 64 + 1 ≤ s := by
    have hs1 : 0 < s - 1 := by have := (hQ s hsQ).1.two_le; omega
    have hle := Nat.le_of_dvd hs1 hs2
    omega
  have h5F : 5 ∉ Fset := by simp [Fset]; omega
  have h7F : 7 ∉ Fset := by simp [Fset]; omega
  have hn36 : ¬ 3 ^ 6 ∣ ∏ p ∈ Q, (p + 1) := by
    intro h36
    have h1 : 3 ^ 6 ∣ 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ Q, p := by
      have h2 : 3 ^ 6 ∣ (2 ^ m + 1) * 256 * ∏ p ∈ Q, (p + 1) := dvd_mul_of_dvd_right h36 _
      rw [E] at h2
      simpa [show (243 : ℕ) = 3 ^ 5 by norm_num] using h2
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ Q, p) := by
      simpa [show 3 ^ 5 * 3 = 3 ^ 6 by norm_num, mul_assoc, mul_left_comm, mul_comm] using h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ Q, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h2d | hQd
    · have h2e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h2d)
      norm_num at h2e
    · obtain ⟨p, hpQ, hp3⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hQd
      have hpe := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ p hpQ).1).mp hp3
      exact (hQ p hpQ).2.2 hpe.symm
  have hsumQ : ∑ p ∈ Q, padicValNat 3 (p + 1) ≤ 5 := by
    by_contra hgt
    have hle : 6 ≤ ∑ p ∈ Q, padicValNat 3 (p + 1) := by omega
    have hdvd : 3 ^ (∑ p ∈ Q, padicValNat 3 (p + 1)) ∣ ∏ p ∈ Q, (p + 1) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_padicValNat_dvd
    exact hn36 ((pow_dvd_pow 3 hle).trans hdvd)
  have hrem : ∑ p ∈ Q \ Fset, padicValNat 3 (p + 1) ≤ 4 := by
    have hr3dvd : 3 ∣ r + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hr1 : 1 ≤ padicValNat 3 (r + 1) := one_le_v3_of_dvd (by omega) hr3dvd
    have hrFset : r ∈ Fset := by simp [Fset]
    have hr_le : padicValNat 3 (r + 1) ≤ ∑ p ∈ Fset, padicValNat 3 (p + 1) :=
      Finset.single_le_sum (f := fun p => padicValNat 3 (p + 1)) (fun _ _ => Nat.zero_le _) hrFset
    have hsplit : ∑ p ∈ Q \ Fset, padicValNat 3 (p + 1) + ∑ p ∈ Fset, padicValNat 3 (p + 1) =
        ∑ p ∈ Q, padicValNat 3 (p + 1) := Finset.sum_sdiff hFQ
    omega
  have hKK : (((256 * ∏ p ∈ Fset, (p + 1) : ℕ) : ℚ) / ((243 * ∏ p ∈ Fset, p : ℕ) : ℚ)) ≤
      (256 / 243 : ℚ) * ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) ^ 2 := by
    have hnum : 256 * ∏ p ∈ Fset, (p + 1) = 256 * (r + 1) * (s + 1) := by
      have hp1 : ∏ p ∈ Fset, (p + 1) = (r + 1) * (s + 1) := by simp [Fset, hrs]
      rw [hp1]; ring
    have hden : 243 * ∏ p ∈ Fset, p = 243 * r * s := by
      have hp2 : ∏ p ∈ Fset, p = r * s := by simp [Fset, hrs]
      rw [hp2]; ring
    rw [hnum, hden]
    have hbound : ∀ x : ℕ, 2 ^ 64 + 1 ≤ x →
        ((x : ℚ) + 1) / (x : ℚ) ≤ (2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1) := by
      intro x hx
      have hx0 : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
      have hxle : (2 ^ 64 + 1 : ℚ) ≤ x := by exact_mod_cast hx
      rw [div_le_div_iff₀ hx0 (by norm_num)]
      linarith
    have hr_rat := hbound r hrbig
    have hs_rat := hbound s hsbig
    have hprod_rat : (((r : ℚ) + 1) / (r : ℚ)) * (((s : ℚ) + 1) / (s : ℚ)) ≤
        ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) ^ 2 := by
      have hr0 : (0 : ℚ) ≤ ((r : ℚ) + 1) / (r : ℚ) := by positivity
      calc (((r : ℚ) + 1) / (r : ℚ)) * (((s : ℚ) + 1) / (s : ℚ))
          ≤ ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) * (((s : ℚ) + 1) / (s : ℚ)) :=
            mul_le_mul_of_nonneg_right hr_rat (by positivity)
        _ ≤ ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) * ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) :=
            mul_le_mul_of_nonneg_left hs_rat (by positivity)
        _ = ((2 ^ 64 + 2 : ℚ) / (2 ^ 64 + 1)) ^ 2 := by ring
    have hsplit : ((256 * (r + 1) * (s + 1) : ℕ) : ℚ) / ((243 * r * s : ℕ) : ℚ) =
        (256 / 243 : ℚ) * ((((r : ℚ) + 1) / (r : ℚ)) * (((s : ℚ) + 1) / (s : ℚ))) := by
      push_cast; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hprod_rat (by norm_num)
  exact no_seventeen_weighted hQ h13Q h17Q h23Q E hm64 hFQ h5F h7F hFcl hrem hKK

private theorem no_full_prefix {m : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime)
    (E : (2 ^ m + 1) * 256 * (∏ q ∈ Q, (q + 1)) = 2 ^ (m + 1) * 243 * (∏ q ∈ Q, q))
    (hsmall : ({5, 7, 11, 19} : Finset ℕ) ⊆ Q)
    (h17 : 17 ∈ Q) (h67 : 67 ∈ Q) :
    ¬ ({31, 37, 43, 61, 73, 127} : Finset ℕ) ⊆ Q := by
  intro hmore
  let C : Finset ℕ := {5, 7, 11, 17, 19, 31, 37, 43, 61, 67, 73, 127}
  have hCQ : C ⊆ Q := by
    intro x hx
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | assumption | exact hsmall (by decide) | exact hmore (by decide)
  have hY : (0 : ℚ) < ∏ p ∈ Q, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hQ p hp).pos
  have hcast : ((2 : ℚ) ^ m + 1) * 256 * ∏ p ∈ Q, ((p : ℚ) + 1) =
      2 ^ (m + 1) * 243 * ∏ p ∈ Q, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  let factor (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
  have he : ∏ p ∈ Q, factor p =
        (∏ p ∈ Q, ((p : ℚ) + 1)) / ∏ p ∈ Q, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast (hQ p hp).pos
    dsimp [factor]
    field_simp
  have hpow : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * (256 / 243) * (∏ p ∈ Q, factor p) = 2 := by
    rw [he]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hf (p : ℕ) : 1 ≤ factor p := by
    exact le_add_of_nonneg_right (by positivity)
  have hle : (∏ p ∈ C, factor p) ≤ ∏ p ∈ Q, factor p := by
    rw [← Finset.prod_sdiff hCQ]
    have hdiff : 1 ≤ ∏ p ∈ Q \ C, factor p := Finset.one_le_prod fun p _ => hf p
    have hnonneg : 0 ≤ ∏ p ∈ C, factor p :=
      Finset.prod_nonneg fun p _ => (by linarith [hf p])
    simpa using mul_le_mul_of_nonneg_right hdiff hnonneg
  have hnum : (486 / 256 : ℚ) < ∏ p ∈ C, factor p := by
    norm_num [C, factor, Finset.prod_insert, Finset.prod_singleton]
  have hrel : 1 ≤ 1 + 1 / (2 : ℚ) ^ m := le_add_of_nonneg_right (by positivity)
  have hprod : (0 : ℚ) ≤ (256 / 243) * ∏ p ∈ Q, factor p :=
    mul_nonneg (by norm_num) (Finset.prod_nonneg fun p _ => by linarith [hf p])
  have hEq' : (1 + 1 / (2 : ℚ) ^ m) * ((256 / 243) * (∏ p ∈ Q, factor p)) = 2 := by
    simpa only [mul_assoc] using hEq
  have hle2 := mul_le_mul_of_nonneg_right hrel hprod
  rw [hEq', one_mul] at hle2
  linarith

def H1 : Prop :=
  ∃ B : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 512 ≤ t →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) → 23 ∉ Q → 137 ∉ Q → 547 ∉ Q →
    (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) = 2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q) →
    (∃ r ∈ Q, ∃ s ∈ Q, r ≠ s ∧ r ∣ 2 ^ (2 ^ t) + 1 ∧ s ∣ 2 ^ (2 ^ t) + 1 ∧
      2 ^ (t + 2) ∣ r - 1 ∧ 2 ^ (t + 2) ∣ s - 1 ∧ r % 3 = 2) →
    13 ∉ Q → (∀ p ∈ ({5, 7, 11, 19} : Finset ℕ), p ∈ Q) → 17 ∈ Q →
    67 ∈ Q → (¬ ({31, 37, 43, 61, 73, 127} : Finset ℕ) ⊆ Q) → t ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ t : ℕ, ∀ Q : Finset ℕ, 512 ≤ t →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) → 23 ∉ Q → 137 ∉ Q → 547 ∉ Q →
    (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) = 2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q) →
    (∃ r ∈ Q, ∃ s ∈ Q, r ≠ s ∧ r ∣ 2 ^ (2 ^ t) + 1 ∧ s ∣ 2 ^ (2 ^ t) + 1 ∧
      2 ^ (t + 2) ∣ r - 1 ∧ 2 ^ (t + 2) ∣ s - 1 ∧ r % 3 = 2) →
    13 ∉ Q → (∀ p ∈ ({5, 7, 11, 19} : Finset ℕ), p ∈ Q) → 17 ∈ Q →
    67 ∉ Q → t ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2.H2 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  refine ⟨max B1 B2, fun t Q ht hQ h23 h137 h547 E hdata h13 hsmall => ?_⟩
  have h17 := seventeen_mem ht hQ h23 h13 E hdata
  by_cases h67 : 67 ∈ Q
  · have hprefix := no_full_prefix (fun p hp => (hQ p hp).1) E hsmall h17 h67
    exact (h1 t Q ht hQ h23 h137 h547 E hdata h13 hsmall h17 h67 hprefix).trans (le_max_left _ _)
  · exact (h2 t Q ht hQ h23 h137 h547 E hdata h13 hsmall h17 h67).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R2_H2_R1
