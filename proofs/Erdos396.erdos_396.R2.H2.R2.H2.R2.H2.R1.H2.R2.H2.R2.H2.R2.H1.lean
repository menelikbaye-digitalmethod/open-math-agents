import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2

/-
SPDX-License-Identifier: Apache-2.0
The prime-band estimate below is reused from the already-merged main file
proofs/Erdos396.erdos_396.R5.H3.R4.H1.lean by @Cameron-Lyons.
The digit term estimate is from reductions/Erdos396.erdos_396.R5.H3.R4.lean
by @Carson1903. The digit-box proof is by @Hankyone in
proofs/Erdos396.erdos_396.R5.H2.lean.
The translated congruence-count argument generalizes congruence_count in
reductions/Erdos396.erdos_396.R2.lean (merged main, Apache-2.0).
Source commit: 02dcab33a1bc4b32325b131bc61b3d7a12a3c592.
All reused sources are Apache-2.0 licensed. No unmerged PR is used.
-/

namespace OMA.P_Erdos396_erdos_396_R5_H3_R4_H1

open Finset

private lemma prime_dvd_centralBinom {n p : ℕ} (hp : p.Prime) (hgt : n < p) (hle : p ≤ 2 * n) :
    p ∣ n.centralBinom := by
  have h1 : p ∣ (2 * n).factorial := hp.dvd_factorial.mpr hle
  have h2 : ¬ p ∣ n.factorial := fun h => by
    have := hp.dvd_factorial.mp h
    omega
  have hmul : (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hc
    simpa [mul_assoc] using hc
  have hdvd : p ∣ (2 * n).choose n * (n.factorial * n.factorial) := by
    rw [hmul]; exact h1
  rcases hp.dvd_mul.mp hdvd with h | h
  · simpa [Nat.centralBinom] using h
  · rcases hp.dvd_mul.mp h with h' | h' <;> exact absurd h' h2

private lemma dyadic_prime_recip_le (j : ℕ) (hj : 1 ≤ j) :
    (∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (2 : ℝ) / (j : ℝ) := by
  set Q := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  set n := 2 ^ j
  have h2n : 2 ^ (j + 1) = 2 * n := by ring
  have hprod_dvd : (∏ p ∈ Q, p) ∣ n.centralBinom := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.prime
    · intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hIoc := Finset.mem_Ioc.mp hmem.1
      rw [h2n] at hIoc
      exact prime_dvd_centralBinom hmem.2 hIoc.1 hIoc.2
  have hcb_pos : 0 < n.centralBinom := Nat.centralBinom_pos n
  have hprod_le : (∏ p ∈ Q, p) ≤ 2 ^ (2 * n) := by
    calc ∏ p ∈ Q, p ≤ n.centralBinom := Nat.le_of_dvd hcb_pos hprod_dvd
      _ ≤ 4 ^ n := Nat.centralBinom_le_four_pow n
      _ = 2 ^ (2 * n) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hpow_le : (2 ^ j) ^ Q.card ≤ ∏ p ∈ Q, p := by
    calc (2 ^ j) ^ Q.card = ∏ _p ∈ Q, (2 ^ j) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ Q, p := by
        apply Finset.prod_le_prod'
        intro p hp
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        omega
  have hcard_mul : j * Q.card ≤ 2 * n := by
    have hpow : 2 ^ (j * Q.card) ≤ 2 ^ (2 * n) := by
      rw [pow_mul]
      exact hpow_le.trans hprod_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ Q, (1 : ℝ) / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        have hp_gt : (n : ℝ) < (p : ℝ) := by exact_mod_cast hIoc.1
        exact one_div_le_one_div_of_le hn_pos (le_of_lt hp_gt)
    _ = (Q.card : ℝ) / (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 : ℝ) / (j : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hj_pos]
        have hR : (j : ℝ) * (Q.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hcard_mul
        linarith

private lemma band_sum_le_three (L m : ℕ) (hm : 2 ≤ m) :
    (∑ j ∈ (Finset.range (L + 1)).filter (fun j => 2 ≤ j ∧ j * m ≤ L ∧ L < (j + 1) * (m + 1)),
      (2 : ℝ) / (j : ℝ)) ≤ 3 := by
  set S := (Finset.range (L + 1)).filter (fun j => 2 ≤ j ∧ j * m ≤ L ∧ L < (j + 1) * (m + 1))
  by_cases hne : S.Nonempty
  · set a := S.min' hne
    set b := S.max' hne
    have ha_mem : a ∈ S := Finset.min'_mem S hne
    have hb_mem : b ∈ S := Finset.max'_mem S hne
    have ha_prop := (Finset.mem_filter.mp ha_mem).2
    have hb_prop := (Finset.mem_filter.mp hb_mem).2
    set S1 := S.filter (fun j => j ≤ a + 1)
    set S2 := S.filter (fun j => a + 2 ≤ j)
    have hS_split : (∑ j ∈ S, (2 : ℝ) / (j : ℝ)) =
        (∑ j ∈ S1, (2 : ℝ) / (j : ℝ)) + (∑ j ∈ S2, (2 : ℝ) / (j : ℝ)) := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2; omega
      have hunion : S1 ∪ S2 = S := by
        ext j
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hle : j ≤ a + 1 <;> [left; right] <;> exact ⟨h, by omega⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hS1_sub : S1 ⊆ {a, a + 1} := by
      intro j hj
      have hjS := (Finset.mem_filter.mp hj).1
      have hjle := (Finset.mem_filter.mp hj).2
      have hja : a ≤ j := Finset.min'_le S j hjS
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hS1_card : S1.card ≤ 2 := (Finset.card_le_card hS1_sub).trans Finset.card_le_two
    have hS1_le : (∑ j ∈ S1, (2 : ℝ) / (j : ℝ)) ≤ 2 := by
      calc ∑ j ∈ S1, (2 : ℝ) / (j : ℝ)
          ≤ ∑ _j ∈ S1, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            have hj2 : 2 ≤ j := ((Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2).1
            have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            rw [div_le_one (by linarith)]
            exact hjR
        _ = (S1.card : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast hS1_card
    have hS2_le : (∑ j ∈ S2, (2 : ℝ) / (j : ℝ)) ≤ 1 := by
      by_cases hS2ne : S2.Nonempty
      · have hab : a + 2 ≤ b := by
          obtain ⟨j, hj⟩ := hS2ne
          have hjS := (Finset.mem_filter.mp hj).1
          have hj2 := (Finset.mem_filter.mp hj).2
          have hjb : j ≤ b := Finset.le_max' S j hjS
          omega
        have hS2_sub : S2 ⊆ Finset.Icc (a + 2) b := by
          intro j hj
          have hjS := (Finset.mem_filter.mp hj).1
          have hj2 := (Finset.mem_filter.mp hj).2
          exact Finset.mem_Icc.mpr ⟨hj2, Finset.le_max' S j hjS⟩
        have hS2_card : S2.card ≤ b - (a + 1) := by
          have hc := Finset.card_le_card hS2_sub
          rw [Nat.card_Icc] at hc
          omega
        have hL_pos : 0 < L := by
          have := hb_prop.2.1
          have := ha_prop.1
          nlinarith
        have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
        have hdiff_mul : (b - (a + 1)) * (m * (m + 1)) ≤ L := by
          have h1 : (a + 1) * (m + 1) ≥ L + 1 := ha_prop.2.2
          have h2 : b * m ≤ L := hb_prop.2.1
          have h3 : (b - (a + 1)) * (m * (m + 1)) + (a + 1) * (m + 1) * m = b * m * (m + 1) := by
            zify [show a + 1 ≤ b by omega]
            ring
          nlinarith
        have hterm : ∀ j ∈ S2, (2 : ℝ) / (j : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ) := by
          intro j hj
          have hj_ge : a + 2 ≤ j := (Finset.mem_filter.mp hj).2
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          rw [div_le_div_iff₀ hj_pos hL_posR]
          have hnat : L ≤ j * (m + 1) := by
            have := ha_prop.2.2
            nlinarith
          have hR : (L : ℝ) ≤ (j : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        calc ∑ j ∈ S2, (2 : ℝ) / (j : ℝ)
            ≤ ∑ _j ∈ S2, 2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ) := Finset.sum_le_sum hterm
          _ = (S2.card : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((b - (a + 1) : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ)) := by
              apply mul_le_mul_of_nonneg_right
              · exact_mod_cast hS2_card
              · positivity
          _ ≤ 1 := by
              rw [mul_div_assoc', div_le_one hL_posR]
              have hR : ((b - (a + 1) : ℕ) : ℝ) * ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ (L : ℝ) := by
                have := (Nat.cast_le (α := ℝ)).mpr hdiff_mul
                push_cast at this ⊢
                linarith
              have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              have hnonneg : 0 ≤ ((b - (a + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
              nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS2ne, Finset.sum_empty]
        norm_num
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    norm_num

theorem solution_aux :
  ∀ ε : ℝ, 0 < ε → ∃ u : ℕ, 2 ≤ u ∧ ∀ B T Y : ℕ,
    3 ≤ B → 1 ≤ T → Y ^ (u + 2) ≤ T →
    (∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
      (2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) ≤ ε := by
  intro ε hε
  have htend : Filter.Tendsto (fun u : ℕ => (9 : ℝ) * (2 / 3 : ℝ) ^ u) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun u : ℕ => (2 / 3 : ℝ) ^ u) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.const_mul 9
  obtain ⟨u0, hu0⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
  refine ⟨max u0 2, le_max_right _ _, ?_⟩
  set u := max u0 2
  have h9le : (9 : ℝ) * (2 / 3 : ℝ) ^ u ≤ ε := le_of_lt (hu0 u (le_max_left _ _))
  intro B T Y hB hT hYT
  set P := (Finset.Ioc B Y).filter Nat.Prime
  set L := Nat.log 2 T
  have h2L_le : 2 ^ L ≤ T := Nat.pow_log_le_self 2 (by omega)
  have hT_lt : T < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) T
  let S : ℕ → Finset ℕ := fun m =>
    (Finset.range (L + 1)).filter (fun j => 2 ≤ j ∧ j * m ≤ L ∧ L < (j + 1) * (m + 1))
  let Q : ℕ → Finset ℕ := fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have hmaps : ∀ p ∈ P,
      Nat.log p T ∈ Finset.Icc (u + 2) L ∧
      Nat.log 2 (p - 1) ∈ S (Nat.log p T) ∧
      p ∈ Q (Nat.log 2 (p - 1)) := by
    intro p hp
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp5 : 5 ≤ p := by
      have hp4 : 4 ≤ p := by omega
      have hne4 : p ≠ 4 := fun h => by rw [h] at hpP; norm_num at hpP
      omega
    set m := Nat.log p T
    set j := Nat.log 2 (p - 1)
    have hm_ge : u + 2 ≤ m := by
      have hpow : p ^ (u + 2) ≤ T := (Nat.pow_le_pow_left hIoc.2 (u + 2)).trans hYT
      exact Nat.le_log_of_pow_le hpP.one_lt hpow
    have hm_le : m ≤ L := by
      have h2m : 2 ^ m < 2 ^ (L + 1) := by
        calc 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hpP.two_le m
          _ ≤ T := Nat.pow_log_le_self p (by omega)
          _ < 2 ^ (L + 1) := hT_lt
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2m
      omega
    have hj_ge : 2 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ p - 1)
    have h2j_lt : 2 ^ j < p := by
      have h1 : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
      omega
    have hp_le_2j1 : p ≤ 2 ^ (j + 1) := by
      have h1 : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
      omega
    have hjm_le : j * m ≤ L := by
      have hpow : 2 ^ (j * m) < 2 ^ (L + 1) := by
        calc 2 ^ (j * m) = (2 ^ j) ^ m := pow_mul 2 j m
          _ ≤ p ^ m := Nat.pow_le_pow_left (le_of_lt h2j_lt) m
          _ ≤ T := Nat.pow_log_le_self p (by omega)
          _ < 2 ^ (L + 1) := hT_lt
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
      omega
    have hj_le_L : j < L + 1 := by
      have : 2 ≤ m := by omega
      nlinarith
    have hL_lt : L < (j + 1) * (m + 1) := by
      have hpow : 2 ^ L < 2 ^ ((j + 1) * (m + 1)) := by
        calc 2 ^ L ≤ T := h2L_le
          _ < p ^ (m + 1) := Nat.lt_pow_succ_log_self hpP.one_lt T
          _ ≤ (2 ^ (j + 1)) ^ (m + 1) := Nat.pow_le_pow_left hp_le_2j1 (m + 1)
          _ = 2 ^ ((j + 1) * (m + 1)) := (pow_mul 2 (j + 1) (m + 1)).symm
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    refine ⟨Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_le_L, hj_ge, hjm_le, hL_lt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h2j_lt, hp_le_2j1⟩, hpP⟩
  -- Group P by m = Nat.log p T, then by j = Nat.log 2 (p - 1)
  have hstep1 :
      (∑ p ∈ P, (2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) ≤
      ∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) *
        ∑ j ∈ S m, ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ) := by
    have hfiber :
        (∑ p ∈ P, (2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) =
        ∑ m ∈ Finset.Icc (u + 2) L,
          ∑ p ∈ P.filter (fun p => Nat.log p T = m), (2 / 3 : ℝ) ^ (m - 2) / (p : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => Nat.log p T)
        (fun p hp => (hmaps p hp).1)]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [hfiber]
    apply Finset.sum_le_sum
    intro m _
    set Pm := P.filter (fun p => Nat.log p T = m)
    have hfactor :
        (∑ p ∈ Pm, (2 / 3 : ℝ) ^ (m - 2) / (p : ℝ)) =
        (2 / 3 : ℝ) ^ (m - 2) * ∑ p ∈ Pm, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _; ring
    rw [hfactor]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hfiber2 :
        (∑ p ∈ Pm, (1 : ℝ) / (p : ℝ)) =
        ∑ j ∈ S m, ∑ p ∈ Pm.filter (fun p => Nat.log 2 (p - 1) = j), (1 : ℝ) / (p : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => Nat.log 2 (p - 1))]
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hlog := (Finset.mem_filter.mp hp).2
      rw [← hlog]
      exact (hmaps p hpP).2.1
    rw [hfiber2]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hpPm := (Finset.mem_filter.mp hp).1
      have hj := (Finset.mem_filter.mp hp).2
      have hpP := (Finset.mem_filter.mp hpPm).1
      rw [← hj]
      exact (hmaps p hpP).2.2
    · intro p _ _; positivity
  have hstep2 :
      (∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) *
        ∑ j ∈ S m, ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ)) ≤
      ∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) * 3 := by
    apply Finset.sum_le_sum
    intro m hm
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hm2 : 2 ≤ m := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    calc ∑ j ∈ S m, ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ)
        ≤ ∑ j ∈ S m, (2 : ℝ) / (j : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj1 : 1 ≤ j := by
            have := ((Finset.mem_filter.mp hj).2).1
            omega
          exact dyadic_prime_recip_le j hj1
      _ ≤ 3 := band_sum_le_three L m hm2
  have hstep3 :
      (∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) * 3) ≤ (9 : ℝ) * (2 / 3 : ℝ) ^ u := by
    by_cases hLu : u + 2 ≤ L
    · set K := L - (u + 2) + 1
      have hreindex :
          (∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) * 3) =
          3 * (2 / 3 : ℝ) ^ u * ∑ r ∈ Finset.range K, (2 / 3 : ℝ) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ => m - (u + 2)) ?_ ?_ ?_ ?_
        · intro m hm
          have := Finset.mem_Icc.mp hm
          exact Finset.mem_range.mpr (by omega)
        · intro m1 hm1 m2 hm2 h
          have := Finset.mem_Icc.mp hm1
          have := Finset.mem_Icc.mp hm2
          omega
        · intro r hr
          refine ⟨u + 2 + r, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩
          have := Finset.mem_range.mp hr
          omega
        · intro m hm
          have := Finset.mem_Icc.mp hm
          rw [show m - 2 = u + (m - (u + 2)) by omega, pow_add]
          ring
      rw [hreindex]
      have hgeom : (∑ r ∈ Finset.range K, (2 / 3 : ℝ) ^ r) ≤ 3 := by
        rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
        have heq : ((2 / 3 : ℝ) ^ K - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℝ) ^ K) := by ring
        rw [heq]
        have hnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ K := by positivity
        linarith
      nlinarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) ^ u by positivity]
    · have hempty : Finset.Icc (u + 2) L = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
  linarith


end OMA.P_Erdos396_erdos_396_R5_H3_R4_H1


open Finset

namespace OMA.E396R5H2

def digitBox (p R : ℕ) : Finset ℕ :=
  (range (p ^ R)).filter fun c => ∀ r ∈ range R, 2 * ((c / p ^ r) % p) < p

lemma eq_of_quotient_remainder {a b p : ℕ} (hq : a / p = b / p)
    (hr : a % p = b % p) : a = b := by
  rw [← Nat.div_add_mod a p, ← Nat.div_add_mod b p, hq, hr]

lemma mem_digitBox_div {c p R : ℕ} (hp : 0 < p) (hc : c < p ^ (R + 1))
    (hd : ∀ r ∈ range R, 2 * (c / p ^ (r + 1) % p) < p) : c / p ∈ digitBox p R := by
  refine mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr ?_), ?_⟩
  · simpa only [pow_succ] using hc
  · intro r hr
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact hd r hr

lemma card_digitBox {p : ℕ} (hp : 0 < p) (R : ℕ) :
    (digitBox p R).card ≤ ((p + 1) / 2) ^ R := by
  induction R with
  | zero => simp [digitBox]
  | succ R ih =>
    have bound : (digitBox p (R + 1)).card ≤ (digitBox p R ×ˢ range ((p + 1) / 2)).card := by
      apply card_le_card_of_injOn (fun c => (c / p, c % p))
      · intro c hc
        obtain ⟨hc, hd⟩ := mem_filter.mp hc
        have h₀ := hd 0 (mem_range.mpr (Nat.succ_pos R))
        simp only [pow_zero, Nat.div_one] at h₀
        exact mem_product.mpr ⟨mem_digitBox_div hp (mem_range.mp hc)
          (fun r hr => hd (r + 1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hr)))),
          mem_range.mpr (by change c % p < (p + 1) / 2; omega)⟩
      · intro a _ b _ h
        exact eq_of_quotient_remainder (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact bound.trans (by simpa only [card_product, card_range, pow_succ] using
      (Nat.mul_le_mul_right ((p + 1) / 2) ih))

end OMA.E396R5H2


namespace OMA.CofactorPrefix

theorem digit_term_le {T p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hT : 1 ≤ T)
    (hlog2 : 2 ≤ Nat.log p T) :
    (((T / p ^ ((Nat.log p T - 2) + 1) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 2) : ℕ) : ℝ) ≤
      2 * (T : ℝ) * ((2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) := by
  set r := Nat.log p T - 2 with hr_def
  have hr2 : r + 2 = Nat.log p T := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hhalf_nat : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
  have hhalf : (((p + 1) / 2 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (p : ℝ) := by
    have hR : (3 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hhalf_nat
    linarith
  have hpow_half : ((((p + 1) / 2) ^ r : ℕ) : ℝ) ≤ (2 / 3 : ℝ) ^ r * (p : ℝ) ^ r := by
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hhalf r
  have hpow_le_T : p ^ (r + 2) ≤ T := by
    rw [hr2]
    exact Nat.pow_log_le_self p (by omega)
  have hpow_le_TR : (p : ℝ) ^ r * (p : ℝ) ≤ (T : ℝ) := by
    have h1 : p ^ r * p ≤ p ^ (r + 2) := by
      rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
      exact Nat.le_mul_of_pos_right (p ^ r * p) (by omega : 0 < p)
    have h2 : p ^ r * p ≤ T := h1.trans hpow_le_T
    exact_mod_cast h2
  have hdiv_le : ((T / p ^ (r + 1) : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ (r + 1) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self T (p ^ (r + 1))
  have hterm1 : ((T / p ^ (r + 1) : ℕ) : ℝ) * ((((p + 1) / 2) ^ r : ℕ) : ℝ) ≤
      (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by
    calc ((T / p ^ (r + 1) : ℕ) : ℝ) * ((((p + 1) / 2) ^ r : ℕ) : ℝ)
        ≤ ((T : ℝ) / (p : ℝ) ^ (r + 1)) * ((2 / 3 : ℝ) ^ r * (p : ℝ) ^ r) :=
          mul_le_mul hdiv_le hpow_half (by positivity) (by positivity)
      _ = (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by
          rw [pow_succ]
          field_simp [ne_of_gt hp_pos]
  have hterm2 : ((((p + 1) / 2) ^ r : ℕ) : ℝ) ≤ (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by
    have hpr : (p : ℝ) ^ r ≤ (T : ℝ) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr hpow_le_TR
    calc ((((p + 1) / 2) ^ r : ℕ) : ℝ)
        ≤ (2 / 3 : ℝ) ^ r * (p : ℝ) ^ r := hpow_half
      _ ≤ (2 / 3 : ℝ) ^ r * ((T : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hpr (by positivity)
      _ = (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by ring
  have hcast :
      (((T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r : ℕ) : ℝ) =
      ((T / p ^ (r + 1) : ℕ) : ℝ) * ((((p + 1) / 2) ^ r : ℕ) : ℝ) +
        ((((p + 1) / 2) ^ r : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast]
  linarith


end OMA.CofactorPrefix

open Finset
open scoped Classical

namespace OMA.CofactorPrefix

noncomputable def bad (M z T p i : ℕ) : Finset ℕ :=
  (range T).filter fun t =>
    (M * (t + (z + 1)) - 1) % p = i ∧
    ∀ j : ℕ, 1 ≤ j →
      2 * (((M * (t + (z + 1)) - 1 - i) / p) % p ^ j) < p ^ j

theorem shifted_congruence_count (M z T q c : ℕ) (hq : q.Coprime M) :
    ((range T).filter (fun t => M * (t + (z + 1)) ≡ c [MOD q])).card ≤ T / q + 1 := by
  classical
  rw [← card_range (T / q + 1)]
  apply card_le_card_of_injOn (fun t => t / q)
  · intro t ht
    have ht' := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro t ht v hv heq
    have he := ((mem_filter.mp ht).2.trans (mem_filter.mp hv).2.symm).cancel_left_of_coprime hq
    have hmod : t % q = v % q := Nat.ModEq.add_right_cancel' (z + 1) he
    have ht' := Nat.mod_add_div t q
    have hv' := Nat.mod_add_div v q
    change t / q = v / q at heq
    rw [heq, hmod] at ht'
    omega

theorem small_digits_mod {p : ℕ} (hp : 0 < p) (w h i : ℕ) (hi : i < h) :
    w % p ^ h / p ^ i % p = w / p ^ i % p := by
  obtain ⟨z, eq⟩ : ∃ z, h = i + (1 + z) := ⟨h - i - 1, by omega⟩
  rw [eq, pow_add, Nat.mod_mul_right_div_self, pow_add, pow_one, Nat.mod_mul_right_mod]

theorem low_digit_of_no_carry {p q : ℕ}
    (h : ∀ j : ℕ, 1 ≤ j → 2 * (q % p ^ j) < p ^ j) (r : ℕ) :
    2 * (q / p ^ r % p) < p := by
  by_contra hn
  have hhi : p ≤ 2 * (q / p ^ r % p) := by omega
  have hmul := Nat.div_mul_le_self (q % (p ^ r * p)) (p ^ r)
  rw [Nat.mod_mul_right_div_self] at hmul
  have hcarry : p ^ (r + 1) ≤ 2 * (q % p ^ (r + 1)) := by
    calc
      p ^ (r + 1) = p ^ r * p := pow_succ p r
      _ ≤ p ^ r * (2 * (q / p ^ r % p)) := Nat.mul_le_mul_left _ hhi
      _ = 2 * ((q / p ^ r % p) * p ^ r) := by ring
      _ ≤ 2 * (q % (p ^ r * p)) := Nat.mul_le_mul_left _ hmul
      _ = 2 * (q % p ^ (r + 1)) := by rw [pow_succ]
  exact (Nat.not_le_of_lt (h (r + 1) (by omega))) hcarry

theorem bad_empty_of_dvd (M z T p i : ℕ) (hM : 1 ≤ M)
    (hi : i + 1 < p) (hpM : p ∣ M) : bad M z T p i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨_, hrem, _⟩ := mem_filter.mp ht
  have hprod : 1 ≤ M * (t + (z + 1)) := by
    have := Nat.le_mul_of_pos_right M (by omega : 0 < t + (z + 1))
    omega
  have hzero : (M * (t + (z + 1))) % p = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpM _)
  have hmod : M * (t + (z + 1)) - 1 ≡ i [MOD p] := by
    change (M * (t + (z + 1)) - 1) % p = i % p
    rw [hrem, Nat.mod_eq_of_lt (by omega : i < p)]
  have heq : (M * (t + (z + 1)) - 1 + 1) % p = (i + 1) % p :=
    hmod.add_right 1
  rw [Nat.sub_add_cancel hprod, hzero, Nat.mod_eq_of_lt hi] at heq
  omega

-- Uses the already-merged digit-box bound by @Hankyone, Apache-2.0.
theorem bad_count (M z T p R i : ℕ) (hp : p.Prime)
    (hpM : ¬ p ∣ M) (hi : i < p) (hiM : i + 1 < M) :
    (bad M z T p i).card ≤
      (T / p ^ (R + 1) + 1) * ((p + 1) / 2) ^ R := by
  classical
  let C := OMA.E396R5H2.digitBox p R
  have hcop : (p ^ (R + 1)).Coprime M :=
    Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.mpr hpM)
  have hsub : bad M z T p i ⊆
      C.biUnion (fun c => (range T).filter fun t =>
        M * (t + (z + 1)) ≡ p * c + (i + 1) [MOD p ^ (R + 1)]) := by
    intro t ht
    obtain ⟨htT, hrem, hfail⟩ := mem_filter.mp ht
    let n := M * (t + (z + 1)) - 1
    let q := (n - i) / p
    have hMle : M ≤ M * (t + (z + 1)) :=
      Nat.le_mul_of_pos_right M (by omega)
    have hin : i ≤ n := by dsimp [n]; omega
    have hdiv : p ∣ n - i := by
      apply (Nat.modEq_iff_dvd' hin).mp
      change i % p = n % p
      rw [Nat.mod_eq_of_lt hi]
      exact hrem.symm
    have heqn : p * q + i = n := by
      dsimp [q]
      rw [Nat.mul_div_cancel' hdiv]
      omega
    have heqprod : p * q + (i + 1) = M * (t + (z + 1)) := by
      dsimp [n] at heqn
      omega
    refine mem_biUnion.mpr ⟨q % p ^ R, ?_, mem_filter.mpr ⟨htT, ?_⟩⟩
    · apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), ?_⟩
      intro r hr
      rw [small_digits_mod hp.pos q R r (mem_range.mp hr)]
      exact low_digit_of_no_carry hfail r
    · have hh := ((Nat.mod_modEq q (p ^ R)).symm.mul_left' p).add_right (i + 1)
      rw [heqprod] at hh
      simpa only [pow_succ'] using hh
  calc
    (bad M z T p i).card ≤
        (C.biUnion fun c => (range T).filter fun t =>
          M * (t + (z + 1)) ≡ p * c + (i + 1) [MOD p ^ (R + 1)]).card := card_le_card hsub
    _ ≤ ∑ c ∈ C, ((range T).filter fun t =>
          M * (t + (z + 1)) ≡ p * c + (i + 1) [MOD p ^ (R + 1)]).card := card_biUnion_le
    _ ≤ ∑ _c ∈ C, (T / p ^ (R + 1) + 1) :=
      sum_le_sum fun c _ => shifted_congruence_count M z T _ _ hcop
    _ = (T / p ^ (R + 1) + 1) * C.card := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
    _ ≤ (T / p ^ (R + 1) + 1) * ((p + 1) / 2) ^ R :=
      Nat.mul_le_mul_left _ (OMA.E396R5H2.card_digitBox hp.pos R)

end OMA.CofactorPrefix

open Finset
open scoped Classical

namespace OMA.CofactorPrefix

theorem prefix_estimate :
  ∀ k D : ℕ, 0 < D → ∃ u : ℕ, 2 ≤ u ∧
    ∀ B M z T Y : ℕ, 3 ≤ B → k + 1 ≤ B → k + 1 < M →
      1 ≤ T → Y ^ (u + 2) ≤ T →
    ∃ E : Finset ℕ, E ⊆ range T ∧ E.card ≤ T / D ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → p ≤ Y →
        ∀ i ≤ k, (M * (t + (z + 1)) - 1) % p = i →
          ∃ j ≥ 1, p ^ j ≤
            2 * (((M * (t + (z + 1)) - 1 - i) / p) % p ^ j) := by
  intro k D hD
  let ε : ℝ := 1 / (2 * ((k + 1 : ℕ) : ℝ) * (D : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨u, hu, htail⟩ := OMA.P_Erdos396_erdos_396_R5_H3_R4_H1.solution_aux ε hε
  refine ⟨u, hu, ?_⟩
  intro B M z T Y hB hkB hkM hT hY
  let P := (Ioc B Y).filter Nat.Prime
  let R : ℕ → ℕ := fun p => Nat.log p T - 2
  let F : ℕ → ℕ := fun p =>
    (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p
  let E := P.biUnion fun p => (range (k + 1)).biUnion fun i => bad M z T p i
  have hcount (p : ℕ) (hp : p ∈ P) (i : ℕ) (hi : i ∈ range (k + 1)) :
      (bad M z T p i).card ≤ F p := by
    have hpP : p.Prime := (mem_filter.mp hp).2
    have hpB : B < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hik : i ≤ k := by have := mem_range.mp hi; omega
    by_cases hdiv : p ∣ M
    · rw [bad_empty_of_dvd M z T p i (by omega) (by omega) hdiv]
      simp
    · exact bad_count M z T p (R p) i hpP hdiv (by omega) (by omega)
  have hcard : E.card ≤ (k + 1) * ∑ p ∈ P, F p := by
    calc
      E.card ≤ ∑ p ∈ P, ((range (k + 1)).biUnion fun i => bad M z T p i).card :=
        card_biUnion_le
      _ ≤ ∑ p ∈ P, (k + 1) * F p := by
        refine sum_le_sum fun p hp => ?_
        calc
          ((range (k + 1)).biUnion fun i => bad M z T p i).card
              ≤ ∑ i ∈ range (k + 1), (bad M z T p i).card := card_biUnion_le
          _ ≤ ∑ _i ∈ range (k + 1), F p := sum_le_sum fun i hi => hcount p hp i hi
          _ = (k + 1) * F p := by simp
      _ = (k + 1) * ∑ p ∈ P, F p := (mul_sum ..).symm
  have hsum : ((∑ p ∈ P, F p : ℕ) : ℝ) ≤ 2 * (T : ℝ) * ε := by
    rw [Nat.cast_sum]
    calc
      (∑ p ∈ P, (F p : ℝ))
          ≤ ∑ p ∈ P, 2 * (T : ℝ) *
            ((2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) := by
        refine sum_le_sum fun p hp => ?_
        have hpP : p.Prime := (mem_filter.mp hp).2
        have hpB : B < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
        have hpY : p ≤ Y := (mem_Ioc.mp (mem_filter.mp hp).1).2
        have hpow : p ^ (u + 2) ≤ T := (Nat.pow_le_pow_left hpY _).trans hY
        have hlog : 2 ≤ Nat.log p T := by
          have := Nat.le_log_of_pow_le hpP.one_lt hpow
          omega
        exact digit_term_le hpP (by omega) hT hlog
      _ = 2 * (T : ℝ) * ∑ p ∈ P,
            ((2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) := (mul_sum ..).symm
      _ ≤ 2 * (T : ℝ) * ε :=
        mul_le_mul_of_nonneg_left (htail B T Y hB hT hY) (by positivity)
  refine ⟨E, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, _, ht⟩ := mem_biUnion.mp ht
    obtain ⟨i, _, ht⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp ht).1
  · apply (Nat.le_div_iff_mul_le hD).mpr
    have hcardR : (E.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) *
        ((∑ p ∈ P, F p : ℕ) : ℝ) := by exact_mod_cast hcard
    have hKD : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
    have hfinal : (E.card : ℝ) * (D : ℝ) ≤ (T : ℝ) := by
      calc
        (E.card : ℝ) * (D : ℝ) ≤
            (((k + 1 : ℕ) : ℝ) * (2 * (T : ℝ) * ε)) * (D : ℝ) :=
          mul_le_mul_of_nonneg_right
            (hcardR.trans (mul_le_mul_of_nonneg_left hsum (by positivity))) hDR.le
        _ = (T : ℝ) := by
          dsimp [ε]
          field_simp [ne_of_gt hKD, ne_of_gt hDR]
    exact_mod_cast hfinal
  · intro t ht htE p hp hBp hpY i hi hmod
    by_contra hn
    push Not at hn
    apply htE
    apply mem_biUnion.mpr
    refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp, hpY⟩, hp⟩, ?_⟩
    apply mem_biUnion.mpr
    refine ⟨i, mem_range.mpr (by omega), ?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr ht, hmod, hn⟩

end OMA.CofactorPrefix

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2.H1 :=
  OMA.CofactorPrefix.prefix_estimate
