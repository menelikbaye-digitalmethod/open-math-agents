import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5_H3_R1

-- Proof of Erdos396.erdos_396.R4.H2.R5.H3.R1.H1
-- Credit: @TheBarLab

namespace OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R1_H1Helper


open Finset
open scoped BigOperators

lemma card_filter_mod_eq_le (T q : ℕ) (_hq : 0 < q) (r : ℕ) :
    ((Finset.range T).filter (fun t => t % q = r)).card ≤ T / q + 1 := by
  let f : ℕ → ℕ := fun t => t / q
  have hinj : Set.InjOn f (((Finset.range T).filter (fun t => t % q = r)) : Set ℕ) := by
    intro a ha b hb hab
    have ha_mod : a % q = r := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb_mod : b % q = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    have ha_eq := Nat.div_add_mod a q
    have hb_eq := Nat.div_add_mod b q
    change a / q = b / q at hab
    rw [← ha_eq, ← hb_eq, hab, ha_mod, hb_mod]
  have himg : ((Finset.range T).filter (fun t => t % q = r)).image f ⊆ Finset.range (T / q + 1) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hle : t / q ≤ T / q := Nat.div_le_div_right htT.le
    exact Finset.mem_range.mpr (by dsimp [f]; omega)
  calc
    ((Finset.range T).filter (fun t => t % q = r)).card
        = (((Finset.range T).filter (fun t => t % q = r)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (T / q + 1)).card := Finset.card_le_card himg
    _ = T / q + 1 := Finset.card_range _

lemma card_filter_affine_dvd_le {T M q c : ℕ} (hq : 0 < q) (hcop : Nat.Coprime M q) :
    ((Finset.range T).filter (fun t => q ∣ M * (t + 1) - c ∧ c ≤ M * (t + 1))).card ≤ T / q + 1 := by
  by_cases hne : ((Finset.range T).filter (fun t => q ∣ M * (t + 1) - c ∧ c ≤ M * (t + 1))).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    obtain ⟨_, hd₀, hle₀⟩ := Finset.mem_filter.mp ht₀
    have hsub : (Finset.range T).filter (fun t => q ∣ M * (t + 1) - c ∧ c ≤ M * (t + 1)) ⊆
        (Finset.range T).filter (fun t => t % q = t₀ % q) := by
      intro t ht
      obtain ⟨htT, hd, hle⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨htT, ?_⟩
      have hcong : M * (t + 1) ≡ M * (t₀ + 1) [MOD q] := by
        have h1 : (M * (t + 1) - c) + c = M * (t + 1) := Nat.sub_add_cancel hle
        have h2 : (M * (t₀ + 1) - c) + c = M * (t₀ + 1) := Nat.sub_add_cancel hle₀
        have hc1 : M * (t + 1) - c ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hd
        have hc2 : M * (t₀ + 1) - c ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hd₀
        have ha1 := hc1.add_right c
        have ha2 := hc2.add_right c
        rw [h1, zero_add] at ha1
        rw [h2, zero_add] at ha2
        exact ha1.trans ha2.symm
      have ht1 : t + 1 ≡ t₀ + 1 [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop.symm hcong
      exact Nat.ModEq.add_right_cancel' 1 ht1
    exact (Finset.card_le_card hsub).trans (card_filter_mod_eq_le T q hq (t₀ % q))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

lemma sum_inv_sq_le_rat (B N : ℕ) (hB : 1 ≤ B) :
    ∑ n ∈ Finset.Ioc B N, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / (B : ℚ) := by
  by_cases hBN : B ≤ N
  · have hterm : ∀ n ∈ Finset.Ioc B N,
        (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℚ) - 1 / (n : ℚ) := by
      intro n hn
      have hnB : B < n := (Finset.mem_Ioc.mp hn).1
      have hn2 : 2 ≤ n := by omega
      have hnpos : (0 : ℚ) < (n : ℚ) := by positivity
      have hnm1_cast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hnm1_pos : (0 : ℚ) < (n : ℚ) - 1 := by
        have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
        linarith
      have hdiff : (1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ) = 1 / (((n : ℚ) - 1) * (n : ℚ)) := by
        field_simp [hnm1_pos.ne', hnpos.ne']; ring
      rw [hnm1_cast, hdiff]
      refine div_le_div_of_nonneg_left (by positivity) (mul_pos hnm1_pos hnpos) ?_
      nlinarith
    have htele : ∀ m : ℕ,
        ∑ n ∈ Finset.Ioc B (B + m), (1 / ((n - 1 : ℕ) : ℚ) - 1 / (n : ℚ)) =
          1 / (B : ℚ) - 1 / ((B + m : ℕ) : ℚ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hIoc : Finset.Ioc B (B + (m + 1)) = insert (B + m + 1) (Finset.Ioc B (B + m)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnotmem : B + m + 1 ∉ Finset.Ioc B (B + m) := by simp
        rw [hIoc, Finset.sum_insert hnotmem, ih]
        have hsub : B + m + 1 - 1 = B + m := by omega
        rw [hsub]
        have hadd : B + (m + 1) = B + m + 1 := by omega
        rw [hadd]
        ring
    have hN_eq : N = B + (N - B) := by omega
    calc
      ∑ n ∈ Finset.Ioc B N, (1 : ℚ) / (n : ℚ) ^ 2
          ≤ ∑ n ∈ Finset.Ioc B N, (1 / ((n - 1 : ℕ) : ℚ) - 1 / (n : ℚ)) := Finset.sum_le_sum hterm
      _ = 1 / (B : ℚ) - 1 / (N : ℚ) := by
            conv_lhs => rw [hN_eq]
            rw [htele (N - B), ← hN_eq]
      _ ≤ 1 / (B : ℚ) := by
            have : (0 : ℚ) ≤ 1 / (N : ℚ) := by positivity
            linarith
  · have hemp : Finset.Ioc B N = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

lemma sum_div_sq_le (T B N : ℕ) (hB : 1 ≤ B) :
    ∑ n ∈ Finset.Ioc B N, T / n ^ 2 ≤ T / B := by
  have hBpos : 0 < B := by omega
  suffices hmul : B * ∑ n ∈ Finset.Ioc B N, T / n ^ 2 ≤ T by
    exact (Nat.le_div_iff_mul_le hBpos).mpr (by rw [mul_comm]; exact hmul)
  have hrat : ((B * ∑ n ∈ Finset.Ioc B N, T / n ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) := by
    push_cast
    have hterm : ∀ n ∈ Finset.Ioc B N, ((T / n ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) * ((1 : ℚ) / (n : ℚ) ^ 2) := by
      intro n hn
      have hn_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by
        have : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        positivity
      rw [mul_one_div, le_div_iff₀ hn_pos]
      have hnat : (T / n ^ 2) * n ^ 2 ≤ T := Nat.div_mul_le_self T (n ^ 2)
      exact_mod_cast hnat
    have hsum : (∑ n ∈ Finset.Ioc B N, ((T / n ^ 2 : ℕ) : ℚ)) ≤ (T : ℚ) * (1 / (B : ℚ)) := by
      calc ∑ n ∈ Finset.Ioc B N, ((T / n ^ 2 : ℕ) : ℚ)
          ≤ ∑ n ∈ Finset.Ioc B N, (T : ℚ) * ((1 : ℚ) / (n : ℚ) ^ 2) := Finset.sum_le_sum hterm
        _ = (T : ℚ) * ∑ n ∈ Finset.Ioc B N, (1 : ℚ) / (n : ℚ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (T : ℚ) * (1 / (B : ℚ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le_rat B N hB) (Nat.cast_nonneg T)
    have hBposQ : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hBpos
    calc (B : ℚ) * ∑ n ∈ Finset.Ioc B N, ((T / n ^ 2 : ℕ) : ℚ)
        ≤ (B : ℚ) * ((T : ℚ) * (1 / (B : ℚ))) := mul_le_mul_of_nonneg_left hsum hBposQ.le
      _ = (T : ℚ) := by field_simp
  exact_mod_cast hrat

theorem prime_sq_sieve_tight :
    ∀ k B M T : ℕ, k + 1 < M → 2 ≤ B → k < B →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T)) ∧
        ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
          p ^ 2 ∣ M * (t + 1) - 1 - i → t ∈ bad := by
  classical
  intro k B M T hkM hB2 hkB hsmooth
  let P := (Finset.Ioc B (Nat.sqrt (M * T))).filter Nat.Prime
  let bad_i : ℕ → Finset ℕ := fun i =>
    P.biUnion (fun p => (Finset.range T).filter
      (fun t => p ^ 2 ∣ M * (t + 1) - (i + 1) ∧ i + 1 ≤ M * (t + 1)))
  let bad := (Finset.range (k + 1)).biUnion bad_i
  refine ⟨bad, ?_, ?_⟩
  · have hcard_i : ∀ i ∈ Finset.range (k + 1), (bad_i i).card ≤ T / B + Nat.sqrt (M * T) := by
      intro i _
      calc (bad_i i).card
          ≤ ∑ p ∈ P, ((Finset.range T).filter
              (fun t => p ^ 2 ∣ M * (t + 1) - (i + 1) ∧ i + 1 ≤ M * (t + 1))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P, (T / p ^ 2 + 1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpIoc, hpP⟩ := Finset.mem_filter.mp hp
            have hBp : B < p := (Finset.mem_Ioc.mp hpIoc).1
            have hnd : ¬ p ∣ M := fun hd => not_le_of_gt hBp (hsmooth p hpP hd)
            have hcop : Nat.Coprime M (p ^ 2) :=
              (hpP.coprime_iff_not_dvd.mpr hnd).symm.pow_right 2
            exact card_filter_affine_dvd_le (pow_pos hpP.pos 2) hcop
        _ = (∑ p ∈ P, T / p ^ 2) + P.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ (∑ n ∈ Finset.Ioc B (Nat.sqrt (M * T)), T / n ^ 2) +
              (Finset.Ioc 0 (Nat.sqrt (M * T))).card := by
            refine Nat.add_le_add
              (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
              (Finset.card_le_card fun x hx => ?_)
            have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
            exact Finset.mem_Ioc.mpr ⟨by omega, h1.2⟩
        _ ≤ T / B + Nat.sqrt (M * T) := by
            rw [Nat.card_Ioc, Nat.sub_zero]
            exact Nat.add_le_add_right (sum_div_sq_le T B (Nat.sqrt (M * T)) (by omega)) _
    calc bad.card
        ≤ ∑ i ∈ Finset.range (k + 1), (bad_i i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (T / B + Nat.sqrt (M * T)) := Finset.sum_le_sum hcard_i
      _ = (k + 1) * (T / B + Nat.sqrt (M * T)) := by simp
  · intro t ht i hik p hp hBp hdvd
    have hsub_eq : M * (t + 1) - 1 - i = M * (t + 1) - (i + 1) := by omega
    rw [hsub_eq] at hdvd
    have hle_M : i + 1 < M * (t + 1) := by
      have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      omega
    have hpos : 0 < M * (t + 1) - (i + 1) := by omega
    have hp2_le : p ^ 2 ≤ M * T := by
      have h1 : p ^ 2 ≤ M * (t + 1) - (i + 1) := Nat.le_of_dvd hpos hdvd
      have h2 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M ht
      omega
    have hp_le_sqrt : p ≤ Nat.sqrt (M * T) := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hBp, hp_le_sqrt⟩, hp⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p, hpP, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hdvd, hle_M.le⟩


end OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R1.H1 := by
  intro k B M T hM hB hkB hMp
  obtain ⟨bad, hcard, hcov⟩ := OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R1_H1Helper.prime_sq_sieve_tight k B M T hM hB hkB hMp
  refine ⟨bad, hcard.trans (Nat.mul_le_mul_left (k + 1) (Nat.le_succ _)), hcov⟩
