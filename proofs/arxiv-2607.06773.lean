import OMAStatements.S_arxiv_2607_06773
import Mathlib

namespace OMA.S_arxiv_2607_06773

private lemma padicValNat_two_pow_two_sub_one {x : ℕ} (hx : 4 ∣ x - 1) (hx1 : 1 < x) :
    ∀ t : ℕ, padicValNat 2 (x ^ (2 ^ t) - 1) = padicValNat 2 (x - 1) + t := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hpow_gt : 1 < x ^ (2 ^ t) := one_lt_pow₀ hx1 (by positivity)
    have hpow_ne : x ^ (2 ^ t) - 1 ≠ 0 := by omega
    have hadd_ne : x ^ (2 ^ t) + 1 ≠ 0 := by omega
    have hfact : x ^ (2 ^ (t + 1)) - 1 = (x ^ (2 ^ t) - 1) * (x ^ (2 ^ t) + 1) := by
      have h1 : 1 ≤ x ^ (2 ^ t) := le_of_lt hpow_gt
      have h2 : 1 ≤ x ^ (2 ^ (t + 1)) := Nat.one_le_pow _ _ (by omega)
      zify [h1, h2]
      rw [pow_succ, mul_two, pow_add]
      ring
    rw [hfact, padicValNat.mul hpow_ne hadd_ne, ih]
    have h4dvd : 4 ∣ x ^ (2 ^ t) - 1 := by
      have h1 : x - 1 ∣ x ^ (2 ^ t) - 1 := by
        have h := Nat.sub_dvd_pow_sub_pow x 1 (2 ^ t)
        simpa using h
      exact dvd_trans hx h1
    have hv_add : padicValNat 2 (x ^ (2 ^ t) + 1) = 1 := by
      obtain ⟨m, hm⟩ := h4dvd
      have heq : x ^ (2 ^ t) + 1 = 2 * (2 * m + 1) := by omega
      rw [heq, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
      have hndvd : ¬ 2 ∣ (2 * m + 1) := by omega
      rw [padicValNat.eq_zero_of_not_dvd hndvd]
    omega

private lemma not_dvd_pow_two_sub_one {r k : ℕ} (hr3 : 3 ≤ r) (hrodd : Odd r)
    (hk : padicValNat 2 (r ^ 2 - 1) ≤ k) :
    ¬ (2 ^ k ∣ r ^ (2 ^ (k - padicValNat 2 (r ^ 2 - 1))) - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 (r ^ 2 - 1)
  have hr2_gt : 1 < r ^ 2 := by nlinarith
  have hr2_sub_ne : r ^ 2 - 1 ≠ 0 := by omega
  have hr2_fact : r ^ 2 - 1 = (r - 1) * (r + 1) := by
    zify [show 1 ≤ r by omega, show 1 ≤ r ^ 2 by omega]
    ring
  rcases eq_or_ne k v with rfl | hne
  · simp only [Nat.sub_self, pow_zero, pow_one]
    have hv_lt : padicValNat 2 (r - 1) < v := by
      have hpos : 0 < padicValNat 2 (r + 1) := by
        apply one_le_padicValNat_of_dvd (by omega)
        rcases hrodd with ⟨m, hm⟩
        exact ⟨m + 1, by omega⟩
      have hmul : v = padicValNat 2 (r - 1) + padicValNat 2 (r + 1) := by
        simp only [v, hr2_fact]
        exact padicValNat.mul (by omega) (by omega)
      omega
    intro hdvd
    have hle := padicValNat_dvd_iff_le (show r - 1 ≠ 0 by omega) (n := v) (p := 2) |>.mp hdvd
    omega
  · have hlt : v < k := lt_of_le_of_ne hk (Ne.symm hne)
    set t := k - v - 1
    have hkt : k - v = t + 1 := by omega
    have h4dvd : 4 ∣ r ^ 2 - 1 := by
      rcases hrodd with ⟨m, hm⟩
      refine ⟨m * (m + 1), ?_⟩
      zify [show 1 ≤ r ^ 2 by omega]
      rw [hm]
      push_cast
      ring
    have hpow_eq : r ^ (2 ^ (k - v)) - 1 = (r ^ 2) ^ (2 ^ t) - 1 := by
      rw [hkt, pow_succ', pow_mul]
    have hval : padicValNat 2 (r ^ (2 ^ (k - v)) - 1) = k - 1 := by
      rw [hpow_eq, padicValNat_two_pow_two_sub_one h4dvd hr2_gt t]
      omega
    intro hdvd
    have hne0 : r ^ (2 ^ (k - v)) - 1 ≠ 0 := by
      have : 1 < r ^ (2 ^ (k - v)) := one_lt_pow₀ (by omega) (by positivity)
      omega
    have hle := (padicValNat_dvd_iff_le hne0 (n := k) (p := 2)).mp hdvd
    omega

lemma solution_aux : ∀ (k r : ℕ) (ℓ A : ℤ), 1 ≤ k → 3 ≤ r → Odd r → Odd ℓ →
    ((Finset.range (2 ^ k)).filter fun n => ℓ * (r : ℤ) ^ n ≡ A [ZMOD 2 ^ k]).card ≤
      2 ^ (padicValNat 2 (r ^ 2 - 1) - 1) := by
  intro k r ℓ A hk hr3 hrodd hℓodd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 (r ^ 2 - 1)
  have hv3 : 3 ≤ v := by
    have h8dvd : 2 ^ 3 ∣ r ^ 2 - 1 := by
      rcases hrodd with ⟨m, hm⟩
      have hev : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
      obtain ⟨s, hs⟩ := hev
      refine ⟨s, ?_⟩
      have : (r : ℤ) ^ 2 - 1 = 4 * ((m : ℤ) * ((m : ℤ) + 1)) := by
        rw [hm]; push_cast; ring
      have hs' : (m : ℤ) * ((m : ℤ) + 1) = 2 * (s : ℤ) := by exact_mod_cast hs
      zify [show 1 ≤ r ^ 2 by nlinarith]
      linarith
    have hne : r ^ 2 - 1 ≠ 0 := by
      have : 9 ≤ r ^ 2 := by nlinarith
      omega
    exact (padicValNat_dvd_iff_le hne (n := 3) (p := 2)).mp h8dvd
  set S : Finset ℕ := (Finset.range (2 ^ k)).filter (fun n => ℓ * (r : ℤ) ^ n ≡ A [ZMOD 2 ^ k])
  by_cases hkv : k ≤ v - 1
  · calc S.card ≤ (Finset.range (2 ^ k)).card := Finset.card_filter_le _ _
      _ = 2 ^ k := Finset.card_range (2 ^ k)
      _ ≤ 2 ^ (v - 1) := Nat.pow_le_pow_right (by norm_num) hkv
  · have hvk : v ≤ k := by omega
    rcases S.eq_empty_or_nonempty with hSempty | hSne
    · rw [hSempty, Finset.card_empty]
      exact Nat.zero_le _
    · set n₀ := S.min' hSne
      have hn₀_mem : n₀ ∈ S := Finset.min'_mem S hSne
      have hn₀_cond : ℓ * (r : ℤ) ^ n₀ ≡ A [ZMOD 2 ^ k] := (Finset.mem_filter.mp hn₀_mem).2
      have : NeZero (2 ^ k) := ⟨by positivity⟩
      have hr_cop : Nat.Coprime r (2 ^ k) := by
        apply Nat.Coprime.pow_right k
        rcases hrodd with ⟨m, hm⟩
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      let u : (ZMod (2 ^ k))ˣ := ZMod.unitOfCoprime r hr_cop
      have hu_val : (u : ZMod (2 ^ k)) = (r : ZMod (2 ^ k)) := ZMod.coe_unitOfCoprime r hr_cop
      have htot : Fintype.card (ZMod (2 ^ k))ˣ = 2 ^ (k - 1) := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two hk]
        ring
      have hord_dvd : orderOf u ∣ 2 ^ (k - 1) := by
        rw [← htot]
        exact orderOf_dvd_card
      obtain ⟨a, _, ha_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
      have hndvd_m : ¬ (orderOf u ∣ 2 ^ (k - v)) := by
        intro hdvd
        have hpow1 : u ^ (2 ^ (k - v)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
        have hpow_zmod : ((r : ZMod (2 ^ k)) ^ (2 ^ (k - v))) = 1 := by
          have := congrArg (Units.val : (ZMod (2 ^ k))ˣ → ZMod (2 ^ k)) hpow1
          simpa [hu_val] using this
        have hsub0 : ((r ^ (2 ^ (k - v)) - 1 : ℕ) : ZMod (2 ^ k)) = 0 := by
          have h1 : 1 ≤ r ^ (2 ^ (k - v)) := Nat.one_le_pow _ _ (by omega)
          rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, hpow_zmod, sub_self]
        have hdvd2k : 2 ^ k ∣ r ^ (2 ^ (k - v)) - 1 :=
          (ZMod.natCast_eq_zero_iff _ _).mp hsub0
        exact not_dvd_pow_two_sub_one hr3 hrodd hvk hdvd2k
      have ha_gt : k - v < a := by
        by_contra hle
        push Not at hle
        apply hndvd_m
        rw [ha_eq]
        exact Nat.pow_dvd_pow 2 hle
      have hstep_dvd : 2 ^ (k - v + 1) ∣ orderOf u := by
        rw [ha_eq]
        exact Nat.pow_dvd_pow 2 (by omega)
      have hdiff_dvd : ∀ n ∈ S, 2 ^ (k - v + 1) ∣ (n - n₀) := by
        intro n hn
        have hn_ge : n₀ ≤ n := Finset.min'_le S n hn
        have hn_cond : ℓ * (r : ℤ) ^ n ≡ A [ZMOD 2 ^ k] := (Finset.mem_filter.mp hn).2
        have hcong : ℓ * (r : ℤ) ^ n ≡ ℓ * (r : ℤ) ^ n₀ [ZMOD 2 ^ k] :=
          hn_cond.trans hn₀_cond.symm
        have hℓ_cop : Nat.Coprime ℓ.natAbs (2 ^ k) := by
          apply Nat.Coprime.pow_right k
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          intro hd
          have h2 : (2 : ℤ) ∣ ℓ := Int.natCast_dvd.mpr hd
          rcases hℓodd with ⟨m, hm⟩
          rcases h2 with ⟨t, ht⟩
          omega
        have hrc : (r : ℤ) ^ n ≡ (r : ℤ) ^ n₀ [ZMOD 2 ^ k] := by
          have hsub : ((2 ^ k : ℕ) : ℤ) ∣ ℓ * ((r : ℤ) ^ n - (r : ℤ) ^ n₀) := by
            have := Int.ModEq.dvd hcong.symm
            simpa [mul_sub] using this
          have hsub_nat : 2 ^ k ∣ ℓ.natAbs * ((r : ℤ) ^ n - (r : ℤ) ^ n₀).natAbs := by
            rw [← Int.natAbs_mul]
            exact Int.natCast_dvd.mp hsub
          have hsub2_nat : 2 ^ k ∣ ((r : ℤ) ^ n - (r : ℤ) ^ n₀).natAbs :=
            hℓ_cop.symm.dvd_of_dvd_mul_left hsub_nat
          have hsub2 : ((2 ^ k : ℕ) : ℤ) ∣ (r : ℤ) ^ n - (r : ℤ) ^ n₀ :=
            Int.natCast_dvd.mpr hsub2_nat
          exact (Int.modEq_iff_dvd.mpr hsub2).symm
        have hrzmod : (r : ZMod (2 ^ k)) ^ n = (r : ZMod (2 ^ k)) ^ n₀ := by
          have h1 := (ZMod.intCast_eq_intCast_iff _ _ (2 ^ k)).mpr hrc
          simpa using h1
        have hu_eq : u ^ n = u ^ n₀ := by
          apply Units.ext
          simpa [hu_val] using hrzmod
        have hu_diff : u ^ (n - n₀) = 1 := by
          have hadd : n₀ + (n - n₀) = n := Nat.add_sub_of_le hn_ge
          rw [← hadd, pow_add] at hu_eq
          exact mul_left_cancel (a := u ^ n₀) (by simpa using hu_eq)
        exact dvd_trans hstep_dvd (orderOf_dvd_of_pow_eq_one hu_diff)
      have hcard_le : S.card ≤ (Finset.range (2 ^ (v - 1))).card := by
        apply Finset.card_le_card_of_injOn (fun n => (n - n₀) / 2 ^ (k - v + 1))
        · intro n hn
          have hn_lt : n < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
          rw [Finset.mem_coe, Finset.mem_range]
          apply Nat.div_lt_of_lt_mul
          have hmul_pow : 2 ^ (k - v + 1) * 2 ^ (v - 1) = 2 ^ k := by
            rw [← pow_add]
            congr 1
            omega
          rw [hmul_pow]
          omega
        · intro n1 hn1 n2 hn2 hdiv
          have h1ge : n₀ ≤ n1 := Finset.min'_le S n1 hn1
          have h2ge : n₀ ≤ n2 := Finset.min'_le S n2 hn2
          have hd1 := hdiff_dvd n1 hn1
          have hd2 := hdiff_dvd n2 hn2
          have heq1 : (n1 - n₀) = 2 ^ (k - v + 1) * ((n1 - n₀) / 2 ^ (k - v + 1)) :=
            (Nat.mul_div_cancel' hd1).symm
          have heq2 : (n2 - n₀) = 2 ^ (k - v + 1) * ((n2 - n₀) / 2 ^ (k - v + 1)) :=
            (Nat.mul_div_cancel' hd2).symm
          dsimp only at hdiv
          have hdiff : n1 - n₀ = n2 - n₀ := by rw [heq1, heq2, hdiv]
          omega
      rwa [Finset.card_range] at hcard_le

end OMA.S_arxiv_2607_06773

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06773.main := OMA.S_arxiv_2607_06773.solution_aux
