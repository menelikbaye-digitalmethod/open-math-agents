import OMAStatements.S_oeis_a401524

open OMA.S_oeis_a401524

private lemma v2_two_mul {n : ℕ} (hn : 0 < n) : v₂ (2 * n) = v₂ n + 1 := by
  unfold v₂
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by decide) hn.ne', padicValNat.self (by decide), add_comm]

private lemma v2_three_mul {n : ℕ} (hn : 0 < n) : v₂ (3 * n) = v₂ n := by
  unfold v₂
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by decide) hn.ne']
  have h3 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  rw [h3, zero_add]

private lemma v2_odd {n : ℕ} (hn : n % 2 = 1) : v₂ n = 0 := by
  unfold v₂
  exact padicValNat.eq_zero_of_not_dvd (by omega)

private lemma value_two_mul {n : ℕ} (hn : 0 < n) : value (2 * n) = mexOne (value n) := by
  have hv := v2_two_mul hn
  have hne1 : 2 * n ≠ 1 := by omega
  have heven : (2 * n) % 2 ≠ 1 := by omega
  by_cases hn1 : n = 1
  · subst hn1
    have h2 : v₂ 2 = 1 := by
      unfold v₂; haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact padicValNat.self (by decide)
    simp [value, mexOne, h2]
  · by_cases hodd : n % 2 = 1
    · have hvn : v₂ n = 0 := v2_odd hodd
      have hv2n : v₂ (2 * n) = 1 := by omega
      have hne_pow : 2 * n ≠ 2 ^ v₂ (2 * n) := by rw [hv2n]; omega
      unfold value mexOne
      rw [if_neg hne1, if_neg heven, if_neg hne_pow, if_neg hn1, if_pos hodd, hv2n]
      have hne0 : 1 + v₂ (n + 1) % 2 ≠ 0 := by omega
      rw [if_neg hne0]
    · have hpow_iff : 2 * n = 2 ^ v₂ (2 * n) ↔ n = 2 ^ v₂ n := by
        rw [hv, pow_succ']
        constructor <;> intro h <;> omega
      by_cases hpow : n = 2 ^ v₂ n
      · have hpow2 : 2 * n = 2 ^ v₂ (2 * n) := hpow_iff.mpr hpow
        unfold value mexOne
        rw [if_neg hne1, if_neg heven, if_pos hpow2, if_neg hn1, if_neg hodd, if_pos hpow, hv]
        split_ifs <;> omega
      · have hpow2 : 2 * n ≠ 2 ^ v₂ (2 * n) := fun h => hpow (hpow_iff.mp h)
        unfold value mexOne
        rw [if_neg hne1, if_neg heven, if_neg hpow2, if_neg hn1, if_neg hodd, if_neg hpow, hv]
        split_ifs <;> omega

private lemma value_le_two (n : ℕ) : value n ≤ 2 := by
  unfold value
  split_ifs <;> omega

private lemma mexTwo_mexOne (y : ℕ) (hy : y ≤ 2) :
    mexTwo (mexOne y) y = if y = 2 then 1 else 2 := by
  unfold mexTwo mexOne
  interval_cases y <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a401524.main := by
  refine ⟨rfl, fun n hn => value_two_mul hn, ?_, ?_⟩
  · intro n hn1 hodd
    obtain ⟨t, ht⟩ := hodd
    set m := (3 * n + 1) / 2
    have hm_pos : 0 < m := by omega
    have h3n1 : 3 * n + 1 = 2 * m := by omega
    rw [h3n1, value_two_mul hm_pos, mexTwo_mexOne (value m) (value_le_two m)]
    have hn_ne1 : n ≠ 1 := by omega
    have hn_mod2 : n % 2 = 1 := by omega
    have hvn : value n = 1 + v₂ (n + 1) % 2 := by
      unfold value; rw [if_neg hn_ne1, if_pos hn_mod2]
    rw [hvn]
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hnp1 : n + 1 = 2 * (2 * k + 1) := by omega
      have hv_np1 : v₂ (n + 1) = 1 := by
        rw [hnp1, v2_two_mul (by omega), v2_odd (by omega)]
      have hm_even : m % 2 ≠ 1 := by omega
      have hvm_ne2 : value m ≠ 2 := by
        unfold value
        rw [if_neg (by omega : m ≠ 1), if_neg hm_even]
        split_ifs <;> omega
      simp [hv_np1, hvm_ne2]
    · have hnp1 : n + 1 = 2 * (2 * (k + 1)) := by omega
      have hv_np1 : v₂ (n + 1) = v₂ (k + 1) + 2 := by
        rw [hnp1, v2_two_mul (by omega), v2_two_mul (by omega)]
      have hm_ne1 : m ≠ 1 := by omega
      have hm_mod2 : m % 2 = 1 := by omega
      have hmp1 : m + 1 = 2 * (3 * (k + 1)) := by omega
      have hv_mp1 : v₂ (m + 1) = v₂ (k + 1) + 1 := by
        rw [hmp1, v2_two_mul (by omega), v2_three_mul (by omega)]
      have hvm : value m = 1 + v₂ (m + 1) % 2 := by
        unfold value; rw [if_neg hm_ne1, if_pos hm_mod2]
      rw [hvm, hv_np1, hv_mp1]
      split_ifs <;> omega
  · intro n
    have hsub : factors n ⊆ {f : Fin n → ℕ | ∀ i, f i ∈ (Finset.range 3 : Set ℕ)} := by
      rintro f ⟨start, rfl⟩ i
      simp only [Finset.coe_range, Set.mem_Iio]
      have := value_le_two (start + 1 + i)
      omega
    have hfin : ({f : Fin n → ℕ | ∀ i, f i ∈ (Finset.range 3 : Set ℕ)}).Finite := by
      have : {f : Fin n → ℕ | ∀ i, f i ∈ (Finset.range 3 : Set ℕ)} =
          Set.univ.pi (fun _ : Fin n => (Finset.range 3 : Set ℕ)) := by
        ext f; simp
      rw [this]
      exact Set.Finite.pi fun _ => Finset.finite_toSet _
    exact hfin.subset hsub
