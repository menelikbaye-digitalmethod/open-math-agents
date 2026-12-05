import OMAReductions.R_oeis_a067576_R1
import Mathlib

/-!
# Minimality of the starting row `max 1 j` in OEIS A067576

We prove `OMA.R_oeis_a067576_R1.H2`: for every `j : ℕ` and every positive `m` such that
`entry (i + 1) (j + 1) + 1 = 2 * (entry i (j + 1) + 1)` holds for all `i ≥ m`, we have
`max 1 j ≤ m`.

For `j ≤ 1` this follows immediately from `0 < m`. For `j ≥ 2`, if `m < j`, then the recurrence
applies at `i = j - 1`, giving `entry j (j + 1) + 1 = 2 * (entry (j - 1) (j + 1) + 1)`.
However, characterizing all integers `< 2 ^ (j + 1)` with `j` set bits yields
`entry j (j + 1) = 2 ^ (j + 1) - 2`, so `entry j (j + 1) + 1 = 2 ^ (j + 1) - 1` is odd,
contradicting that the right-hand side is even.
-/

open OMA.S_oeis_a067576

namespace A067576H2Proof

private def w (i k : ℕ) : ℕ :=
  2 ^ (i + 1) - 1 - 2 ^ (i - k)

private lemma bitLen_two_mul (a : ℕ) : (2 * a).bitIndices.length = a.bitIndices.length := by
  rw [Nat.bitIndices_two_mul]
  simp

private lemma bitLen_two_mul_add_one (a : ℕ) :
    (2 * a + 1).bitIndices.length = a.bitIndices.length + 1 := by
  rw [Nat.bitIndices_two_mul_add_one]
  simp

private lemma bitLen_pow_sub_one (i : ℕ) : (2 ^ i - 1).bitIndices.length = i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by omega)
    have heq : 2 ^ (i + 1) - 1 = 2 * (2 ^ i - 1) + 1 := by
      rw [pow_succ']
      omega
    rw [heq, bitLen_two_mul_add_one, ih]

private lemma bitLen_le_of_lt_pow :
    ∀ m a : ℕ, a < 2 ^ m →
      a.bitIndices.length ≤ m ∧ (a.bitIndices.length = m → a = 2 ^ m - 1) := by
  intro m
  induction m with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ m ih =>
    intro a ha
    have hdiv : a / 2 < 2 ^ m := by
      rw [pow_succ'] at ha
      omega
    have ⟨hle, heq⟩ := ih (a / 2) hdiv
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · have ha_eq : a = 2 * (a / 2) := by omega
      rw [ha_eq, bitLen_two_mul]
      exact ⟨by omega, fun h => by omega⟩
    · have ha_eq : a = 2 * (a / 2) + 1 := by omega
      rw [ha_eq, bitLen_two_mul_add_one]
      refine ⟨by omega, fun h => ?_⟩
      have hd := heq (by omega)
      have h1pow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [pow_succ']
      omega

private lemma w_lt_pow {i k : ℕ} (_hk : k ≤ i) : w i k < 2 ^ (i + 1) := by
  unfold w
  have h1 : 1 ≤ 2 ^ (i + 1) := Nat.one_le_pow _ 2 (by omega)
  have h2 : 1 ≤ 2 ^ (i - k) := Nat.one_le_pow _ 2 (by omega)
  omega

private lemma w_strictMono {i k₁ k₂ : ℕ} (h12 : k₁ < k₂) (hk₂ : k₂ ≤ i) : w i k₁ < w i k₂ := by
  unfold w
  have hpow1 : 2 ^ (i - k₂) < 2 ^ (i - k₁) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hpow2 : 2 ^ (i - k₁) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow3 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by omega)
  omega

private lemma w_bitLen : ∀ i k : ℕ, k ≤ i → (w i k).bitIndices.length = i := by
  intro i
  induction i with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    unfold w
    simp
  | succ i ih =>
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · unfold w
      have h1 : 1 ≤ 2 ^ (i + 1) := Nat.one_le_pow _ 2 (by omega)
      have heq : 2 ^ (i + 1 + 1) - 1 - 2 ^ (i + 1 - (i + 1)) = 2 * (2 ^ (i + 1) - 1) := by
        rw [Nat.sub_self, pow_zero, pow_succ']
        omega
      rw [heq, bitLen_two_mul, bitLen_pow_sub_one]
    · have hk' : k ≤ i := by omega
      have hsub : i + 1 - k = (i - k) + 1 := by omega
      have hpow1 : 2 ^ (i - k) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : 1 ≤ 2 ^ (i - k) := Nat.one_le_pow _ 2 (by omega)
      have hpow_i : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
      have heq : w (i + 1) k = 2 * w i k + 1 := by
        unfold w
        rw [hsub, pow_succ', pow_succ']
        omega
      rw [heq, bitLen_two_mul_add_one, ih k hk']

private lemma eq_w_of_lt_pow :
    ∀ i a : ℕ, a < 2 ^ (i + 1) → a.bitIndices.length = i → ∃ k ≤ i, a = w i k := by
  intro i
  induction i with
  | zero =>
    intro a ha hlen
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exact ⟨0, le_rfl, by unfold w; norm_num⟩
    · have ha1 : a = 1 := by omega
      subst ha1
      simp at hlen
  | succ i ih =>
    intro a ha hlen
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · have ha_eq : a = 2 * (a / 2) := by omega
      have hdiv_lt : a / 2 < 2 ^ (i + 1) := by
        rw [pow_succ'] at ha
        omega
      have hdiv_len : (a / 2).bitIndices.length = i + 1 := by
        rw [ha_eq, bitLen_two_mul] at hlen
        exact hlen
      have hdiv_eq := (bitLen_le_of_lt_pow (i + 1) (a / 2) hdiv_lt).2 hdiv_len
      refine ⟨i + 1, le_rfl, ?_⟩
      unfold w
      have h1pow : 1 ≤ 2 ^ (i + 1) := Nat.one_le_pow _ 2 (by omega)
      rw [Nat.sub_self, pow_zero, pow_succ']
      omega
    · have ha_eq : a = 2 * (a / 2) + 1 := by omega
      have hdiv_lt : a / 2 < 2 ^ (i + 1) := by
        rw [pow_succ'] at ha
        omega
      have hdiv_len : (a / 2).bitIndices.length = i := by
        rw [ha_eq, bitLen_two_mul_add_one] at hlen
        omega
      obtain ⟨k, hk, hwk⟩ := ih (a / 2) hdiv_lt hdiv_len
      refine ⟨k, by omega, ?_⟩
      have hsub : i + 1 - k = (i - k) + 1 := by omega
      have hpow1 : 2 ^ (i - k) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have h1pow : 1 ≤ 2 ^ (i - k) := Nat.one_le_pow _ 2 (by omega)
      have hpow_i : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
      unfold w at hwk ⊢
      rw [hsub, pow_succ', pow_succ']
      omega

private lemma count_w (i j : ℕ) (hj : j ≤ i) :
    Nat.count (fun a : ℕ => a.bitIndices.length = i) (w i j) = j := by
  classical
  rw [Nat.count_eq_card_filter_range]
  have hEq : (Finset.range (w i j)).filter (fun a : ℕ => a.bitIndices.length = i) =
      (Finset.range j).image (w i) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hlt, hlen⟩
      have ha_lt : a < 2 ^ (i + 1) := lt_trans hlt (w_lt_pow hj)
      obtain ⟨k, hk, rfl⟩ := eq_w_of_lt_pow i a ha_lt hlen
      refine ⟨k, ?_, rfl⟩
      by_contra hge
      have hkj : j ≤ k := by omega
      rcases Nat.eq_or_lt_of_le hkj with rfl | hjk
      · exact lt_irrefl _ hlt
      · exact lt_asymm hlt (w_strictMono hjk hk)
    · rintro ⟨k, hk, rfl⟩
      exact ⟨w_strictMono hk hj, w_bitLen i k (by omega)⟩
  rw [hEq, Finset.card_image_of_injOn]
  · simp
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact ne_of_lt (w_strictMono h (by omega)) heq
    · exact ne_of_gt (w_strictMono h (by omega)) heq

private lemma entry_eq_w {i j : ℕ} (hj : j ≤ i) : entry i (j + 1) = w i j := by
  unfold entry
  rw [Nat.add_sub_cancel]
  have hcount := count_w i j hj
  conv_lhs => rw [← hcount]
  exact Nat.nth_count (p := fun a : ℕ => a.bitIndices.length = i) (w_bitLen i j hj)

end A067576H2Proof

theorem OMA.solution : OMA.R_oeis_a067576_R1.H2 := by
  intro j m hm
  rcases hm with ⟨hmpos, hrec⟩
  by_cases hj : j ≤ 1
  · omega
  · by_contra hlt
    have hmj : m ≤ j - 1 := by omega
    have hstep := hrec (j - 1) hmj
    have hj1 : j - 1 + 1 = j := by omega
    rw [hj1] at hstep
    have he := A067576H2Proof.entry_eq_w (i := j) (j := j) le_rfl
    rw [he] at hstep
    unfold A067576H2Proof.w at hstep
    rw [Nat.sub_self, pow_zero] at hstep
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    have h2j : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    omega
