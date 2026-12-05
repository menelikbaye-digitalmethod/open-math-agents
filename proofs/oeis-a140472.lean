import OMAStatements.S_oeis_a140472

namespace OMA.P_a140472

open OMA.S_oeis_a140472

def g (n : ℕ) : ℕ := if n = 0 then 0 else (n + 2 ^ padicValNat 2 n) / 2

lemma g_odd (k : ℕ) : g (2 * k + 1) = k + 1 := by
  simp only [g, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * k + 1), pow_zero]
  split_ifs <;> omega

lemma g_even (k : ℕ) (hk : 0 < k) : g (2 * k) = 2 * g k := by
  have h : padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num), add_comm]
  have h1 := pow_padicValNat_dvd (p := 2) (n := k)
  have h2 := pow_succ_padicValNat_not_dvd (p := 2) hk.ne'
  simp only [g, h]
  rw [if_neg (by omega), if_neg (by omega), pow_succ]
  generalize padicValNat 2 k = v at *
  obtain ⟨o, rfl⟩ := h1
  have : ¬ 2 ∣ o := fun ⟨c, hc⟩ => h2 ⟨c, by rw [hc, pow_succ]; ring⟩
  have : 2 ∣ 2 ^ v * o + 2 ^ v := by rw [← mul_add_one]; exact Dvd.dvd.mul_left (by omega) _
  omega

lemma g_pos (n : ℕ) (hn : 0 < n) : 0 < g n := by
  simp only [g, if_neg (by omega : n ≠ 0)]
  have : 0 < 2 ^ padicValNat 2 n := by positivity
  omega

lemma g_le (n : ℕ) : g n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [g]
      · rw [g_even k hk]; have := ih k (by omega); omega
    · rw [g_odd]; omega

lemma g_rec (n : ℕ) (hn : 2 ≤ n) : g n = g (n - g (n - 1)) + g (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, g_odd, g_even k (by omega),
      show 2 * k - (k - 1 + 1) = k by omega, show 2 * k / 2 = k by omega]
    ring
  · have hk : 0 < k := by omega
    have := g_le k
    have := g_pos k hk
    rw [show 2 * k + 1 - 1 = 2 * k by omega, g_even k hk, show (2 * k + 1) / 2 = k by omega, g_odd,
      show 2 * k + 1 - 2 * g k = 2 * (k - g k) + 1 by omega, g_odd]
    omega

lemma eq_g (f : ℕ → ℕ) (hf : IsA140472 f) : ∀ n, f n = g n := by
  obtain ⟨h0, h1, hr⟩ := hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simp [h0, g]
      · rw [h1]; simp [g]
    · rw [hr n h, g_rec n h, ih (n - 1) (by omega)]
      have := g_pos (n - 1) (by omega)
      rw [ih (n - g (n - 1)) (by omega), ih (n / 2) (by omega)]

end OMA.P_a140472

open OMA.P_a140472 in
theorem OMA.solution : type_of% @OMA.S_oeis_a140472.main :=
  ⟨⟨g, by simp [g], by simp [g], g_rec⟩, fun f hf n hn => by rw [eq_g f hf n, g, if_neg (by omega)]⟩
