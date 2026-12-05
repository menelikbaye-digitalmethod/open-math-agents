import OMAStatements.S_oeis_a306577
import Mathlib

open OMA.S_oeis_a306577

theorem lo_struct (n : ℕ) : ∀ s : ℕ,
    ((∀ i < s, T^[i] n % 2 = 0) ∧ lastOdd n s = 1) ∨
    (∃ t < s, T^[t] n % 2 = 1 ∧ lastOdd n s = T^[t] n ∧ ∀ i, t < i → i < s → T^[i] n % 2 = 0) := by
  intro s
  induction s with
  | zero => left; exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), rfl⟩
  | succ s ih =>
    by_cases hs : T^[s] n % 2 = 1
    · right
      refine ⟨s, by omega, hs, ?_, fun i h1 h2 => by omega⟩
      simp [lastOdd, hs]
    · have hs0 : T^[s] n % 2 = 0 := by omega
      have hl : lastOdd n (s + 1) = lastOdd n s := by simp [lastOdd, hs]
      rcases ih with ⟨h1, h2⟩ | ⟨t, ht, h1, h2, h3⟩
      · left
        refine ⟨fun i hi => ?_, hl.trans h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact h1 i hi
        · subst hi; exact hs0
      · right
        refine ⟨t, by omega, h1, hl.trans h2, fun i hti his => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp his with hi | hi
        · exact h3 i hti hi
        · subst hi; exact hs0

theorem pow2_mod3 (e x : ℕ) (h : 3 * x + 1 = 2 ^ e) : ∃ k : ℕ, x = (4 ^ k - 1) / 3 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' e
  · refine ⟨k, ?_⟩
    rw [pow_mul] at h
    norm_num at h
    omega
  · exfalso
    rw [pow_succ, pow_mul] at h
    norm_num at h
    have : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    omega

theorem hTe (x : ℕ) (h : x % 2 = 0) : T x = x / 2 := by simp [T, h]

theorem hTo (x : ℕ) (h : x % 2 = 1) : T x = 3 * x + 1 := by simp [T, h]

theorem OMA.solution : type_of% @OMA.S_oeis_a306577.main := by
  intro hC n hn
  have h : ∃ j : ℕ, T^[j] n = 1 := hC n hn
  unfold a
  rw [dif_pos h]
  refine ⟨by omega, ?_⟩
  set j := Nat.find h with hj
  have hjs : T^[j] n = 1 := Nat.find_spec h
  rcases lo_struct n j with ⟨-, h2⟩ | ⟨t, ht, h1, h2, h3⟩
  · exact ⟨1, by rw [h2]; norm_num⟩
  · have key : ∀ i, t < i → i ≤ j → T^[i] n * 2 ^ (i - t - 1) = 3 * T^[t] n + 1 := by
      intro i hti hij
      induction i with
      | zero => omega
      | succ i ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hti with hti' | hti'
        · have hev := h3 i hti' (by omega)
          have := ih hti' (by omega)
          rw [Function.iterate_succ_apply', show i + 1 - t - 1 = (i - t - 1) + 1 by omega, pow_succ]
          rw [hTe _ hev]
          rw [← this]
          have : T^[i] n = 2 * (T^[i] n / 2) := by omega
          rw [this]
          rw [Nat.mul_div_cancel_left _ (by norm_num)]
          ring
        · subst hti'
          rw [Function.iterate_succ_apply', show t + 1 - t - 1 = 0 by omega, pow_zero, mul_one]
          rw [hTo _ h1]
    have := key j ht le_rfl
    rw [hjs, one_mul] at this
    obtain ⟨k, hk⟩ := pow2_mod3 _ _ this.symm
    exact ⟨k, by rw [h2, hk]⟩
