import OMAStatements.S_oeis_a182187
import Mathlib

open OMA.S_oeis_a182187

theorem a182187_xd (x y : ℕ) : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
  conv_lhs => rw [← Nat.bit_decide_mod_two_eq_one_shiftRight_one x,
    ← Nat.bit_decide_mod_two_eq_one_shiftRight_one y]
  rw [Nat.xor_bit, Nat.bit_div_two, Nat.shiftRight_one, Nat.shiftRight_one]

theorem a182187_ps (x : ℕ) : (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x / 2)).sum := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [Nat.digits_def' (by norm_num) hx, List.sum_cons]

theorem a182187_step (m n : ℕ) : D m n = (m + n) % 2 + D (m / 2) (n / 2) := by
  unfold D
  rw [a182187_ps, a182187_xd, Nat.xor_mod_two_eq]

theorem a182187_self (x : ℕ) : D x x = 0 := by
  unfold D; simp

theorem a182187_eq : ∀ s A B : ℕ, A + B = s → D A B = 0 → A = B := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro A B hs h
    rw [a182187_step] at h
    rcases Nat.eq_zero_or_pos (A + B) with h0 | h0
    · omega
    have h1 := ih (A / 2 + B / 2) (by omega) (A / 2) (B / 2) rfl (by omega)
    omega

theorem a182187_exp (m n : ℕ) : D m n = (m + n) % 2 + (m / 2 + n / 2) % 2 + (m / 4 + n / 4) % 2
    + D (m / 8) (n / 8) := by
  rw [a182187_step, a182187_step (m / 2), a182187_step (m / 2 / 2)]
  have e1 : m / 2 / 2 = m / 4 := by omega
  have e2 : n / 2 / 2 = n / 4 := by omega
  have e3 : m / 4 / 2 = m / 8 := by omega
  have e4 : n / 4 / 2 = n / 8 := by omega
  rw [e1, e2, e3, e4]
  omega

theorem a182187_low (m n : ℕ) (h : m / 8 = n / 8) :
    D m n = (m + n) % 2 + (m / 2 + n / 2) % 2 + (m / 4 + n / 4) % 2 := by
  rw [a182187_exp, h, a182187_self]; omega

theorem a182187_D8 (q a b : ℕ) (ha : a < 8) (hb : b < 8) : D (8 * q + a) (8 * q + b) = D a b := by
  rw [a182187_low _ _ (by omega), a182187_low a b (by omega)]
  omega

theorem a182187_Dv (a b : ℕ) (ha : a < 8) (hb : b < 8) :
    D a b = (a + b) % 2 + (a / 2 + b / 2) % 2 + (a / 4 + b / 4) % 2 :=
  a182187_low a b (by omega)

theorem a182187_bad (q a b : ℕ) (hab : a < b) (hb : b < 8) (h2 : D a b = 2)
    (hno : ∀ c, a < c → c < b → D a c ≠ 2) : ¬ S 2 (8 * q + b) := by
  intro hS
  obtain ⟨h, h1, h2', h3⟩ := hS (8 * q + a) (by omega)
    (by rw [a182187_D8 _ _ _ (by omega) hb, h2]) (by rw [a182187_D8 _ _ _ (by omega) hb, h2])
  obtain ⟨c, rfl⟩ : ∃ c, h = 8 * q + c := ⟨h - 8 * q, by omega⟩
  rw [a182187_D8 _ _ _ (by omega) (by omega), a182187_D8 _ _ _ (by omega) hb, h2] at h3
  exact hno c (by omega) (by omega) h3

theorem a182187_good (q m : ℕ) (hm : m < 8 * q + 1)
    (hD : D m (8 * q + 1) = 2) : ∃ h, m < h ∧ h < 8 * q + 1 ∧ D m h = 2 := by
  have hE := a182187_exp m (8 * q + 1)
  have hn8 : (8 * q + 1) / 8 = q := by omega
  rw [hn8] at hE
  have hpos : m / 8 = q ∨ 1 ≤ D (m / 8) q := by
    by_cases h0 : D (m / 8) q = 0
    · exact Or.inl (a182187_eq _ _ _ rfl h0)
    · exact Or.inr (by omega)
  have hlow : m / 8 < q ∧ (m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5) := by
    rcases hpos with hab | hab
    · rw [hab, a182187_self] at hE
      generalize D m (8 * q + 1) = X at hE hD
      omega
    · have hne : m / 8 ≠ q := fun e => by rw [e, a182187_self] at hab; omega
      generalize D m (8 * q + 1) = X at hE hD
      generalize D (m / 8) q = Y at hE hab
      omega
  obtain ⟨hlt, hr8⟩ := hlow
  obtain ⟨A, r, hr, rfl⟩ : ∃ A r, r < 8 ∧ m = 8 * A + r := ⟨m / 8, m % 8, by omega, by omega⟩
  have hA : (8 * A + r) / 8 = A := by omega
  have hr' : (8 * A + r) % 8 = r := by omega
  rw [hA] at hlt
  rw [hr'] at hr8
  rcases hr8 with rfl | rfl | rfl | rfl
  · exact ⟨8 * A + 3, by omega, by omega, by rw [a182187_D8 _ _ _ (by omega) (by omega), a182187_Dv _ _ (by omega) (by omega)]⟩
  · exact ⟨8 * A + 7, by omega, by omega, by rw [a182187_D8 _ _ _ (by omega) (by omega), a182187_Dv _ _ (by omega) (by omega)]⟩
  · exact ⟨8 * A + 5, by omega, by omega, by rw [a182187_D8 _ _ _ (by omega) (by omega), a182187_Dv _ _ (by omega) (by omega)]⟩
  · exact ⟨8 * A + 6, by omega, by omega, by rw [a182187_D8 _ _ _ (by omega) (by omega), a182187_Dv _ _ (by omega) (by omega)]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a182187.main := by
  intro n hodd h3
  rw [show (2 : ℕ) ^ (2 * 2 - 1) = 8 by norm_num]
  obtain ⟨q, b, hb, rfl⟩ : ∃ q b, b < 8 ∧ n = 8 * q + b := ⟨n / 8, n % 8, by omega, by omega⟩
  obtain ⟨r, hr⟩ := hodd
  constructor
  · intro hS
    have hc : b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨q, by ring⟩
    · exact absurd hS (a182187_bad q 0 3 (by omega) (by omega)
        (by rw [a182187_Dv _ _ (by omega) (by omega)])
        (fun c (h1 : 0 < c) (h2 : c < 3) => by
          rw [a182187_Dv _ _ (by omega) (by omega)]
          interval_cases c <;> simp))
    · exact absurd hS (a182187_bad q 3 5 (by omega) (by omega)
        (by rw [a182187_Dv _ _ (by omega) (by omega)])
        (fun c (h1 : 3 < c) (h2 : c < 5) => by
          rw [a182187_Dv _ _ (by omega) (by omega)]
          interval_cases c <;> simp))
    · exact absurd hS (a182187_bad q 4 7 (by omega) (by omega)
        (by rw [a182187_Dv _ _ (by omega) (by omega)])
        (fun c (h1 : 4 < c) (h2 : c < 7) => by
          rw [a182187_Dv _ _ (by omega) (by omega)]
          interval_cases c <;> simp))
  · rintro ⟨t, ht⟩
    have hb1 : b = 1 := by omega
    have hqt : q = t := by omega
    subst hb1 hqt
    intro m hm hD1 hD2
    have hD : D m (8 * q + 1) = 2 := by omega
    rw [hD]
    exact a182187_good q m hm hD
