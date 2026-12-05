import OMAStatements.S_oeis_a110037
import Mathlib

namespace OMA.S_oeis_a110037

theorem c_two (m : ℕ) : c (m + 2) = if (m + 2) % 2 = 0 then c (m + 1) + c ((m + 2) / 2) - 1
    else c (m + 1) + 1 := by
  rw [c]

theorem c_pos : ∀ n, 1 ≤ c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [c]
    | 1 => simp [c]
    | m + 2 =>
      rw [c_two]
      have h1 := ih (m + 1) (by omega)
      have h2 := ih ((m + 2) / 2) (by omega)
      split_ifs <;> omega

theorem c_odd (k : ℕ) (hk : 1 ≤ k) : c (2 * k + 1) = c (2 * k) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, c_two]
  have : ¬ (2 * m + 1 + 2) % 2 = 0 := by omega
  rw [if_neg this]
  congr 1

theorem c_even (k : ℕ) (hk : 1 ≤ k) : c (2 * k) = c (2 * k - 1) + c k - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (m + 1) = (2 * m) + 2 by ring, c_two]
  have h : (2 * m + 2) % 2 = 0 := by omega
  rw [if_pos h]
  have e1 : 2 * m + 2 - 1 = 2 * m + 1 := by omega
  have e2 : (2 * m + 2) / 2 = m + 1 := by omega
  rw [e1, e2]

theorem c_rec (k : ℕ) (hk : 1 ≤ k) : c (2 * k + 1) = c (2 * k - 1) + c k := by
  have h1 := c_odd k hk
  have h2 := c_even k hk
  have := c_pos (2 * k - 1)
  have := c_pos k
  omega

theorem t_A (n : ℕ) (h : n % 4 = 2) : t n = 0 := by
  rw [t]; simp [show ¬ n ≤ 1 by omega, h]

theorem t_B (n : ℕ) (h : n % 4 = 0) (h4 : 4 ≤ n) : t n = 1 := by
  rw [t]; simp [show ¬ n ≤ 1 by omega, show ¬ n % 4 = 2 by omega, h]

theorem t_C (n : ℕ) (h : n % 8 = 7) : t n = 0 := by
  rw [t]; simp [show ¬ n ≤ 1 by omega, show ¬ n % 4 = 2 by omega, show ¬ n % 4 = 0 by omega, h]

theorem t_D (n : ℕ) (h : n % 8 = 3) : t n = 1 := by
  rw [t]; simp [show ¬ n ≤ 1 by omega, show ¬ n % 4 = 2 by omega, show ¬ n % 4 = 0 by omega,
    show ¬ n % 8 = 7 by omega, h]

theorem t_E (n : ℕ) (h : n % 16 = 13) : t n = 0 := by
  rw [t]; simp [show ¬ n ≤ 1 by omega, show ¬ n % 4 = 2 by omega, show ¬ n % 4 = 0 by omega,
    show ¬ n % 8 = 7 by omega, show ¬ n % 8 = 3 by omega, h]

theorem t_F (n : ℕ) (h : n % 16 = 5) : t n = 1 := by
  rw [t]; simp [show ¬ n ≤ 1 by omega, show ¬ n % 4 = 2 by omega, show ¬ n % 4 = 0 by omega,
    show ¬ n % 8 = 7 by omega, show ¬ n % 8 = 3 by omega, show ¬ n % 16 = 13 by omega, h]

theorem t_G (n : ℕ) (h : n % 8 = 1) (h9 : 9 ≤ n) : t n = t (n / 2 + 1) := by
  rw [t]; simp [show ¬ n ≤ 1 by omega, show ¬ n % 4 = 2 by omega, show ¬ n % 4 = 0 by omega,
    show ¬ n % 8 = 7 by omega, show ¬ n % 8 = 3 by omega, show ¬ n % 16 = 13 by omega,
    show ¬ n % 16 = 5 by omega]

theorem t_le : ∀ n, t n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n ≤ 1
    · rw [t]; simp [h1]
    by_cases h2 : n % 4 = 2
    · rw [t_A n h2]; omega
    by_cases h3 : n % 4 = 0
    · rw [t_B n h3 (by omega)]
    by_cases h4 : n % 8 = 7
    · rw [t_C n h4]; omega
    by_cases h5 : n % 8 = 3
    · rw [t_D n h5]
    by_cases h6 : n % 16 = 13
    · rw [t_E n h6]; omega
    by_cases h7 : n % 16 = 5
    · rw [t_F n h7]
    rw [t_G n (by omega) (by omega)]
    exact ih _ (by omega)

theorem V (k : ℕ) (hk : 4 ≤ k) : (t (2 * k - 1) + t (2 * k + 1) + t k + t (k + 1)) % 2 = 1 := by
  have hl := t_le (k + 1)
  have hl2 := t_le (k + 1 + 0)
  have hm : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
  rcases hm with h | h | h | h | h | h | h | h
  · rw [t_C (2 * k - 1) (by omega), t_G (2 * k + 1) (by omega) (by omega),
      show (2 * k + 1) / 2 + 1 = k + 1 by omega, t_B k (by omega) (by omega)]
    omega
  · by_cases hk5 : 5 ≤ k
    · rw [t_G (2 * k - 1) (by omega) (by omega), show (2 * k - 1) / 2 + 1 = k by omega,
        t_D (2 * k + 1) (by omega), t_A (k + 1) (by omega)]
      omega
    · omega
  · rw [t_D (2 * k - 1) (by omega), t_F (2 * k + 1) (by omega), t_A k (by omega),
      t_D (k + 1) (by omega)]
  · rw [t_F (2 * k - 1) (by omega), t_C (2 * k + 1) (by omega), t_D k (by omega),
      t_B (k + 1) (by omega) (by omega)]
  · rw [t_C (2 * k - 1) (by omega), t_G (2 * k + 1) (by omega) (by omega),
      show (2 * k + 1) / 2 + 1 = k + 1 by omega, t_B k (by omega) (by omega)]
    omega
  · rw [t_G (2 * k - 1) (by omega) (by omega), show (2 * k - 1) / 2 + 1 = k by omega,
      t_D (2 * k + 1) (by omega), t_A (k + 1) (by omega)]
    omega
  · rw [t_D (2 * k - 1) (by omega), t_E (2 * k + 1) (by omega), t_A k (by omega),
      t_C (k + 1) (by omega)]
  · rw [t_E (2 * k - 1) (by omega), t_C (2 * k + 1) (by omega), t_C k (by omega),
      t_B (k + 1) (by omega) (by omega)]

def W (n : ℕ) : Prop := c n % 2 = (t n + t (n + 1)) % 2

theorem t_ev (k : ℕ) (hk : 1 ≤ k) : (t (2 * k) + t (2 * k + 2)) = 1 := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · -- k = 2j
    have : 2 * (2 * j) % 4 = 0 := by omega
    rw [t_B (2 * (2 * j)) this (by omega), t_A (2 * (2 * j) + 2) (by omega)]
  · rw [t_A (2 * (2 * j + 1)) (by omega), t_B (2 * (2 * j + 1) + 2) (by omega) (by omega)]

theorem R : ∀ k, 1 ≤ k → W (2 * k + 1) ∧ W (2 * k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases h4 : k ≤ 3
    · interval_cases k <;> refine ⟨?_, ?_⟩ <;> simp [W, c, t]
    · have hk4 : 4 ≤ k := by omega
      have hodd : W (2 * k + 1) := by
        have r1 := (ih (k - 1) (by omega) (by omega)).1
        have e : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
        rw [e] at r1
        have rk : W k := by
          rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
          · exact (ih j (by omega) (by omega)).2
          · exact (ih j (by omega) (by omega)).1
        have hc := c_rec k (by omega)
        have hv := V k hk4
        have hte := t_ev k (by omega)
        unfold W at r1 rk ⊢
        have e2 : 2 * k - 1 + 1 = 2 * k := by omega
        rw [e2] at r1
        rw [hc, show 2 * k + 1 + 1 = 2 * k + 2 from rfl]
        omega
      refine ⟨hodd, ?_⟩
      have hc := c_odd k (by omega)
      have hte := t_ev k (by omega)
      unfold W at hodd ⊢
      rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl] at hodd
      omega

end OMA.S_oeis_a110037

theorem OMA.solution : type_of% @OMA.S_oeis_a110037.main := by
  intro n hn
  have hW : OMA.S_oeis_a110037.W n := by
    rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
    · exact (OMA.S_oeis_a110037.R j (by omega)).2
    · exact (OMA.S_oeis_a110037.R j (by omega)).1
  unfold OMA.S_oeis_a110037.W at hW
  have hl0 := OMA.S_oeis_a110037.t_le n
  have hl1 := OMA.S_oeis_a110037.t_le (n + 1)
  unfold OMA.S_oeis_a110037.a
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · have e : n / 2 = 2 * (n / 4) := by omega
    have := OMA.S_oeis_a110037.t_B n h (by omega)
    rw [e, pow_mul]; simp
    omega
  · have e : n / 2 = 2 * (n / 4) := by omega
    have := OMA.S_oeis_a110037.t_A (n + 1) (by omega)
    rw [e, pow_mul]; simp
    omega
  · have e : n / 2 = 2 * (n / 4) + 1 := by omega
    have := OMA.S_oeis_a110037.t_A n h
    rw [e, pow_succ, pow_mul]; simp
    omega
  · have e : n / 2 = 2 * (n / 4) + 1 := by omega
    have := OMA.S_oeis_a110037.t_B (n + 1) (by omega) (by omega)
    rw [e, pow_succ, pow_mul]; simp
    omega
