import OMAStatements.S_oeis_a349823
import Mathlib

open OMA.S_oeis_a349823

theorem OMA.digsum (b m : ℕ) (hb : 2 ≤ b) (hm : m < b * b) :
    (Nat.digits b m).sum = m / b + m % b := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp
  · rw [Nat.digits_def' (by omega) hpos]
    have hq : m / b < b := Nat.div_lt_of_lt_mul hm
    rcases Nat.eq_zero_or_pos (m / b) with h0 | hqpos
    · rw [h0]; simp
    · rw [Nat.digits_of_lt b (m / b) (by omega) hq]
      simp [add_comm]

theorem OMA.step (T s k : ℕ) (hT : 1 ≤ T) (hk : 4 * (T * T) ≤ k)
    (hkt : k + 2 = T * (2 * s + 1)) (hP : P k) : False := by
  have hb4 : 4 * T ≤ 2 * s := by
    by_contra hlt
    have h1 : T * (2 * s + 1) ≤ T * (4 * T) := Nat.mul_le_mul_left _ (by omega)
    have h2 : T * (4 * T) = 4 * (T * T) := by ring
    omega
  obtain ⟨m, hm⟩ := hP (2 * s) (by omega)
  have hE1 : k + 2 = (2 * s) * T + T := by rw [hkt]; ring
  have hlt : m < (2 * s) * (2 * s) := by
    have h1 : T ≤ (2 * s) * T := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (2 * s) * (2 * T) ≤ (2 * s) * (2 * s) := Nat.mul_le_mul_left _ (by omega)
    have h3 : (2 * s) * (2 * T) = (2 * s) * T + (2 * s) * T := by ring
    omega
  rw [OMA.digsum (2 * s) m (by omega) hlt] at hm
  have hE2 := Nat.div_add_mod m (2 * s)
  have hr : m % (2 * s) < 2 * s := Nat.mod_lt _ (by omega)
  generalize m / (2 * s) = c at hm hE2
  generalize m % (2 * s) = r at hm hE2 hr
  rcases Nat.lt_or_ge c T with hcT | hcT
  · rcases Nat.lt_or_ge (c + 1) T with h2 | h2
    · have hB : (2 * s) * (c + 2) ≤ (2 * s) * T := Nat.mul_le_mul_left _ (by omega)
      have hB' : (2 * s) * (c + 2) = (2 * s) * c + 2 * (2 * s) := by ring
      omega
    · have hc : T = c + 1 := by omega
      subst hc
      have hC : (2 * s) * (c + 1) = (2 * s) * c + 2 * s := by ring
      omega
  · have hA : (2 * s) * T ≤ (2 * s) * c := Nat.mul_le_mul_left _ hcT
    omega

theorem OMA.key : ∀ e k : ℕ, P k → 4 ^ e ≤ k → 2 ^ e ∣ k + 2 := by
  intro e
  induction e with
  | zero => intro k _ _; simp
  | succ e ih =>
    intro k hP hk
    have h22 : (4 : ℕ) ^ e = 2 ^ e * 2 ^ e := by
      rw [← mul_pow]; norm_num
    have h4 : (4 : ℕ) ^ (e + 1) = 4 * (2 ^ e * 2 ^ e) := by
      rw [pow_succ, h22]; ring
    have hT : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have h4e : 4 ^ e ≤ k := by
      have : (4 : ℕ) ^ e ≤ 4 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨t, ht⟩ := ih k hP h4e
    rcases Nat.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
    · refine ⟨s, ?_⟩
      rw [ht, hs, pow_succ]; ring
    · exfalso
      rw [hs] at ht
      rw [h4] at hk
      exact OMA.step (2 ^ e) s k hT hk ht hP

theorem OMA.solution : type_of% @OMA.S_oeis_a349823.main := by
  intro hinf e
  refine ⟨4 ^ e + 1, ?_⟩
  intro n hn
  have hmono : StrictMono (Nat.nth P) := Nat.nth_strictMono hinf
  have hP : ∀ j, P (Nat.nth P j) := fun j => Nat.nth_mem_of_infinite hinf j
  have hge : ∀ j, j ≤ Nat.nth P j := fun j => hmono.le_apply
  have h1 : 2 ^ e ∣ A n + 2 := by
    unfold A
    apply OMA.key e _ (hP _)
    have := hge (n - 1)
    omega
  have h2 : 2 ^ e ∣ A (n + 1) + 2 := by
    unfold A
    apply OMA.key e _ (hP _)
    have := hge (n + 1 - 1)
    omega
  unfold a
  have h1' : (2 : ℤ) ^ e ∣ ((A n : ℤ) + 2) := by exact_mod_cast h1
  have h2' : (2 : ℤ) ^ e ∣ ((A (n + 1) : ℤ) + 2) := by exact_mod_cast h2
  have h3 := dvd_sub h2' h1'
  have heq : ((A (n + 1) : ℤ) + 2) - ((A n : ℤ) + 2) = (A (n + 1) : ℤ) - (A n : ℤ) := by ring
  rw [heq] at h3
  exact h3
