import OMAStatements.S_oeis_a113049
import Mathlib

-- v₂(C(4n,n)) = s(3n) (binary digit sum) and fuss n (3n+1) = C(4n,n). If fuss n ≡ 2 mod 4 then
-- s(3n) = 1 + v₂(3n+1), which forces 3n + 1 = 2^i + 2^j with j < i; mod 3 both exponents are odd.

namespace OMA.A113049

open OMA.S_oeis_a113049

def s (n : ℕ) : ℕ := (Nat.digits 2 n).sum

lemma s_even (n : ℕ) : s (2 * n) = s n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rfl
  · unfold s
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp

lemma s_odd (n : ℕ) : s (2 * n + 1) = s n + 1 := by
  unfold s
  rw [Nat.digits_def' (by norm_num) (by omega)]
  rw [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]
  simp [add_comm]

lemma s_one (n : ℕ) (h : s n = 1) : ∃ e, n = 2 ^ e := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact absurd h (by simp [s])
      · rw [s_even] at h
        obtain ⟨e, he⟩ := ih m (by omega) h
        exact ⟨e + 1, by rw [pow_succ, ← he]; ring⟩
    · rw [s_odd] at h
      have h0 : s m = 0 := by omega
      have hm : m = 0 := by
        by_contra hm
        have hp : ∀ k, k ≠ 0 → s k ≠ 0 := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ihk =>
            intro hk
            rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
            · rw [s_even]; exact ihk q (by omega) (by omega)
            · rw [s_odd]; omega
        exact hp m hm h0
      exact ⟨0, by simp [hm]⟩

lemma shape (m : ℕ) (h : s m = 1 + padicValNat 2 (m + 1)) : ∃ i j, j < i ∧ m + 1 = 2 ^ i + 2 ^ j := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · rw [padicValNat.eq_zero_of_not_dvd (by omega)] at h
      obtain ⟨e, he⟩ := s_one _ h
      refine ⟨e, 0, ?_, by rw [he]; simp⟩
      rcases Nat.eq_zero_or_pos e with rfl | h
      · simp at he
      · exact h
    · rw [s_odd, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, padicValNat.mul (by norm_num) (by omega),
        padicValNat.self (by norm_num)] at h
      obtain ⟨i, j, hij, e⟩ := ih q (by omega) (by omega)
      exact ⟨i + 1, j + 1, by omega, by rw [show 2 * q + 1 + 1 = 2 * (q + 1) by ring, e]; ring⟩

lemma fuss_mul (n : ℕ) : fuss n * (3 * n + 1) = (4 * n).choose n := by
  unfold fuss
  apply Nat.div_mul_cancel
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := Nat.choose_succ_right_eq (4 * (k + 1)) k
    rw [show 4 * (k + 1) - k = 3 * (k + 1) + 1 by omega] at h
    have hc : Nat.Coprime (3 * (k + 1) + 1) (k + 1) := by
      rw [Nat.coprime_mul_right_add_left]
      exact Nat.coprime_one_left _
    exact hc.dvd_of_dvd_mul_right ⟨_, by rw [h]; ring⟩

lemma jac_eq (k : ℕ) : 3 * jac (2 * k) + 1 = 4 ^ k ∧ 3 * jac (2 * k + 1) = 2 * 4 ^ k + 1 := by
  induction k with
  | zero => simp [jac]
  | succ k ih =>
    have e1 : jac (2 * (k + 1)) = jac (2 * k + 1) + 2 * jac (2 * k) := rfl
    have e2 : jac (2 * (k + 1) + 1) = jac (2 * (k + 1)) + 2 * jac (2 * k + 1) := rfl
    rw [e2, e1, pow_succ]
    omega

lemma two_pow_mod (e : ℕ) : 2 ^ e % 3 = if e % 2 = 0 then 1 else 2 := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]

end OMA.A113049

open OMA.A113049 OMA.S_oeis_a113049 in
theorem OMA.solution : type_of% @OMA.S_oeis_a113049.main := by
  intro n hn
  have hf0 : fuss n ≠ 0 := fun h => by rw [h] at hn; omega
  have hv : padicValNat 2 (fuss n) = 1 := by
    obtain ⟨q, hq⟩ : ∃ q, fuss n = 2 * (2 * q + 1) := ⟨fuss n / 4, by omega⟩
    rw [hq, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
      padicValNat.eq_zero_of_not_dvd (by omega)]
  have h1 := congrArg (padicValNat 2) (fuss_mul n)
  rw [padicValNat.mul hf0 (by omega), hv] at h1
  have h2 := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) (k := n) (n := 4 * n) (by omega)
  rw [show 4 * n - n = 3 * n by omega] at h2
  have h3 : s (4 * n) = s n := by rw [show 4 * n = 2 * (2 * n) by ring, s_even, s_even]
  change (2 - 1) * _ = s n + s (3 * n) - s (4 * n) at h2
  rw [h3, ← h1] at h2
  obtain ⟨i, j, hij, e⟩ := shape (3 * n) (by omega)
  have m1 := two_pow_mod i
  have m2 := two_pow_mod j
  have hi : i % 2 = 1 := by
    by_contra h
    rw [if_pos (by omega)] at m1
    split_ifs at m2 <;> omega
  have hj : j % 2 = 1 := by
    by_contra h
    rw [if_pos (by omega)] at m2
    split_ifs at m1 <;> omega
  obtain ⟨J, rfl⟩ : ∃ J, j = 2 * J + 1 := ⟨j / 2, by omega⟩
  obtain ⟨I, rfl⟩ : ∃ I, i = 2 * I + 3 := ⟨(i - 3) / 2, by omega⟩
  refine ⟨I, J, by omega, ?_⟩
  unfold triangle
  rw [if_pos (by omega)]
  have j1 := (jac_eq (I + 1)).2
  have j2 := (jac_eq J).1
  rw [show 2 * (I + 1) + 1 = 2 * I + 3 by ring] at j1
  have p1 : 2 ^ (2 * I + 3) = 2 * 4 ^ (I + 1) := by
    rw [show 2 * I + 3 = 2 * (I + 1) + 1 by ring, pow_succ, pow_mul]; ring
  have p2 : 2 ^ (2 * J + 1) = 2 * 4 ^ J := by rw [pow_succ, pow_mul]; ring
  omega
