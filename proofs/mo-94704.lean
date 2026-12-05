import OMAStatements.S_mo_94704
import Mathlib

open OMA.S_mo_94704

namespace M1_94704

lemma s_step (d y : ℕ) (hd : d < 10) : s (d + 10 * y) = d + s y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp [s]
    · simp only [s, mul_zero, add_zero]
      rw [Nat.digits_of_lt 10 d (by omega) hd]; simp
  · simp only [s]
    rw [Nat.digits_add 10 (by norm_num) d y hd (Or.inr (by omega))]
    simp

lemma s_concat (k : ℕ) : ∀ m x : ℕ, m < 10 ^ k → s (m + 10 ^ k * x) = s m + s x := by
  induction k with
  | zero => intro m x hm; simp at hm; subst hm; simp [s]
  | succ k ih =>
    intro m x hm
    have h1 : m + 10 ^ (k + 1) * x = m % 10 + 10 * (m / 10 + 10 ^ k * x) := by
      rw [pow_succ]; have := Nat.mod_add_div m 10; nlinarith
    have h2 : m = m % 10 + 10 * (m / 10) := (Nat.mod_add_div m 10).symm
    have h3 : m / 10 < 10 ^ k := by
      rw [pow_succ] at hm; omega
    rw [h1, s_step _ _ (Nat.mod_lt _ (by norm_num)), ih _ _ h3]
    conv_rhs => rw [h2, s_step _ _ (Nat.mod_lt _ (by norm_num))]
    ring

lemma s_pow (k : ℕ) : s (10 ^ k) = 1 := by
  have := s_concat k 0 1 (by positivity)
  simpa [s] using this

lemma s_small (k : ℕ) (hk : k < 10) : s k = k := by
  have := s_step k 0 hk; simpa [s] using this

lemma s_one_add_pow (u : ℕ) : s (1 + 10 ^ u) = 2 := by
  rcases u with _ | u
  · decide
  · rw [pow_succ, show 1 + 10 ^ u * 10 = 1 + 10 * 10 ^ u by ring, s_step _ _ (by norm_num), s_pow]

lemma eq_region (u n : ℕ) (hn : n < 10 ^ (u + 1) + 9) :
    s (n * (10 ^ (u + 1) + 1)) = s (n * (10 ^ (u + 2) + 1)) := by
  obtain ⟨P, hP⟩ : ∃ P, P = 10 ^ (u + 1) := ⟨_, rfl⟩
  have hP2 : 10 ^ (u + 2) = 10 * P := by rw [hP, pow_succ]; ring
  have hP10 : 10 ≤ P := by rw [hP]; exact le_self_pow₀ (by norm_num) (by omega) |>.trans' (by norm_num)
  rw [← hP, hP2]
  rcases Nat.lt_or_ge n P with h | h
  · rw [show n * (P + 1) = n + 10 ^ (u + 1) * n by rw [← hP]; ring,
      show n * (10 * P + 1) = n + 10 ^ (u + 2) * n by rw [hP2]; ring,
      s_concat _ _ _ (by rw [← hP]; exact h), s_concat _ _ _ (by rw [hP2]; omega)]
  · obtain ⟨k, rfl⟩ : ∃ k, n = P + k := ⟨n - P, by omega⟩
    have hk : k ≤ 8 := by omega
    rw [show (P + k) * (P + 1) = k + 10 ^ (u + 1) * ((k + 1) + 10 ^ (u + 1) * 1) by rw [← hP]; ring,
      show (P + k) * (10 * P + 1) = k + 10 ^ (u + 1) * (1 + 10 * (k + 10 ^ (u + 1) * 1)) by
        rw [← hP]; ring,
      s_concat _ _ _ (by rw [← hP]; omega), s_concat _ _ _ (by rw [← hP]; omega),
      s_concat _ _ _ (by rw [← hP]; omega), s_step _ _ (by norm_num),
      s_concat _ _ _ (by rw [← hP]; omega), s_small k (by omega), s_small (k + 1) (by omega)]
    simp [s]
    omega

lemma ne_at (u : ℕ) :
    s ((10 ^ (u + 1) + 9) * (10 ^ (u + 1) + 1)) ≠ s ((10 ^ (u + 1) + 9) * (10 ^ (u + 2) + 1)) := by
  obtain ⟨P, hP⟩ : ∃ P, P = 10 ^ (u + 1) := ⟨_, rfl⟩
  have hP2 : 10 ^ (u + 2) = 10 * P := by rw [hP, pow_succ]; ring
  have hP10 : 10 ≤ P := by rw [hP]; exact le_self_pow₀ (by norm_num) (by omega) |>.trans' (by norm_num)
  rw [← hP, hP2]
  have hPu : P = 10 * 10 ^ u := by rw [hP, pow_succ]; ring
  rw [show (P + 9) * (P + 1) = 9 + 10 ^ (u + 1) * (0 + 10 * (1 + 10 ^ u)) by
        rw [← hP]; rw [hPu]; ring,
      show (P + 9) * (10 * P + 1) = 9 + 10 ^ (u + 1) * (1 + 10 * (9 + 10 ^ (u + 1) * 1)) by
        rw [← hP]; ring,
      s_concat _ _ _ (by rw [← hP]; omega), s_concat _ _ _ (by rw [← hP]; omega),
      s_step _ _ (by norm_num), s_step _ _ (by norm_num), s_concat _ _ _ (by rw [← hP]; omega),
      s_one_add_pow, s_small 9 (by norm_num)]
  simp [s]

end M1_94704

open M1_94704 in
theorem OMA.solution : type_of% @OMA.S_mo_94704.main := by
  intro t ht
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
  simp only [show u + 2 - 1 = u + 1 by omega]
  have least : IsLeast {n : ℕ | 1 ≤ n ∧ s (n * (10 ^ (u + 1) + 1)) ≠ s (n * (10 ^ (u + 2) + 1))}
      (10 ^ (u + 1) + 9) := by
    refine ⟨⟨le_add_left (by norm_num : 1 ≤ 9), ne_at u⟩, ?_⟩
    rintro n ⟨-, hn⟩
    by_contra h
    exact hn (eq_region u n (by omega))
  refine ⟨least, ?_⟩
  intro M hM
  have hlt : 10 ^ (u + 1) + 1 < 10 ^ (u + 2) + 1 :=
    Nat.add_lt_add_right (Nat.pow_lt_pow_right (by norm_num : 1 < 10) (by omega : u + 1 < u + 2)) 1
  obtain ⟨n, hn1, hnM, hne⟩ := hM _ _ (Nat.le_add_left 1 _) hlt le_rfl
  have := least.2 ⟨hn1, hne⟩
  omega

