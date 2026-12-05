import OMAStatements.S_oeis_a260489
import Mathlib

-- Problem: oeis-a260489, Adams-Watters' conjecture: 3n - A260488(n) is nonnegative and unbounded.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Let P be the set of numbers 2^e (6k+1) and C(N) = #{m < N : m in P}. Since 2m in P iff m in P
-- and 2m+1 in P iff m = 0 (mod 3), C(2M) = C(M) + floor((M+2)/3) and C(2M+1) = C(2M) + [M in P].
-- By strong induction 3 C(N) >= N + 2 for N >= 3 (and so >= N + 3 when 3 | N). Hence
-- C(3j+4) > j, so the j-th member of P is < 3j + 4, i.e. a(j+1) >= 0. Along N = 2^K the excess
-- 3 C(N) - N grows by at least 1 per doubling (2^K is 1 or 2 mod 3), and taking i = C(2^K) gives
-- a(i) >= 3 C(2^K) - 2^K + 1, which is unbounded.

namespace A260489Aux

open OMA.S_oeis_a260489

open Classical

noncomputable def C (N : ℕ) : ℕ := Nat.count positiveTerm N

theorem p_two (m : ℕ) : positiveTerm (2 * m) ↔ positiveTerm m := by
  constructor
  · rintro ⟨e, k, h⟩
    rcases e with _ | e
    · simp at h; omega
    · refine ⟨e, k, ?_⟩
      rw [pow_succ] at h
      have : 2 * m = 2 * (2 ^ e * (6 * k + 1)) := by rw [h]; ring
      omega
  · rintro ⟨e, k, h⟩
    exact ⟨e + 1, k, by rw [h, pow_succ]; ring⟩

theorem p_odd (m : ℕ) : positiveTerm (2 * m + 1) ↔ m % 3 = 0 := by
  constructor
  · rintro ⟨e, k, h⟩
    rcases e with _ | e
    · simp at h; omega
    · rw [pow_succ] at h
      have : 2 * m + 1 = 2 * (2 ^ e * (6 * k + 1)) := by rw [h]; ring
      omega
  · intro h
    exact ⟨0, m / 3, by simp; omega⟩

theorem C_succ (n : ℕ) : C (n + 1) = C n + if positiveTerm n then 1 else 0 := by
  unfold C; rw [Nat.count_succ]

theorem C_even : ∀ M : ℕ, C (2 * M) = C M + (M + 2) / 3
  | 0 => by simp [C]
  | M + 1 => by
    have ih := C_even M
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, C_succ, C_succ, ih, C_succ]
    have h1 : positiveTerm (2 * M) ↔ positiveTerm M := p_two M
    have h2 : positiveTerm (2 * M + 1) ↔ M % 3 = 0 := p_odd M
    by_cases hM : positiveTerm M
    · rw [if_pos (h1.mpr hM), if_pos hM]
      by_cases h3 : M % 3 = 0
      · rw [if_pos (h2.mpr h3)]; omega
      · rw [if_neg (fun h => h3 (h2.mp h))]; omega
    · rw [if_neg (fun h => hM (h1.mp h)), if_neg hM]
      by_cases h3 : M % 3 = 0
      · rw [if_pos (h2.mpr h3)]; omega
      · rw [if_neg (fun h => h3 (h2.mp h))]; omega

theorem C_odd (M : ℕ) : C M + (M + 2) / 3 ≤ C (2 * M + 1) := by
  rw [C_succ, C_even]
  omega

theorem C_mono {a b : ℕ} (h : a ≤ b) : C a ≤ C b := by
  unfold C; exact Nat.count_monotone _ h

theorem p1 : positiveTerm 1 := ⟨0, 0, by norm_num⟩
theorem p2 : positiveTerm 2 := ⟨1, 0, by norm_num⟩
theorem p4 : positiveTerm 4 := ⟨2, 0, by norm_num⟩
theorem np0 : ¬ positiveTerm 0 := by
  rintro ⟨e, k, h⟩
  have : 0 < 2 ^ e * (6 * k + 1) := by positivity
  omega
theorem np3 : ¬ positiveTerm 3 := by
  have := (p_odd 1).mp
  intro h; exact absurd (this h) (by norm_num)

theorem C1 : C 1 = 0 := by rw [C_succ]; simp [C, np0]
theorem C2 : C 2 = 1 := by rw [C_succ, C1, if_pos p1]
theorem C3 : C 3 = 2 := by rw [C_succ, C2, if_pos p2]
theorem C4 : C 4 = 2 := by rw [C_succ, C3, if_neg np3]
theorem C5 : C 5 = 3 := by rw [C_succ, C4, if_pos p4]

theorem bound : ∀ N : ℕ, 3 ≤ N → N + 2 ≤ 3 * C N
  | N, hN => by
    rcases Nat.lt_or_ge N 6 with h | h
    · interval_cases N
      · rw [C3]; norm_num
      · rw [C4]
      · rw [C5]; norm_num
    · obtain ⟨M, hM | hM⟩ : ∃ M, N = 2 * M ∨ N = 2 * M + 1 := ⟨N / 2, by omega⟩
      · have ih := bound M (by omega)
        rw [hM, C_even]
        omega
      · have ih := bound M (by omega)
        have := C_odd M
        rw [hM]
        omega

theorem term_le (j : ℕ) : term (j + 1) ≤ 3 * (j + 1) := by
  have hb := bound (3 * j + 4) (by omega)
  have hlt : j < Nat.count positiveTerm (3 * j + 4) := by
    have : C (3 * j + 4) = Nat.count positiveTerm (3 * j + 4) := rfl
    omega
  have := Nat.nth_lt_of_lt_count hlt
  show Nat.nth positiveTerm j ≤ 3 * (j + 1)
  omega

theorem pow_grow : ∀ K : ℕ, 2 ^ (K + 2) + K ≤ 3 * C (2 ^ (K + 2))
  | 0 => by norm_num [C4]
  | K + 1 => by
    have ih := pow_grow K
    have hm : 2 ^ (K + 2) % 3 = 1 ∨ 2 ^ (K + 2) % 3 = 2 := by
      have : ¬ 3 ∣ 2 ^ (K + 2) := by
        intro h3
        have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3)
        omega
      omega
    rw [show 2 ^ (K + 1 + 2) = 2 * 2 ^ (K + 2) by ring, C_even]
    omega

theorem main' : (∀ i : ℕ, 0 ≤ a i) ∧ (∀ B : ℕ, ∃ i : ℕ, (B : ℤ) < a i) := by
  refine ⟨?_, ?_⟩
  · intro i
    unfold a
    rcases i with _ | j
    · simp [term]
    · have := term_le j
      push_cast
      omega
  · intro B
    have hg := pow_grow (B + 1)
    set N := 2 ^ (B + 1 + 2) with hN
    have hNpos : 4 ≤ N := by
      rw [hN]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (B + 1 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨j, hj⟩ : ∃ j, C N = j + 1 := ⟨C N - 1, by omega⟩
    refine ⟨j + 1, ?_⟩
    have hlt : j < Nat.count positiveTerm N := by
      have : C N = Nat.count positiveTerm N := rfl
      omega
    have ht := Nat.nth_lt_of_lt_count hlt
    unfold a
    show (B : ℤ) < 3 * ((j + 1 : ℕ) : ℤ) - (Nat.nth positiveTerm j : ℤ)
    push_cast
    omega

end A260489Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a260489.main := A260489Aux.main'
