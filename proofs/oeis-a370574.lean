import OMAStatements.S_oeis_a370574
import Mathlib

-- Problem oeis-a370574: https://oeis.org/A370574
-- For every n > 2 there are k, m > 0 with n^2 XOR k^2 = m^2.
--
-- Idea.  For odd n the square n^2 is the XOR of two CONSECUTIVE squares k^2 and (k+1)^2.
-- * `lift`: 2-adic lifting.  If k solves the congruence modulo 2^(i+2), then k or k + 2^(i+1)
--   solves it modulo 2^(i+3), because passing from k to k + 2^(i+1) changes exactly one of the
--   bits number i+2 of k^2 and (k+1)^2.
-- * `mirror`: a solution k < 2^(j+1) of the congruence modulo 2^(j+2) is turned into an exact
--   solution: either k^2 and (k+1)^2 agree above bit j+1, or the mirror image 2^(j+1) - 1 - k has
--   this property (and the same two residues, swapped).
-- Even n are reduced to n/2 (multiplying everything by 4 is a shift by two bits), down to an odd
-- number at least 3 or to n = 4, where 16 XOR 9 = 25.

namespace B1XorSq

/-- If `a` and `b` agree above bit `J`, their XOR is the XOR of their low parts. -/
theorem xor_of_div_eq (a b J : ℕ) (h : a / 2 ^ J = b / 2 ^ J) :
    a ^^^ b = a % 2 ^ J ^^^ b % 2 ^ J := by
  have h1 : (a ^^^ b) / 2 ^ J = 0 := by
    rw [Nat.xor_div_two_pow, h, Nat.xor_self]
  have h2 := Nat.div_add_mod (a ^^^ b) (2 ^ J)
  rw [h1, Nat.xor_mod_two_pow] at h2
  simpa using h2.symm

/-- 2-adic lifting: every `t ≡ 1 (mod 4)` is, modulo `2 ^ (i + 2)`, the XOR of two consecutive
squares `k ^ 2` and `(k + 1) ^ 2` with `k < 2 ^ (i + 1)`. -/
theorem lift (t : ℕ) (ht : t % 4 = 1) : ∀ i : ℕ, ∃ k, k < 2 ^ (i + 1) ∧
    (k ^ 2 ^^^ (k + 1) ^ 2) % 2 ^ (i + 2) = t % 2 ^ (i + 2) := by
  intro i
  induction i with
  | zero => exact ⟨0, by norm_num, by simpa using ht.symm⟩
  | succ i ih =>
    obtain ⟨k, hk, hmod⟩ := ih
    by_cases hb : ((k ^ 2 ^^^ (k + 1) ^ 2) / 2 ^ (i + 2)) % 2 = (t / 2 ^ (i + 2)) % 2
    · refine ⟨k, ?_, ?_⟩
      · have : 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by ring
        omega
      · rw [show i + 1 + 2 = (i + 2) + 1 from rfl, Nat.mod_pow_succ,
          Nat.mod_pow_succ (x := t), hmod, hb]
    · refine ⟨k + 2 ^ (i + 1), ?_, ?_⟩
      · have : 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by ring
        omega
      · have e1 : (k + 2 ^ (i + 1)) ^ 2 = k ^ 2 + 2 ^ (i + 2) * (k + 2 ^ i) := by ring
        have e2 : (k + 2 ^ (i + 1) + 1) ^ 2 =
            (k + 1) ^ 2 + 2 ^ (i + 2) * (k + 1 + 2 ^ i) := by ring
        have hpos : 0 < 2 ^ (i + 2) := by positivity
        have low : ((k + 2 ^ (i + 1)) ^ 2 ^^^ (k + 2 ^ (i + 1) + 1) ^ 2) % 2 ^ (i + 2)
            = t % 2 ^ (i + 2) := by
          rw [← hmod, Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, e1, e2,
            Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
        have bit : ((k + 2 ^ (i + 1)) ^ 2 ^^^ (k + 2 ^ (i + 1) + 1) ^ 2) / 2 ^ (i + 2) % 2
            = (t / 2 ^ (i + 2)) % 2 := by
          rw [Nat.xor_div_two_pow, Nat.xor_mod_two_eq] at hb ⊢
          rw [e1, e2, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos]
          omega
        rw [show i + 1 + 2 = (i + 2) + 1 from rfl, Nat.mod_pow_succ,
          Nat.mod_pow_succ (x := t), low, bit]

/-- Exactness: a solution modulo `2 ^ (j + 2)` below `2 ^ (j + 1)` can be replaced by `k` itself or
by its mirror image `2 ^ (j + 1) - 1 - k`, for which the XOR is exactly the residue. -/
theorem mirror (j k : ℕ) (hk : k < 2 ^ (j + 1)) :
    ∃ k', k' < 2 ^ (j + 1) ∧
      k' ^ 2 ^^^ (k' + 1) ^ 2 = (k ^ 2 ^^^ (k + 1) ^ 2) % 2 ^ (j + 2) := by
  by_cases h : k ^ 2 / 2 ^ (j + 2) = (k + 1) ^ 2 / 2 ^ (j + 2)
  · refine ⟨k, hk, ?_⟩
    rw [Nat.xor_mod_two_pow]
    exact xor_of_div_eq _ _ _ h
  · obtain ⟨c, hc⟩ : ∃ c, k + c + 1 = 2 ^ (j + 1) := ⟨2 ^ (j + 1) - 1 - k, by omega⟩
    refine ⟨c, by omega, ?_⟩
    suffices hfacts : c ^ 2 / 2 ^ (j + 2) = (c + 1) ^ 2 / 2 ^ (j + 2) ∧
        c ^ 2 % 2 ^ (j + 2) = (k + 1) ^ 2 % 2 ^ (j + 2) ∧
        (c + 1) ^ 2 % 2 ^ (j + 2) = k ^ 2 % 2 ^ (j + 2) by
      obtain ⟨hd, m2, m1⟩ := hfacts
      rw [xor_of_div_eq _ _ _ hd, m1, m2, Nat.xor_mod_two_pow, Nat.xor_comm]
    have hM2 : 2 ^ (j + 2) = 2 * (k + c + 1) := by rw [hc]; ring
    have hSS : (k + c + 1) ^ 2 = 2 ^ (j + 2) * 2 ^ j := by rw [hc]; ring
    generalize 2 ^ (j + 2) = M at *
    generalize 2 ^ j = P at *
    have hMpos : 0 < M := by omega
    -- the two quotients differ by exactly one
    have hq : (k + 1) ^ 2 / M = k ^ 2 / M + 1 := by
      have h1 : k ^ 2 / M ≤ (k + 1) ^ 2 / M := Nat.div_le_div_right (by nlinarith)
      have h2 : (k + 1) ^ 2 / M ≤ k ^ 2 / M + 1 := by
        calc (k + 1) ^ 2 / M ≤ (k ^ 2 + M) / M := Nat.div_le_div_right (by nlinarith)
          _ = k ^ 2 / M + 1 := Nat.add_div_right _ hMpos
      omega
    -- the mirrored squares
    have i1 : (c + 1) ^ 2 + M * k = k ^ 2 + M * P := by
      rw [← hSS, hM2]; ring
    have i2 : c ^ 2 + M * (k + 1) = (k + 1) ^ 2 + M * P := by
      rw [← hSS, hM2]; ring
    have m1 : (c + 1) ^ 2 % M = k ^ 2 % M := by
      have := congrArg (· % M) i1
      simpa [Nat.add_mul_mod_self_left] using this
    have m2 : c ^ 2 % M = (k + 1) ^ 2 % M := by
      have := congrArg (· % M) i2
      simpa [Nat.add_mul_mod_self_left] using this
    have d1 : (c + 1) ^ 2 / M + k = k ^ 2 / M + P := by
      have := congrArg (· / M) i1
      simpa [Nat.add_mul_div_left _ _ hMpos] using this
    have d2 : c ^ 2 / M + (k + 1) = (k + 1) ^ 2 / M + P := by
      have := congrArg (· / M) i2
      simpa [Nat.add_mul_div_left _ _ hMpos] using this
    have hdiv : c ^ 2 / M = (c + 1) ^ 2 / M := by omega
    exact ⟨hdiv, m2, m1⟩

/-- Odd case: `n ^ 2` is the XOR of two consecutive positive squares. -/
theorem odd_case (n : ℕ) (hn : n % 2 = 1) (h3 : 3 ≤ n) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n ^ 2 ^^^ k ^ 2 = m ^ 2 := by
  have ht : n ^ 2 % 4 = 1 := by
    have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h <;> simp [Nat.pow_mod, h]
  obtain ⟨k, hk, hmod⟩ := lift (n ^ 2) ht (n ^ 2)
  obtain ⟨k', -, hex⟩ := mirror (n ^ 2) k hk
  have hlt : n ^ 2 < 2 ^ (n ^ 2 + 2) :=
    calc n ^ 2 < 2 ^ (n ^ 2) := Nat.lt_two_pow_self
      _ ≤ 2 ^ (n ^ 2 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hmod, Nat.mod_eq_of_lt hlt] at hex
  refine ⟨k', k' + 1, ?_, by omega, ?_⟩
  · rcases Nat.eq_zero_or_pos k' with h0 | h0
    · subst h0
      simp at hex
      nlinarith
    · exact h0
  · rw [← hex, Nat.xor_comm (k' ^ 2), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem main_all : ∀ n : ℕ, 2 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n ^ 2 ^^^ k ^ 2 = m ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
      by_cases hq : 2 < q
      · obtain ⟨k, m, hk, hm, e⟩ := ih q (by omega) hq
        refine ⟨2 * k, 2 * m, by omega, by omega, ?_⟩
        have key : ∀ a : ℕ, (2 * a) ^ 2 = a ^ 2 <<< 2 := by
          intro a
          rw [Nat.shiftLeft_eq]
          ring
        rw [key, key, key, ← Nat.shiftLeft_xor_distrib, e]
      · have hq2 : q = 2 := by omega
        subst hq2
        exact ⟨3, 5, by norm_num, by norm_num, by decide⟩
    · exact odd_case n h (by omega)

end B1XorSq

theorem OMA.solution : type_of% @OMA.S_oeis_a370574.main := B1XorSq.main_all
