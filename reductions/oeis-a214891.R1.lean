import OMAStatements.S_oeis_a214891
import Mathlib

-- Reduction oeis-a214891.R1 of A214891: the n that are not a^2 + b^2 + c^4 + d^4 are exactly
-- 16^k m with m in {23, 44, 71, 79, 184, 519, 599, 4024}.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A214891 to numbers not divisible by 16
Credit: @loopstudioapp

Proved here: n is a sum a^2 + b^2 + c^4 + d^4 if and only if 16 n is. One way is
16 n = (4a)^2 + (4b)^2 + (2c)^4 + (2d)^4. For the other, squares are 0, 1, 4 or 9 mod 16 and
fourth powers are 0 or 1 mod 16, so a sum that is 0 mod 16 has 4 | a, 4 | b, 2 | c, 2 | d, and
dividing by 16 gives a representation of n. A finite search (c, d < 8, a < 64, b from an integer
square root) shows that none of the 8 listed numbers is such a sum, so every 16^k m with m listed
is not a sum. Every n > 0 is 16^k m with m not divisible by 16.
Left: every m not divisible by 16 and not listed is a sum, for m odd (H1) and m even (H2).
-/

namespace OMA.R_oeis_a214891_R1

def H1 : Prop := ∀ m : ℕ, m % 2 = 1 → m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ) →
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4

def H2 : Prop := ∀ m : ℕ, m % 2 = 0 → m % 16 ≠ 0 →
    m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ) →
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4

lemma sq16 (a : ℕ) : (a ^ 2 % 16 = 0 ∧ a % 4 = 0) ∨ (a ^ 2 % 16 = 4 ∧ a % 4 = 2) ∨
    ((a ^ 2 % 16 = 1 ∨ a ^ 2 % 16 = 9) ∧ a % 2 = 1) := by
  rw [Nat.pow_mod]
  have : a % 16 < 16 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : a % 16 <;> omega

lemma fourth16 (c : ℕ) : (c ^ 4 % 16 = 0 ∧ c % 2 = 0) ∨ (c ^ 4 % 16 = 1 ∧ c % 2 = 1) := by
  rw [Nat.pow_mod]
  have : c % 16 < 16 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : c % 16 <;> omega

lemma desc {n : ℕ} (h : ∃ a b c d : ℕ, 16 * n = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4) :
    ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  obtain ⟨a, b, c, d, h⟩ := h
  have hmod : a % 4 = 0 ∧ b % 4 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 := by
    have h1 := sq16 a
    have h2 := sq16 b
    have h3 := fourth16 c
    have h4 := fourth16 d
    generalize a ^ 2 = A at h h1
    generalize b ^ 2 = B at h h2
    generalize c ^ 4 = C at h h3
    generalize d ^ 4 = D at h h4
    omega
  obtain ⟨a', rfl⟩ : ∃ a', a = 4 * a' := ⟨a / 4, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = 4 * b' := ⟨b / 4, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
  refine ⟨a', b', c', d', ?_⟩
  have h' : 16 * n = 16 * (a' ^ 2 + b' ^ 2 + c' ^ 4 + d' ^ 4) := by rw [h]; ring
  omega

lemma asc {n : ℕ} (h : ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4) :
    ∃ a b c d : ℕ, 16 * n = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  obtain ⟨a, b, c, d, rfl⟩ := h
  exact ⟨4 * a, 4 * b, 2 * c, 2 * d, by ring⟩

lemma desc_pow (k : ℕ) : ∀ m : ℕ, (∃ a b c d : ℕ, 16 ^ k * m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4) →
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  induction k with
  | zero => intro m h; simpa using h
  | succ k ih =>
    intro m h
    apply ih m
    apply desc
    rw [show 16 * (16 ^ k * m) = 16 ^ (k + 1) * m by ring]
    exact h

lemma asc_pow (k : ℕ) : ∀ m : ℕ, (∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4) →
    ∃ a b c d : ℕ, 16 ^ k * m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  induction k with
  | zero => intro m h; simpa using h
  | succ k ih =>
    intro m h
    rw [show 16 ^ (k + 1) * m = 16 * (16 ^ k * m) by ring]
    exact asc (ih m h)

lemma exists_split : ∀ n : ℕ, 0 < n → ∃ k m : ℕ, n = 16 ^ k * m ∧ m % 16 ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h : n % 16 = 0
    · obtain ⟨k, m, hk, hm⟩ := ih (n / 16) (by omega) (by omega)
      refine ⟨k + 1, m, ?_, hm⟩
      rw [pow_succ, mul_comm (16 ^ k) 16, mul_assoc, ← hk]
      omega
    · exact ⟨0, n, by simp, h⟩

lemma nonrep_table : ∀ m ∈ ([23, 44, 71, 79, 184, 519, 599, 4024] : List ℕ),
    ∀ c < 8, ∀ d < 8, ∀ a < 64, c ^ 4 + d ^ 4 + a ^ 2 ≤ m →
      Nat.sqrt (m - (c ^ 4 + d ^ 4 + a ^ 2)) ^ 2 ≠ m - (c ^ 4 + d ^ 4 + a ^ 2) := by
  decide +kernel

lemma not_rep {m : ℕ} (hm : m ∈ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) :
    ¬ ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  rintro ⟨a, b, c, d, he⟩
  have hmL : m ∈ ([23, 44, 71, 79, 184, 519, 599, 4024] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hm
  have hle : m ≤ 4024 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have hc : c < 8 := by
    by_contra h
    push_neg at h
    have : 8 ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left h 4
    omega
  have hd : d < 8 := by
    by_contra h
    push_neg at h
    have : 8 ^ 4 ≤ d ^ 4 := Nat.pow_le_pow_left h 4
    omega
  have ha : a < 64 := by
    by_contra h
    push_neg at h
    have : 64 ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h 2
    omega
  have hb : m - (c ^ 4 + d ^ 4 + a ^ 2) = b ^ 2 := by omega
  apply nonrep_table m hmL c hc d hd a ha (by omega)
  rw [hb, Nat.sqrt_eq']

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214891.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exact absurd ⟨0, 0, 0, 0, by rw [h0]; norm_num⟩ hn
    obtain ⟨k, m, rfl, hm⟩ := exists_split n hpos
    refine ⟨k, m, ?_, rfl⟩
    by_contra hml
    apply hn
    apply asc_pow k m
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · exact h2 m h hm hml
    · exact h1 m h hml
  · rintro ⟨k, m, hm, rfl⟩ hrep
    exact not_rep hm (desc_pow k m hrep)

end OMA.R_oeis_a214891_R1
