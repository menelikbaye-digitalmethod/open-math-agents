import OMAStatements.S_oeis_a307512

/-!
# Reduction of A307512 (the power-of-two case)

For `n = 2^j` the least admissible `k` is the Fermat number `2^n + 1`: since `2n ∣ 2^n`,
`(2^n - 1)(2^n + 1) = 2^(2n) - 1` divides `2^(2^n) - 1`, so `2^n + 1` is in the set, and
nothing in `(2^n, 2^n + 1)` is a natural number. Hence for `n = 2^j` the statement is exactly
`¬ F_j.Prime ↔ ¬ F_j.Prime`. What is left is that `k` is prime whenever `n` is not a power of
two, split by the parity of `n`.
-/

namespace OMA.R_oeis_a307512_R1

open OMA.S_oeis_a307512

/-- Odd `n ≥ 3` (never a power of two): the least `k` is prime. -/
def H1 : Prop := ∀ n k : ℕ, 3 ≤ n → Odd n →
    IsLeast {k : ℕ | 2 ^ n < k ∧ 2 ^ (k - 1) ≡ 1 [MOD (2 ^ n - 1) * k]} k → k.Prime

/-- Even `n` that is not a power of two: the least `k` is prime. -/
def H2 : Prop := ∀ n k : ℕ, Even n → (∀ j : ℕ, n ≠ 2 ^ j) →
    IsLeast {k : ℕ | 2 ^ n < k ∧ 2 ^ (k - 1) ≡ 1 [MOD (2 ^ n - 1) * k]} k → k.Prime

theorem two_mul_dvd (j : ℕ) : 2 * 2 ^ j ∣ 2 ^ 2 ^ j := by
  rw [← pow_succ']
  exact Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt (Nat.lt_two_pow_self))

theorem fermat_mem (j : ℕ) :
    2 ^ (2 ^ 2 ^ j + 1 - 1) ≡ 1 [MOD (2 ^ 2 ^ j - 1) * (2 ^ 2 ^ j + 1)] := by
  set n := 2 ^ j with hn
  rw [Nat.add_sub_cancel]
  have h1 : (2 ^ n - 1) * (2 ^ n + 1) = 2 ^ (2 * n) - 1 := by
    have h2 : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
    rw [h2]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have : 1 ≤ 2 ^ n * 2 ^ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    zify [‹1 ≤ 2 ^ n›, this]
    ring
  rw [h1]
  refine ((Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mpr ?_).symm
  exact Nat.pow_sub_one_dvd_pow_sub_one 2 (two_mul_dvd j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307512.main := by
  intro h1 h2 n k hn hk
  by_cases hpow : ∃ j : ℕ, n = 2 ^ j
  · obtain ⟨j, rfl⟩ := hpow
    have hmem : 2 ^ 2 ^ j + 1 ∈
        {k : ℕ | 2 ^ 2 ^ j < k ∧ 2 ^ (k - 1) ≡ 1 [MOD (2 ^ 2 ^ j - 1) * k]} :=
      ⟨Nat.lt_succ_self _, fermat_mem j⟩
    have hle := hk.2 hmem
    have hgt := hk.1.1
    have hkF : k = 2 ^ 2 ^ j + 1 := by omega
    subst hkF
    constructor
    · intro h; exact ⟨j, rfl, h⟩
    · rintro ⟨i, hi, h⟩
      have : i = j := Nat.pow_right_injective le_rfl hi.symm
      subst this
      exact h
  · have hnot : ¬ ∃ j : ℕ, n = 2 ^ j ∧ ¬ (2 ^ 2 ^ j + 1).Prime :=
      fun ⟨j, hj, _⟩ => hpow ⟨j, hj⟩
    simp only [hnot, iff_false, not_not]
    push Not at hpow
    rcases Nat.even_or_odd n with he | ho
    · exact h2 n k he hpow hk
    · have : n ≠ 1 := fun h => hpow 0 (by simp [h])
      have h3 : 3 ≤ n := by obtain ⟨m, hm⟩ := ho; omega
      exact h1 n k h3 ho hk

end OMA.R_oeis_a307512_R1
