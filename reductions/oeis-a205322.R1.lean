import OMAStatements.S_oeis_a205322

/-!
# Reduction of A205322 (the exception `n = 3`, small `n`, and the mod 3 form)

For `n = 3` the pairs `(8 - k) 8 ± 1` are `63/65, 55/57, 47/49, 39/41, 31/33, 23/25, 15/17,
7/9` and `0/1`, never two primes. For `n = 1, 2` take `k = 0` (`3, 5`) and `k = 1` (`11, 13`).
For `n ≥ 4` the hypotheses ask for a twin pair `3j·2^n ± 1` with `3j ≤ 2^n` (every twin pair
above `3` straddles a multiple of `3`, so this is the only possible shape); taking
`k = 2^n - 3j` gives the statement. The remaining cases are split by the parity of `n`.
-/

namespace OMA.R_oeis_a205322_R1

/-- Even `n ≥ 4`: a twin prime pair `3j·2^n ± 1` with `0 < j` and `3j ≤ 2^n`. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → Even n → ∃ j : ℕ, 0 < j ∧ 3 * j ≤ 2 ^ n ∧
    Nat.Prime (3 * j * 2 ^ n - 1) ∧ Nat.Prime (3 * j * 2 ^ n + 1)

/-- Odd `n ≥ 5`: a twin prime pair `3j·2^n ± 1` with `0 < j` and `3j ≤ 2^n`. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → Odd n → ∃ j : ℕ, 0 < j ∧ 3 * j ≤ 2 ^ n ∧
    Nat.Prime (3 * j * 2 ^ n - 1) ∧ Nat.Prime (3 * j * 2 ^ n + 1)

theorem not_three :
    ¬ ∃ k : ℕ, Nat.Prime ((2 ^ 3 - k) * 2 ^ 3 - 1) ∧ Nat.Prime ((2 ^ 3 - k) * 2 ^ 3 + 1) := by
  rintro ⟨k, h1, h2⟩
  rcases Nat.lt_or_ge k 8 with hk | hk
  · interval_cases k <;> revert h1 h2 <;> norm_num
  · have : 2 ^ 3 - k = 0 := by norm_num; omega
    rw [this] at h1
    norm_num at h1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205322.main := by
  intro h1 h2 n hn
  constructor
  · rintro h rfl
    exact not_three h
  · intro h3
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, by norm_num, by norm_num⟩
    by_cases hn2 : n = 2
    · subst hn2; exact ⟨1, by norm_num, by norm_num⟩
    have h4 : 4 ≤ n := by omega
    have hj : ∃ j : ℕ, 0 < j ∧ 3 * j ≤ 2 ^ n ∧
        Nat.Prime (3 * j * 2 ^ n - 1) ∧ Nat.Prime (3 * j * 2 ^ n + 1) := by
      rcases Nat.even_or_odd n with he | ho
      · exact h1 n h4 he
      · exact h2 n h4 ho
    obtain ⟨j, -, hle, hp1, hp2⟩ := hj
    refine ⟨2 ^ n - 3 * j, ?_⟩
    rw [Nat.sub_sub_self hle]
    exact ⟨hp1, hp2⟩

end OMA.R_oeis_a205322_R1
