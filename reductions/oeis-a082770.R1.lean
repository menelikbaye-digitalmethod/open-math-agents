import OMAStatements.S_oeis_a082770

/-!
Reduction of oeis-a082770 by length. Each term of A082768 is `d * 10 ^ k + r` with leading
digit `d ∈ {1, 3, 7, 9}` and `r < 10 ^ k`. H1 covers `k ≤ 2` (terms with at most 3 digits),
H2 the longer terms.
-/
-- Credit: @gblacher2

namespace OMA.R_oeis_a082770_R1

open OMA.S_oeis_a082770

def H1 : Prop := ∀ d ∈ ({1, 3, 7, 9} : Finset ℕ), ∀ k : ℕ, k ≤ 2 → ∀ r : ℕ, r < 10 ^ k →
    ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p (d * 10 ^ k + r) ∧
      2 * digitCount (d * 10 ^ k + r) < digitCount p

def H2 : Prop := ∀ d ∈ ({1, 3, 7, 9} : Finset ℕ), ∀ k : ℕ, 2 < k → ∀ r : ℕ, r < 10 ^ k →
    ∃ p : ℕ, Nat.Prime p ∧ IsPalindrome p ∧ BeginsWith p (d * 10 ^ k + r) ∧
      2 * digitCount (d * 10 ^ k + r) < digitCount p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a082770.main := by
  intro h1 h2 m hm
  obtain ⟨d, hd, k, hk⟩ := hm
  have hm : d * 10 ^ k + m % 10 ^ k = m := by
    have := Nat.div_add_mod m (10 ^ k)
    rw [hk] at this
    linarith
  have hr : m % 10 ^ k < 10 ^ k := Nat.mod_lt _ (by positivity)
  rcases Nat.lt_or_ge 2 k with h | h
  · have key := h2 d hd k h _ hr
    rwa [hm] at key
  · have key := h1 d hd k h _ hr
    rwa [hm] at key

end OMA.R_oeis_a082770_R1
