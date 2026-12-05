import OMAStatements.S_oeis_a082769

/-!
Reduction of OEIS A082769 (every term of A082768, i.e. natural numbers beginning in
base 10 with 1, 3, 7 or 9, is a base-10 prefix of some palindromic prime) to:
- H1: the finite range m < 1000 (all 444 prefixes of length 1, 2 or 3 in A082768), and
- H2: a strengthened open tail m >= 1000 in A082768 where neither m itself (k = 0) nor
  any 1-digit extension 10*m + d with d < 10 (k = 1) is a palindromic prime.
-/
-- Credit: @gblacher2

open OMA.S_oeis_a082769

namespace OMA.R_oeis_a082769_R1

/-- The finite range m < 1000 (444 prefixes in A082768). -/
def H1 : Prop :=
  ∀ m : ℕ, m < 1000 → InA082768 m → ∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧ BeginsWith p m

/-- The strengthened open tail m >= 1000, excluding k = 0 and k = 1 solutions. -/
def H2 : Prop :=
  ∀ m : ℕ, 1000 ≤ m → InA082768 m →
    ¬ (m.Prime ∧ IsPalindrome m) →
    (∀ d : ℕ, d < 10 → ¬ ((10 * m + d).Prime ∧ IsPalindrome (10 * m + d))) →
    ∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧ BeginsWith p m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a082769.main := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge m 1000 with hlt | hge
  · exact h1 m hlt hm
  · by_cases h0 : m.Prime ∧ IsPalindrome m
    · exact ⟨m, h0.1, h0.2, ⟨0, by simp⟩⟩
    · by_cases h1ext : ∀ d : ℕ, d < 10 → ¬ ((10 * m + d).Prime ∧ IsPalindrome (10 * m + d))
      · exact h2 m hge hm h0 h1ext
      · push Not at h1ext
        rcases h1ext with ⟨d, hd, hp, hpal⟩
        refine ⟨10 * m + d, hp, hpal, ⟨1, ?_⟩⟩
        omega

end OMA.R_oeis_a082769_R1
