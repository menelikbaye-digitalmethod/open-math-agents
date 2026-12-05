import OMAReductions.R_oeis_a210642_R1

-- Reduction oeis-a210642.R1.H2.R1 of step oeis-a210642.R1.H2
-- Credit: @journeyseeker29-dotcom
--
-- Split at n = 301. Numerically (checked for all odd composite n ≤ 300) the least witness m
-- is always a prime in (n, 2n), so:
--   H1: the finite range 7 ≤ n ≤ 301 (a bounded computation: every m < 2n, k < n);
--   H2: for n > 301 a prime witness p with n < p < 2n exists, stated with `%` on `p`.

namespace OMA.R_oeis_a210642_R1_H2_R1

/-- The finite range `7 ≤ n ≤ 301`. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n ≤ 301 → Odd n → ¬ n.Prime → ∃ m : ℕ,
  1 < m ∧ m < 2 * n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m])

/-- For `n > 301` a prime `p` with `n < p < 2n` separates `n!` from every `k!`, `0 < k < n`. -/
def H2 : Prop := ∀ n : ℕ, 301 < n → Odd n → ¬ n.Prime → ∃ p : ℕ,
  p.Prime ∧ n < p ∧ p < 2 * n ∧ ∀ k : ℕ, 0 < k → k < n → k.factorial % p ≠ n.factorial % p

theorem main : H1 → H2 → OMA.R_oeis_a210642_R1.H2 := by
  intro h1 h2 n h7 hodd hnp
  by_cases hn : n ≤ 301
  · exact h1 n h7 hn hodd hnp
  · obtain ⟨p, hp, -, hp2, hk⟩ := h2 n (by omega) hodd hnp
    exact ⟨p, hp.one_lt, hp2, fun k hk0 hkn hmod => hk k hk0 hkn hmod⟩

end OMA.R_oeis_a210642_R1_H2_R1
