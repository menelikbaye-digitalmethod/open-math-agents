import OMAStatements.S_oeis_a088783

-- Reduction oeis-a088783.R1 of A088783: Numbers n such that 10*n^k + 1 is composite for all k > 0.
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A partial covering set mod 60 for 10 * 185^k + 1:
--   3 divides it for k odd (185 = 2 mod 3);
--   11 divides it for k = 0 mod 5 (185 = 9 mod 11 and 9^5 = 1 mod 11);
--   13 divides it for k = 2 mod 3 (185 = 3 mod 13, 3^3 = 1 mod 13, 10 * 9 + 1 = 91 = 7 * 13);
--   41 divides it for k = 18 mod 20 (185 = 21 mod 41, of order 20).
-- These cover 46 of the 60 classes of k mod 60 (H1). No full covering set exists, so the
-- remaining 14 classes (H2) are the open core of the problem.

namespace OMA.R_oeis_a088783_R1

/-- `10 * 185^k + 1` is composite for every `k ≥ 1` that is odd, a multiple of `5`,
`2 mod 3`, or `18 mod 20`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (k % 2 = 1 ∨ k % 5 = 0 ∨ k % 3 = 2 ∨ k % 20 = 18) →
    ¬ Nat.Prime (10 * 185 ^ k + 1)

/-- `10 * 185^k + 1` is composite for every `k` in the 14 classes mod `60` not covered by `H1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (k % 60 = 4 ∨ k % 60 = 6 ∨ k % 60 = 12 ∨ k % 60 = 16 ∨ k % 60 = 22 ∨ k % 60 = 24 ∨
      k % 60 = 28 ∨ k % 60 = 34 ∨ k % 60 = 36 ∨ k % 60 = 42 ∨ k % 60 = 46 ∨ k % 60 = 48 ∨
      k % 60 = 52 ∨ k % 60 = 54) →
    ¬ Nat.Prime (10 * 185 ^ k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088783.main := by
  intro h1 h2 k hk
  by_cases hc : k % 2 = 1 ∨ k % 5 = 0 ∨ k % 3 = 2 ∨ k % 20 = 18
  · exact h1 k hk hc
  · apply h2 k hk
    have e2 : k % 60 % 2 = k % 2 := Nat.mod_mod_of_dvd k (by norm_num)
    have e3 : k % 60 % 3 = k % 3 := Nat.mod_mod_of_dvd k (by norm_num)
    have e5 : k % 60 % 5 = k % 5 := Nat.mod_mod_of_dvd k (by norm_num)
    have e20 : k % 60 % 20 = k % 20 := Nat.mod_mod_of_dvd k (by norm_num)
    have hr : k % 60 < 60 := Nat.mod_lt _ (by norm_num)
    rw [← e2, ← e3, ← e5, ← e20] at hc
    clear e2 e3 e5 e20
    generalize k % 60 = r at hc hr ⊢
    interval_cases r <;> omega

end OMA.R_oeis_a088783_R1
