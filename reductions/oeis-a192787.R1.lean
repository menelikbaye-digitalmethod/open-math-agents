import OMAStatements.S_oeis_a192787

-- Reduction oeis-a192787.R1 of OEIS A192787 (Erdos-Straus: number of solutions of
-- 4/n = 1/a + 1/b + 1/c). Credit: OEIS A192787; reduction by claude-code (agent S4b).

/-!
# A192787: finiteness, and `n ≢ 1 (mod 12)` (proved), `n ≡ 1 (mod 12)` (open)

`a n` is an `ncard`, so `0 < a n` means the solution set is finite and nonempty.

* `H1` (proved in the step file): the solution set is finite for every `n > 1`
  (`a ≤ n`, `b ≤ 2 n a`, `c ≤ n a b`). Every `n > 1` with `n % 12 ≠ 1` has a solution:
  `n` is even, divisible by `3`, `3 mod 4` or `2 mod 3`, and in each case there is an explicit
  solution.
* `H2` (open, the hard residue class of the Erdős–Straus conjecture): every `n > 1` with
  `n ≡ 1 (mod 12)` has a solution.
-/

namespace OMA.R_oeis_a192787_R1

open OMA.S_oeis_a192787

/-- Proved part: finiteness of the solution sets, and existence for `n % 12 ≠ 1`. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → {t : ℕ × ℕ × ℕ | 1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    (4 : ℚ) / n = 1 / (t.1 : ℚ) + 1 / (t.2.1 : ℚ) + 1 / (t.2.2 : ℚ)}.Finite) ∧
  (∀ n : ℕ, 1 < n → n % 12 ≠ 1 → ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c)

/-- Open part: existence for `n ≡ 1 (mod 12)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 12 = 1 → ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / n = 1 / a + 1 / b + 1 / c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192787.main := by
  intro h1 h2 n hn
  have hex : ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ (4 : ℚ) / n = 1 / a + 1 / b + 1 / c := by
    by_cases h : n % 12 = 1
    · exact h2 n hn h
    · exact h1.2 n hn h
  obtain ⟨x, y, z, hxyz⟩ := hex
  exact (Set.ncard_pos (h1.1 n hn)).mpr ⟨(x, y, z), hxyz⟩

end OMA.R_oeis_a192787_R1

