import OMAStatements.S_oeis_a109904

-- Reduction oeis-a109904.R1 of A109904: a(1) = 5. a(n+1) is the greatest prime of the form k*(a(n)-k) + 1. The least prime occurs for k = 1 and a(n+1) = a(n) in that case
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 (structure of the sequence): every term a(n), n >= 1, is a prime >= 5. Reason: k = 1 gives
--   1 * (m - 1) + 1 = m, so for prime m the filtered set defining next m is nonempty, next m is the
--   maximum of prime values (hence prime) and next m >= m.
-- H2 (number theory, independent of the sequence): every prime m >= 5 has some k with
--   2 <= k <= m / 2 and k * (m - k) + 1 prime. Checked numerically for all primes m < 10^7: the
--   least such k is always <= 76 (record at m = 3828169).

namespace OMA.R_oeis_a109904_R1

/-- Every term of A109904 is a prime at least 5. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (OMA.S_oeis_a109904.a n).Prime ∧ 5 ≤ OMA.S_oeis_a109904.a n

/-- Every prime `m ≥ 5` admits `2 ≤ k ≤ m / 2` with `k * (m - k) + 1` prime. -/
def H2 : Prop :=
  ∀ m : ℕ, m.Prime → 5 ≤ m → ∃ k : ℕ, 2 ≤ k ∧ k ≤ m / 2 ∧ (k * (m - k) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109904.main := by
  intro h1 h2 n hn
  obtain ⟨hp, h5⟩ := h1 n hn
  exact h2 _ hp h5

end OMA.R_oeis_a109904_R1
