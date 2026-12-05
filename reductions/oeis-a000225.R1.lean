import OMAStatements.S_oeis_a000225

-- Reduction oeis-a000225.R1 of A000225: a(n) = 2^n - 1. (Sometimes called Mersenne numbers, although that name is usually reserved for A001348.)
-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Splitting Chai Wah Wu's characterization of the numbers `2^n - 1`

The statement says: `m` has `AllComposite m` (no prime of the form `2^(m+1) - 2^j - 2^k - 1`
with `0 ≤ j < k ≤ m`) iff `m = 2^n - 1` for some `n` and `m ≠ 3`.

* `H1` (the open direction): every `m` with `AllComposite m` is of the form `2^n - 1`.
* `H2` (the known direction, for `n ≥ 3`): `AllComposite (2^n - 1)`. Proof idea: write
  `k - j = 2^t * u` with `u` odd; then `t < n`, and the Fermat number `F_t = 2^(2^t) + 1`
  divides both `2^(2^n) - 1` and `2^j + 2^k = 2^j (2^(k-j) + 1)`, hence it divides
  `2^(2^n) - 2^j - 2^k - 1`, which is larger than `F_t` once `n ≥ 3`.

`main` handles the small cases: `m = 0` (no pairs), `m = 1` (the only value is `0`) and
`m = 3` (`2^4 - 2^1 - 2^3 - 1 = 5` is prime).
-/

namespace OMA.R_oeis_a000225_R1

open OMA.S_oeis_a000225

/-- The open direction: the property forces the form `2^n - 1`. -/
def H1 : Prop := ∀ m : ℕ, AllComposite m → ∃ n : ℕ, m = 2 ^ n - 1

/-- The known direction for `n ≥ 3` (Fermat-number divisors). -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → AllComposite (2 ^ n - 1)

lemma not_allComposite_three : ¬ AllComposite 3 := by
  intro h
  exact h 1 3 (by norm_num) le_rfl (by norm_num)

lemma allComposite_zero : AllComposite 0 := by
  intro j k hjk hk
  omega

lemma allComposite_one : AllComposite 1 := by
  intro j k hjk hk
  have hk1 : k = 1 := by omega
  have hj0 : j = 0 := by omega
  subst hk1
  subst hj0
  norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000225.main := by
  intro h1 h2 m
  constructor
  · intro hm
    exact ⟨h1 m hm, fun h3 => not_allComposite_three (h3 ▸ hm)⟩
  · rintro ⟨⟨n, rfl⟩, hne⟩
    rcases Nat.lt_or_ge n 3 with hn | hn
    · interval_cases n
      · simpa using allComposite_zero
      · simpa using allComposite_one
      · exact absurd (by norm_num) hne
    · exact h2 n hn

end OMA.R_oeis_a000225_R1
