import OMAReductions.R_oeis_a338103_R1

-- Credit: @givanse

/-!
# oeis-a338103.R1.H2 split at an explicitly certified bound

The step says that every positive `n` with `n % 8 ≠ 0`, `n % 8 ≠ 2` that is not of the form
`x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2` with `x + 2 * y + 3 * z = 4 ^ k`, `k ≥ 1`, satisfies `n ≤ 4627`.

The OEIS entry A338103 (Zhi-Wei Sun, Oct 10 2020) records: "Conjecture: 4627 is the last term of
this sequence." and "The sequence has no term after 4627 smaller than 5*10^6." So the search
covers far more than the range used here.

H1 is the finite range `n ≤ 10000`. The step proof gives, for every `n` with `4628 ≤ n ≤ 10000`
and `n % 8` not `0` or `2`, an explicit representation `(x, y, z, w, k)`, checked by kernel
evaluation.

H2 is the open tail `n > 10000`.
-/

namespace OMA.R_oeis_a338103_R1_H2_R1

/-- The exceptional numbers `n ≤ 10000` are at most `4627`. -/
def H1 : Prop := ∀ n ∈ {n : ℕ | 0 < n ∧ n % 8 ≠ 0 ∧ n % 8 ≠ 2 ∧ ¬ ∃ x y z w k : ℕ, 1 ≤ k ∧
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x + 2 * y + 3 * z = 4 ^ k}, n ≤ 10000 → n ≤ 4627

/-- There is no exceptional number `n > 10000`. -/
def H2 : Prop := ∀ n ∈ {n : ℕ | 0 < n ∧ n % 8 ≠ 0 ∧ n % 8 ≠ 2 ∧ ¬ ∃ x y z w k : ℕ, 1 ≤ k ∧
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x + 2 * y + 3 * z = 4 ^ k}, 10000 < n → n ≤ 4627

theorem main : H1 → H2 → OMA.R_oeis_a338103_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 10000 n with h | h
  · exact h2 n hn h
  · exact h1 n hn h

end OMA.R_oeis_a338103_R1_H2_R1
