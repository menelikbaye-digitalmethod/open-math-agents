import OMAStatements.S_oeis_a035312

/-!
# Reduction oeis-a035312.R2 of A035312: Zorach additive triangle, read by rows.

The conjecture that the triangle is a permutation of the positive integers is split at the
finite stage `100`:

* `H1` is the finite part: every `m ≤ 100` occurs, already in the first `101` rows (`n ≤ 100`).
  This is a finite check once `T` is known to be the greedy triangle; the first 100 rows of the
  greedy triangle do contain every `m ≤ 100` (the slowest one, `m = 100`, appears in row 55).
* `H2` is the residual tail: every `m > 100` occurs anywhere in the triangle.

No claim is made here about either hypothesis; proving both closes the problem.

-- Credit: @hafidh561
-/

namespace OMA.R_oeis_a035312_R2

open OMA.S_oeis_a035312

/-- Finite part: every positive `m ≤ 100` occurs in one of the first 101 rows. -/
def H1 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, IsZorach T → ∀ m : ℕ, 1 ≤ m → m ≤ 100 →
    ∃ n k : ℕ, n ≤ 100 ∧ k ≤ n ∧ T n k = m

/-- Residual tail: every `m > 100` occurs somewhere in the triangle. -/
def H2 : Prop :=
  ∀ T : ℕ → ℕ → ℕ, IsZorach T → ∀ m : ℕ, 100 < m →
    ∃ n k : ℕ, k ≤ n ∧ T n k = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a035312.main := by
  intro h1 h2 T hT m hm
  by_cases hmN : m ≤ 100
  · obtain ⟨n, k, -, hk, he⟩ := h1 T hT m hm hmN
    exact ⟨n, k, hk, he⟩
  · exact h2 T hT m (by omega)

end OMA.R_oeis_a035312_R2
