import OMAStatements.S_oeis_a072808

-- Reduction oeis-a072808.R1 of OEIS A072808 (sigma(m) mod phi(m) never equals 5, 21, ..., 61).
-- Credit: OEIS A072808 (Sudharsan Rajendiran; search by Giovanni Resta); reduction by claude-code (agent S2b).

/-!
# A072808: an odd residue forces `m = s²` or `m = 2 s²`

All twelve listed values are odd.

* `H1` (proved in the step file): if `σ(m) mod φ(m)` is odd then `m = s²` or `m = 2 s²`.
  For `m ≤ 2` the residue is `0` (as `φ(m) = 1`); for `m ≥ 3`, `φ(m)` is even, so an odd residue
  forces `σ(m)` odd, and `σ(m)` is odd exactly when `m` is a square or twice a square.
* `H2` (open): the residue avoids the twelve values on squares and twice squares.
-/

namespace OMA.R_oeis_a072808_R1

/-- Proved part: an odd residue `σ(m) mod φ(m)` forces `m` to be a square or twice a square. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Odd (ArithmeticFunction.sigma 1 m % Nat.totient m) →
    ∃ s : ℕ, m = s ^ 2 ∨ m = 2 * s ^ 2

/-- Open part: on squares and twice squares the residue avoids the twelve listed values. -/
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∀ m : ℕ, (m = s ^ 2 ∨ m = 2 * s ^ 2) →
    ArithmeticFunction.sigma 1 m % Nat.totient m ∉
      ({5, 21, 25, 29, 37, 41, 45, 49, 53, 55, 57, 61} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072808.main := by
  intro h1 h2 n hn
  have hodd : Odd n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
  unfold OMA.S_oeis_a072808.a
  rw [dif_neg]
  rintro ⟨m, hm, hmn⟩
  obtain ⟨s, hs⟩ := h1 m hm (by rw [hmn]; exact hodd)
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0; rcases hs with h | h <;> simp at h <;> omega
    · exact h0
  exact h2 s hs0 m hs (by rw [hmn]; exact hn)

end OMA.R_oeis_a072808_R1

