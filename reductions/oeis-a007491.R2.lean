import OMAStatements.S_oeis_a007491

/-!
# oeis-a007491.R2: bounded prime gaps plus the finite range

The finite range `n ≤ 100` (hypothesis `H2`, the step `oeis-a007491.R1.H1`) is checked by
computation.  For `n > 100` we use the standard sufficient condition for Legendre's
conjecture: a prime in `(m, m + 2*sqrt m]` for every large `m`.  Applied to `m = n^2` this
gives `n^2 < p ≤ n^2 + 2n < (n+1)^2`.

`H1` is a bounded-gap statement (weaker than Baker--Harman--Pintz, which gives gaps
`O(x^0.525)`, and stronger than Legendre); it is not known unconditionally.
-/

-- Credit: @hafidh561

namespace OMA.R_oeis_a007491_R2

/-- Bounded prime gaps: for every `m ≥ 10000` there is a prime in `(m, m + 2*sqrt m]`. -/
def H1 : Prop :=
  ∀ m : ℕ, 10000 ≤ m → ∃ p : ℕ, m < p ∧ p ≤ m + 2 * Nat.sqrt m ∧ p.Prime

/-- The finite range `n ≤ 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≤ 100 → 1 ≤ n → ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007491.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 100
  · exact h2 n hle hn
  · have hn100 : 100 < n := Nat.lt_of_not_le hle
    have h10000 : 10000 ≤ n ^ 2 := by nlinarith
    obtain ⟨p, hp1, hp2, hpp⟩ := h1 (n ^ 2) h10000
    refine ⟨p, hp1, ?_, hpp⟩
    have hs : Nat.sqrt (n ^ 2) = n := Nat.sqrt_eq' n
    calc p ≤ n ^ 2 + 2 * Nat.sqrt (n ^ 2) := hp2
      _ = n ^ 2 + 2 * n := by rw [hs]
      _ < (n + 1) ^ 2 := by nlinarith

end OMA.R_oeis_a007491_R2
