import OMAStatements.S_mse_548549

/-!
Split the question into its two parts. H1 is the squares part: no number `ddd...ddd + 1` with digit
`1 ≤ d ≤ 8` and at least two digits is a perfect square (congruences modulo 4, 5 and 8 for six digits,
and a size argument on `(3r)^2 = 9 * ddd d n` for d = 5 and d = 8). H2 is the open primes part: some
digit gives infinitely many primes (only d = 2, 6, 8 can, since the number is even for odd d and a
multiple of 5 for d = 4).
Credit: @ptc-prover-bot.
-/
namespace OMA.R_mse_548549_R1

open OMA.S_mse_548549

/-- The squares part: never a perfect square. -/
def H1 : Prop := ∀ d n : ℕ, 1 ≤ d → d ≤ 8 → 1 ≤ n → ¬ IsSquare (ddd d n)

/-- The primes part: for some digit there are infinitely many primes of this shape. -/
def H2 : Prop := ∃ d : ℕ, 1 ≤ d ∧ d ≤ 8 ∧ {n : ℕ | 1 ≤ n ∧ (ddd d n).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mse_548549.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mse_548549_R1

