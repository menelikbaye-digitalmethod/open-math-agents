import OMAStatements.S_oeis_a391118

/-!
# OEIS A391118: an integer core with `Nat.log 3`

The statement bounds the gaps in `B(n)` by `(log n)^C` for a real `C`. `H2` is the integer core: a
natural `C` with gaps at most `(log₃ n)^C`, where `log₃ = Nat.log 3`. `H1` is the bridge:
`3^(log₃ n) ≤ n` and `log 3 > 1` give `log₃ n ≤ log n`, so `(log₃ n)^C ≤ (log n)^C`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a391118_R1

open OMA.S_oeis_a391118

/-- Integer core: a natural exponent `C` with every gap in `B(n)` at most `(Nat.log 3 n)^C`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 3 ≤ n → ∀ b ∈ B n, (∃ b'' ∈ B n, b < b'') →
    ∃ b' ∈ B n, b < b' ∧ b' - b ≤ Nat.log 3 n ^ C

/-- Bridge: the integer core gives the statement with the natural logarithm. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ n : ℕ, 3 ≤ n → ∀ b ∈ B n, (∃ b'' ∈ B n, b < b'') →
    ∃ b' ∈ B n, b < b' ∧ b' - b ≤ Nat.log 3 n ^ C) →
  ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ b ∈ B n, (∃ b'' ∈ B n, b < b'') →
    ∃ b' ∈ B n, b < b' ∧ ((b' - b : ℕ) : ℝ) ≤ Real.log n ^ C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391118.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a391118_R1
