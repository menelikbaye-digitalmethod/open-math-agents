import OMAStatements.S_oeis_a201251

/-!
# OEIS A201251: an integer core with `Nat.log 3`

The statement bounds the gap between consecutive prime septuplets by `0.02 (log q)^8`. `H2` is the
integer core: `50 (q - p) < (log₃ q)^8`, with `log₃ = Nat.log 3`. `H1` is the bridge:
`3^(log₃ q) ≤ q` and `log 3 > 1` give `log₃ q ≤ log q`, so `q - p < (log₃ q)^8 / 50 ≤ 0.02 (log q)^8`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a201251_R1

open OMA.S_oeis_a201251

/-- Integer core: `50 (q - p) < (Nat.log 3 q)^8` for consecutive septuplet starts `p < q`. -/
def H2 : Prop :=
  ∀ p q : ℕ, IsSeptStart p → IsSeptStart q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ IsSeptStart r) →
    50 * (q - p) < Nat.log 3 q ^ 8

/-- Bridge: the integer core gives the statement as posed. -/
def H1 : Prop :=
  (∀ p q : ℕ, IsSeptStart p → IsSeptStart q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ IsSeptStart r) →
    50 * (q - p) < Nat.log 3 q ^ 8) →
  ∀ p q : ℕ, IsSeptStart p → IsSeptStart q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ IsSeptStart r) →
    ((q - p : ℕ) : ℝ) < 0.02 * Real.log q ^ 8

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a201251.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a201251_R1
