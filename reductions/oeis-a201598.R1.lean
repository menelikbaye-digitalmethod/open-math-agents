import OMAStatements.S_oeis_a201598

/-!
# OEIS A201598: an integer core with `Nat.log 3`

The statement bounds the gap between consecutive prime triples by `C (log p)^4` with a real `C`.
`H2` is the integer core: a natural `C` with `q - p ≤ C (log₃ p)^4`, where `log₃ = Nat.log 3`.
`H1` is the bridge: `3^(log₃ p) ≤ p` and `log 3 > 1` give `log₃ p ≤ log p`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a201598_R1

open OMA.S_oeis_a201598

/-- Integer core: a natural `C` with `q - p ≤ C (Nat.log 3 p)^4` for consecutive triples `p < q`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ p q : ℕ, IsTriple p → IsTriple q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ IsTriple r) →
      q - p ≤ C * Nat.log 3 p ^ 4

/-- Bridge: the integer core gives the statement as posed. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ p q : ℕ, IsTriple p → IsTriple q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ IsTriple r) →
      q - p ≤ C * Nat.log 3 p ^ 4) →
  ∃ C : ℝ, ∀ p q : ℕ, IsTriple p → IsTriple q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ IsTriple r) →
      ((q : ℝ) - (p : ℝ)) ≤ C * Real.log (p : ℝ) ^ 4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a201598.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a201598_R1
