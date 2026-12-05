import OMAStatements.S_mo_91375

/-!
# MathOverflow 91375: an integer core with `Nat.log 2`

The statement is `leastTerms k = o(k log k)`. `H2` is the integer core: for every `j ≥ 1`,
eventually `j · leastTerms k ≤ k · log₂ k`, with `log₂ = Nat.log 2`. `H1` is the bridge:
`2^(log₂ k) ≤ k` and `log 2 > 1/2` give `log₂ k ≤ 2 log k`, so
`leastTerms k ≤ (2/j) k log k`, and `2/j` can be taken below any `ε > 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_mo_91375_R1

open OMA.S_mo_91375

/-- Integer core: for every `j ≥ 1`, eventually `j · leastTerms k ≤ k · Nat.log 2 k`. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ᶠ k : ℕ in Filter.atTop, j * leastTerms k ≤ k * Nat.log 2 k

/-- Bridge: the integer core gives the statement as posed. -/
def H1 : Prop :=
  (∀ j : ℕ, 0 < j → ∀ᶠ k : ℕ in Filter.atTop, j * leastTerms k ≤ k * Nat.log 2 k) →
  (fun k : ℕ => (leastTerms k : ℝ)) =o[Filter.atTop] fun k : ℕ => (k : ℝ) * Real.log k

theorem main : H1 → H2 → type_of% @OMA.S_mo_91375.main := fun h1 h2 => h1 h2

end OMA.R_mo_91375_R1
