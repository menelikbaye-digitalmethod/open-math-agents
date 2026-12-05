import OMAStatements.S_opg_long_rainbow_arithemtic_progressions

/-!
# Long rainbow arithmetic progressions: an integer core for `T_k = Θ(k²)`

The target asks for real constants `0 < c₁, c₂` with `c₁ k² ≤ T_k ≤ c₂ k²` for all `k ≥ 3`. `H2` is
the integer core: naturals `a > 0` and `b` with `k² ≤ a T_k` and `T_k ≤ b k²` for all `k ≥ 3`.
`H1` is the bridge: take `c₁ = 1/a` and `c₂ = b + 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_long_rainbow_arithemtic_progressions_R1

open OMA.S_opg_long_rainbow_arithemtic_progressions

/-- Bridge: integer constants `a > 0`, `b` with `k² ≤ a T_k ≤ a b k²` give real constants `c₁ = 1/a`, `c₂ = b + 1`. -/
def H1 : Prop :=
  (∃ a b : ℕ, 0 < a ∧ ∀ k : ℕ, 3 ≤ k →
      k ^ 2 ≤ a * OMA.S_opg_long_rainbow_arithemtic_progressions.T k ∧
        OMA.S_opg_long_rainbow_arithemtic_progressions.T k ≤ b * k ^ 2) →
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ k : ℕ, 3 ≤ k →
      c₁ * (k : ℝ) ^ 2 ≤ (OMA.S_opg_long_rainbow_arithemtic_progressions.T k : ℝ) ∧
        (OMA.S_opg_long_rainbow_arithemtic_progressions.T k : ℝ) ≤ c₂ * (k : ℝ) ^ 2

/-- Integer core: naturals `a > 0`, `b` with `k² ≤ a T_k` and `T_k ≤ b k²` for all `k ≥ 3`. -/
def H2 : Prop :=
  ∃ a b : ℕ, 0 < a ∧ ∀ k : ℕ, 3 ≤ k →
    k ^ 2 ≤ a * OMA.S_opg_long_rainbow_arithemtic_progressions.T k ∧
      OMA.S_opg_long_rainbow_arithemtic_progressions.T k ≤ b * k ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_opg_long_rainbow_arithemtic_progressions.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_long_rainbow_arithemtic_progressions_R1
