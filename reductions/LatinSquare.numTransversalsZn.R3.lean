import FormalConjectures.Paper.LatinSquare

/-!
# Transversals of the cyclic Latin square: an integer core for `c₁ⁿ n! ≤ z_n ≤ c₂ⁿ n!`

The target asks for reals `0 < c₁ < c₂ < 1` with `c₁ⁿ n! ≤ z_n ≤ c₂ⁿ n!` for all odd `n ≥ 3`.
`H2` is the integer core: naturals `a ≥ 3` and `b ≥ 1` with `n! ≤ aⁿ z_n` and
`(b + 1)ⁿ z_n ≤ bⁿ n!` for all odd `n ≥ 3`. `H1` is the bridge: take `c₁ = 1/a ≤ 1/3` and
`c₂ = b/(b + 1) ∈ [1/2, 1)`, so `c₁ < c₂ < 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_LatinSquare_numTransversalsZn_R3



/-- Bridge: integer bounds `n! ≤ aⁿ z_n`, `(b+1)ⁿ z_n ≤ bⁿ n!` give `c₁ = 1/a`, `c₂ = b/(b+1)`. -/
def H1 : Prop :=
  (∃ a b : ℕ, 3 ≤ a ∧ 1 ≤ b ∧ ∀ n ≥ 3, Odd n →
      n.factorial ≤ a ^ n * LatinSquare.z n ∧ (b + 1) ^ n * LatinSquare.z n ≤ b ^ n * n.factorial) →
    ∃ᵉ (c₁ > (0 : ℝ)) (c₂ < (1 : ℝ)) (_ : c₁ < c₂),
      ∀ n ≥ 3, Odd n →
        (LatinSquare.z n : ℝ) ∈ Set.Icc (c₁ ^ n * n.factorial) (c₂ ^ n * n.factorial)

/-- Integer core: naturals `a ≥ 3`, `b ≥ 1` with `n! ≤ aⁿ z_n` and `(b+1)ⁿ z_n ≤ bⁿ n!` for odd `n ≥ 3`. -/
def H2 : Prop :=
  ∃ a b : ℕ, 3 ≤ a ∧ 1 ≤ b ∧ ∀ n ≥ 3, Odd n →
    n.factorial ≤ a ^ n * LatinSquare.z n ∧ (b + 1) ^ n * LatinSquare.z n ≤ b ^ n * n.factorial

theorem main : H1 → H2 → type_of% @LatinSquare.numTransversalsZn :=
  fun h1 h2 => h1 h2

end OMA.R_LatinSquare_numTransversalsZn_R3
