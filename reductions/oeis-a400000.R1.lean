import OMAStatements.S_oeis_a400000

/-!
# A400000: an integer core for `limsup S(n)/n ≤ 3`

The target asks, for every city-building sequence `a` and `ε > 0`, that eventually `S(n)/n ≤ 3 + ε`, where
`S(n) = Σ_{k<n} a(k)`. `H2` is the integer core (same hypothesis on `a`): for every natural `m`, eventually
`(m+1)·S(n) ≤ (3(m+1)+1)·n`. `H1` is the bridge: that is `S(n)/n ≤ 3 + 1/(m+1)`, and every `ε > 0` exceeds some
`1/(m+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a400000_R1

open Filter Asymptotics

/-- Bridge: the integer bounds `(m+1)S(n) ≤ (3(m+1)+1)n` give `S(n)/n ≤ 3 + ε` eventually. -/
def H1 : Prop :=
  (∀ a : ℕ → ℕ, OMA.S_oeis_a400000.IsCityBuildingSeq a →
      ∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop, (m + 1) * (∑ k ∈ Finset.range n, a k : ℕ) ≤ (3 * (m + 1) + 1) * n) →
    ∀ a : ℕ → ℕ, OMA.S_oeis_a400000.IsCityBuildingSeq a →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in Filter.atTop, (((∑ k ∈ Finset.range n, a k : ℕ) : ℕ) : ℝ) / (n : ℝ) ≤ 3 + ε

/-- Integer core: for each `m`, eventually `(m+1)·S(n) ≤ (3(m+1)+1)·n`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a400000.IsCityBuildingSeq a →
      ∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop, (m + 1) * (∑ k ∈ Finset.range n, a k : ℕ) ≤ (3 * (m + 1) + 1) * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400000.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a400000_R1
