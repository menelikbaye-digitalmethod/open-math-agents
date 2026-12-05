import FormalConjectures.GreensOpenProblems.«43»

/-!
# Green 43 (range `[N^0.51, N^0.52)`): the linear lower bound implies `N^{1-o(1)}`

The target is the `N^{1-ε}` lower bound for the sieved set with sieving primes in
`[N^0.51, N^0.52)`. `H2` is the stronger linear form (Green's comment on the same range): some
`c > 0` with `c N ≤ #sieved` for all large `N` and every choice of residues. `H1` is the bridge:
`N^ε → ∞`, so eventually `c N^ε ≥ 1`, i.e. `N^{1-ε} = N / N^ε ≤ c N`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green43_green_43_variants_range_N051_N052_R2

/-- Bridge: a linear lower bound gives the `N^{1-ε}` lower bound for every `ε > 0`. -/
def H1 : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ a : ℕ → ℤ,
      c * N ≤ Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))) →
    Green43.SievedLowerBound (fun N => (N : ℝ) ^ (0.51 : ℝ)) (fun N => (N : ℝ) ^ (0.52 : ℝ))

/-- Linear form: some `c > 0` with `c N ≤ #sieved` for all large `N` and all residue choices. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ a : ℕ → ℤ,
    c * N ≤ Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) ((N : ℝ) ^ (0.52 : ℝ))

theorem main : H1 → H2 → type_of% @Green43.green_43.variants.range_N051_N052 :=
  fun h1 h2 => h1 h2

end OMA.R_Green43_green_43_variants_range_N051_N052_R2
