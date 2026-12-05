import OMAStatements.S_mo_212361

/-!
# MO 212361: an integer core for `cr(n)/n⁴ → 1/24`

The target asks that the fewest diagonal crossings satisfy `f(n)/n⁴ → 1/24`. `H2` is the integer core: for every
natural `k` there is `N` with `(k+1)·|24 f(n) - n⁴| < 24 n⁴` for all `n ≥ N`. `H1` is the bridge:
`|f(n)/n⁴ - 1/24| = |24 f(n) - n⁴|/(24 n⁴) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_mo_212361_R1

open Filter Asymptotics

/-- Bridge: the integer bounds `(k+1)|24 f(n) - n⁴| < 24 n⁴` give `f(n)/n⁴ → 1/24`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |24 * ((OMA.S_mo_212361.fewestCrossings n : ℕ) : ℤ) - 1 * (n : ℤ) ^ 4| < 24 * (n : ℤ) ^ 4) →
    Filter.Tendsto (fun n : ℕ => (OMA.S_mo_212361.fewestCrossings n : ℝ) / (n : ℝ) ^ 4)
      Filter.atTop (nhds (1 / 24 : ℝ))

/-- Integer core: for each `k`, eventually `(k+1)|24 f(n) - n⁴| < 24 n⁴`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |24 * ((OMA.S_mo_212361.fewestCrossings n : ℕ) : ℤ) - 1 * (n : ℤ) ^ 4| < 24 * (n : ℤ) ^ 4

theorem main : H1 → H2 → type_of% @OMA.S_mo_212361.main := fun h1 h2 => h1 h2

end OMA.R_mo_212361_R1
