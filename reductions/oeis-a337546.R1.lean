import OMAStatements.S_oeis_a337546

/-!
# A337546: an integer core for the density of zeros `1/2`

The target is a conjunction; its second conjunct asks that the proportion of zeros among `a(1..n)` tends to `1/2`.
`H2` keeps the other three conjuncts verbatim and replaces that one by its integer core: for every natural `k`
there is `N₀` with `(k+1)·|2·Z(n) - n| < 2n` for all `n ≥ N₀`. `H1` is the bridge:
`|Z(n)/n - 1/2| = |2Z(n) - n|/(2n) < 1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a337546_R1

open Filter Asymptotics

/-- Bridge: the integer core gives `Z(n)/n → 1/2`; the other conjuncts pass through. -/
def H1 : Prop :=
  ((∀ i L : ℕ, 1 ≤ i → 1 ≤ L → ¬ ∀ j < 2 * L, OMA.S_oeis_a337546.a (i + j) = OMA.S_oeis_a337546.a (i + j + L)) ∧
    (∀ k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ((k : ℤ) + 1) * |2 * ((((Finset.Icc 1 n).filter fun i => OMA.S_oeis_a337546.a i = 0).card : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| < 2 * ((n : ℕ) : ℤ)) ∧
    (∀ i L N : ℕ, 1 ≤ i → ∃ k, N ≤ k ∧ OMA.S_oeis_a337546.seg k L = OMA.S_oeis_a337546.seg i L) ∧
    (∀ i L : ℕ, 1 ≤ i → ∃ k, 1 ≤ k ∧ OMA.S_oeis_a337546.seg k L = (OMA.S_oeis_a337546.seg i L).reverse)) →
    (∀ i L : ℕ, 1 ≤ i → 1 ≤ L → ¬ ∀ j < 2 * L, OMA.S_oeis_a337546.a (i + j) = OMA.S_oeis_a337546.a (i + j + L)) ∧
    Filter.Tendsto (fun n : ℕ => (((((Finset.Icc 1 n).filter fun i => OMA.S_oeis_a337546.a i = 0).card : ℝ) / n))) Filter.atTop (nhds (1 / 2)) ∧
    (∀ i L N : ℕ, 1 ≤ i → ∃ k, N ≤ k ∧ OMA.S_oeis_a337546.seg k L = OMA.S_oeis_a337546.seg i L) ∧
    (∀ i L : ℕ, 1 ≤ i → ∃ k, 1 ≤ k ∧ OMA.S_oeis_a337546.seg k L = (OMA.S_oeis_a337546.seg i L).reverse)

/-- The integer core for `2Z(n) - n` together with the three other conjuncts. -/
def H2 : Prop :=
  (∀ i L : ℕ, 1 ≤ i → 1 ≤ L → ¬ ∀ j < 2 * L, OMA.S_oeis_a337546.a (i + j) = OMA.S_oeis_a337546.a (i + j + L)) ∧
    (∀ k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ((k : ℤ) + 1) * |2 * ((((Finset.Icc 1 n).filter fun i => OMA.S_oeis_a337546.a i = 0).card : ℕ) : ℤ) - 1 * ((n : ℕ) : ℤ)| < 2 * ((n : ℕ) : ℤ)) ∧
    (∀ i L N : ℕ, 1 ≤ i → ∃ k, N ≤ k ∧ OMA.S_oeis_a337546.seg k L = OMA.S_oeis_a337546.seg i L) ∧
    (∀ i L : ℕ, 1 ≤ i → ∃ k, 1 ≤ k ∧ OMA.S_oeis_a337546.seg k L = (OMA.S_oeis_a337546.seg i L).reverse)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337546.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a337546_R1
