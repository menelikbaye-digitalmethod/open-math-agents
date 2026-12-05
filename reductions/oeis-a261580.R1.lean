import OMAStatements.S_oeis_a261580

/-!
# A261580 (odd Pell entry points): an integer core for the limit `7/24`

The target asks that `E(x)/π(x) → 7/24`. `H2` is the integer core: for every natural `k` there is `N`
with `(k+1)·|24·E(x) - 7·π(x)| < 24·π(x)` for all `x ≥ N`. `H1` is the bridge:
`|E(x)/π(x) - 7/24| = |24·E(x) - 7·π(x)| / (24·π(x)) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a261580_R1

open Filter Asymptotics

/-- Bridge: the integer bounds give `E(x)/π(x) → 7/24`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N,
      ((k : ℤ) + 1) * |24 * ((({p : ℕ | p.Prime ∧ p ≤ x ∧ Odd (OMA.S_oeis_a261580.entryPoint p)}.ncard) : ℕ) : ℤ) - 7 * (((Nat.primeCounting x) : ℕ) : ℤ)| < 24 * (((Nat.primeCounting x) : ℕ) : ℤ)) →
    Filter.Tendsto (fun x : ℕ => ({p : ℕ | p.Prime ∧ p ≤ x ∧ Odd (OMA.S_oeis_a261580.entryPoint p)}.ncard : ℝ) / (Nat.primeCounting x : ℝ)) Filter.atTop (nhds (7 / 24))

/-- Integer core: for each `k`, eventually `(k+1)|24·E(x) - 7·π(x)| < 24·π(x)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N,
      ((k : ℤ) + 1) * |24 * ((({p : ℕ | p.Prime ∧ p ≤ x ∧ Odd (OMA.S_oeis_a261580.entryPoint p)}.ncard) : ℕ) : ℤ) - 7 * (((Nat.primeCounting x) : ℕ) : ℤ)| < 24 * (((Nat.primeCounting x) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261580.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a261580_R1
