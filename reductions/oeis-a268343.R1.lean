import OMAStatements.S_oeis_a268343

/-!
# A268343 (hermit primes): an integer core for the limit `1/4`

The target asks that `H(x)/π(x) → 1/4`. `H2` is the integer core: for every natural `k` there is `N`
with `(k+1)·|4·H(x) - 1·π(x)| < 4·π(x)` for all `x ≥ N`. `H1` is the bridge:
`|H(x)/π(x) - 1/4| = |4·H(x) - 1·π(x)| / (4·π(x)) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a268343_R1

open Filter Asymptotics

/-- Bridge: the integer bounds give `H(x)/π(x) → 1/4`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N,
      ((k : ℤ) + 1) * |4 * (((OMA.S_oeis_a268343.hermitCount x) : ℕ) : ℤ) - 1 * (((Nat.primeCounting x) : ℕ) : ℤ)| < 4 * (((Nat.primeCounting x) : ℕ) : ℤ)) →
    Filter.Tendsto (fun x : ℕ => (OMA.S_oeis_a268343.hermitCount x : ℝ) / (Nat.primeCounting x : ℝ)) Filter.atTop (nhds (1 / 4))

/-- Integer core: for each `k`, eventually `(k+1)|4·H(x) - 1·π(x)| < 4·π(x)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N,
      ((k : ℤ) + 1) * |4 * (((OMA.S_oeis_a268343.hermitCount x) : ℕ) : ℤ) - 1 * (((Nat.primeCounting x) : ℕ) : ℤ)| < 4 * (((Nat.primeCounting x) : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268343.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a268343_R1
