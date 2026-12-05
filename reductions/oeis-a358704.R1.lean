import OMAStatements.S_oeis_a358704

/-!
# A358704: an integer core for `q(m)/p(m) → 2` along `B`

The target asks that `q(m)/p(m) → 2` as `m → ∞` within `B`. `H2` is the integer core: for every natural `k` there is
`N` with `(k+1)·|q(m) - 2p(m)| < p(m)` for all `m ≥ N` in `B`. `H1` is the bridge:
`|q(m)/p(m) - 2| = |q(m) - 2p(m)|/p(m) < 1/(k+1)`, eventually in `atTop ⊓ 𝓟 B`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a358704_R1

open Filter Asymptotics

/-- Bridge: the integer bounds on `B` give `q(m)/p(m) → 2` along `atTop ⊓ 𝓟 B`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, m ∈ OMA.S_oeis_a358704.B →
      ((k : ℤ) + 1) * |1 * ((OMA.S_oeis_a358704.q m : ℕ) : ℤ) - 2 * ((OMA.S_oeis_a358704.p m : ℕ) : ℤ)| < 1 * ((OMA.S_oeis_a358704.p m : ℕ) : ℤ)) →
    Filter.Tendsto (fun m => (OMA.S_oeis_a358704.q m : ℝ) / (OMA.S_oeis_a358704.p m : ℝ)) (Filter.atTop ⊓ Filter.principal OMA.S_oeis_a358704.B) (nhds 2)

/-- Integer core: for each `k`, eventually on `B`, `(k+1)|q(m) - 2p(m)| < p(m)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, m ∈ OMA.S_oeis_a358704.B →
      ((k : ℤ) + 1) * |1 * ((OMA.S_oeis_a358704.q m : ℕ) : ℤ) - 2 * ((OMA.S_oeis_a358704.p m : ℕ) : ℤ)| < 1 * ((OMA.S_oeis_a358704.p m : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358704.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a358704_R1
