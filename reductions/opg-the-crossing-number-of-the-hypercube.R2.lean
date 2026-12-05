import OMAStatements.S_opg_the_crossing_number_of_the_hypercube

/-!
# Crossing number of the hypercube: an integer core for `cr(Q_d)/4^d → 5/32`

The target asks that `cr(Q_d)/4^d → 5/32`. `H2` is the integer core: for every natural `k` there is `N` with
`(k+1)·|32 cr(Q_d) - 5·4^d| < 32·4^d` for all `d ≥ N`. `H1` is the bridge:
`|cr(Q_d)/4^d - 5/32| = |32 cr(Q_d) - 5·4^d| / (32·4^d) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_the_crossing_number_of_the_hypercube_R2

open Filter Asymptotics

/-- Bridge: the integer bounds `(k+1)|32 cr - 5·4^d| < 32·4^d` give `cr(Q_d)/4^d → 5/32`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ d ≥ N,
      ((k : ℤ) + 1) * |32 * ((OMA.S_opg_the_crossing_number_of_the_hypercube.cr (OMA.S_opg_the_crossing_number_of_the_hypercube.hypercube d) : ℕ) : ℤ) - 5 * 4 ^ d| < 32 * 4 ^ d) →
    Filter.Tendsto (fun d : ℕ => (OMA.S_opg_the_crossing_number_of_the_hypercube.cr (OMA.S_opg_the_crossing_number_of_the_hypercube.hypercube d) : ℝ) / 4 ^ d) Filter.atTop (nhds (5 / 32))

/-- Integer core: for each `k`, eventually `(k+1)|32 cr(Q_d) - 5·4^d| < 32·4^d`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ d ≥ N,
      ((k : ℤ) + 1) * |32 * ((OMA.S_opg_the_crossing_number_of_the_hypercube.cr (OMA.S_opg_the_crossing_number_of_the_hypercube.hypercube d) : ℕ) : ℤ) - 5 * 4 ^ d| < 32 * 4 ^ d

theorem main : H1 → H2 → type_of% @OMA.S_opg_the_crossing_number_of_the_hypercube.main := fun h1 h2 => h1 h2

end OMA.R_opg_the_crossing_number_of_the_hypercube_R2
