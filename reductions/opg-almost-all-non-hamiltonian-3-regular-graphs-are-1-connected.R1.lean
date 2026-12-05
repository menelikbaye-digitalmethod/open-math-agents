import OMAStatements.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected

/-!
# Non-Hamiltonian cubic graphs: an integer core for `NHB(n)/NH(n) → 1`

The target is a real limit of a quotient. `H2` is the integer core: for every `m ≥ 1` there is
`N₀` such that every `n ≥ N₀` has `NH(n) ≥ 1`, `m NHB(n) ≤ (m+1) NH(n)` and `m NH(n) ≤ (m+1) NHB(n)`.
`H1` is the bridge: dividing by `m NH(n)` gives `1 - 1/m ≤ NHB(n)/NH(n) ≤ 1 + 1/m`, and taking
`m > 1/ε` gives convergence to `1`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected_R1

/-- Bridge: two-sided integer ratio bounds for every `m` give `NHB(n)/NH(n) → 1`. -/
def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NH n ∧
      m * OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NHB n ≤ (m + 1) * OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NH n ∧
      m * OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NH n ≤ (m + 1) * OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NHB n) →
    Filter.Tendsto (fun n : ℕ => (OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NHB n : ℝ) /
      OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NH n) Filter.atTop (nhds 1)

/-- Integer core: `NHB(n)/NH(n) ∈ [m/(m+1), (m+1)/m]` eventually, cleared to `ℕ`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NH n ∧
    m * OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NHB n ≤ (m + 1) * OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NH n ∧
    m * OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NH n ≤ (m + 1) * OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.NHB n

theorem main : H1 → H2 → type_of% @OMA.S_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected.main := fun h1 h2 => h1 h2

end OMA.R_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected_R1
