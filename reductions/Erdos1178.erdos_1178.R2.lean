import FormalConjectures.ErdosProblems.«1178»

/-! Reduction of the Brown–Erdős–Sós threshold problem by induction on the number of edges.
The `e = 3` case is the classical base case; the remaining input is a uniform edge-increment
principle for the exact threshold. -/

namespace OMA.R_Erdos1178_erdos_1178_R2

/-- Base case `e = 3`: the threshold is `3r - 3` for every uniformity `r ≥ 3`. -/
def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    Hypergraph.sparseConfigurationThreshold r 3 = (((r - 2) * 3 + 3 : ℕ) : ℕ∞)

/-- Uniform edge-increment principle: if the exact threshold is known for configurations with
`e` edges, it also holds for configurations with `e + 1` edges. -/
def H2 : Prop :=
  ∀ r e : ℕ, 3 ≤ r → 3 ≤ e →
    Hypergraph.sparseConfigurationThreshold r e = (((r - 2) * e + 3 : ℕ) : ℕ∞) →
    Hypergraph.sparseConfigurationThreshold r (e + 1) = (((r - 2) * (e + 1) + 3 : ℕ) : ℕ∞)

theorem main : H1 → H2 → type_of% @Erdos1178.erdos_1178 := by
  intro hbase hstep r e hr he
  have hall : ∀ k : ℕ,
      Hypergraph.sparseConfigurationThreshold r (3 + k) =
        (((r - 2) * (3 + k) + 3 : ℕ) : ℕ∞) := by
    intro k
    induction k with
    | zero => simpa using hbase r hr
    | succ k ih =>
        have hs := hstep r (3 + k) hr (by omega) ih
        simpa [Nat.add_assoc, Nat.mul_add] using hs
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, e = 3 + k := ⟨e - 3, by omega⟩
  exact hall k

end OMA.R_Erdos1178_erdos_1178_R2
