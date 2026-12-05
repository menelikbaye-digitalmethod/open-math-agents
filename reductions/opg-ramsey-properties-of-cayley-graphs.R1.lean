import OMAStatements.S_opg_ramsey_properties_of_cayley_graphs

/-!
# Ramsey properties of Cayley graphs (Alon): an integer core with binary logarithms

The target bounds cliques and independent sets by `c log |G|` with the natural logarithm and a
real constant. `H2` is the integer core: a natural `C` such that every finite abelian group with
`|G| ≥ 2` has a symmetric `S` whose Cayley graph has cliques and independent sets of size at most
`C log₂ |G|`, with `log₂ = Nat.log 2`. `H1` is the bridge: `2^(log₂ n) ≤ n` and `log 2 > 1/2`
give `log₂ n ≤ 2 log n`, so `c = 2C` works.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_ramsey_properties_of_cayley_graphs_R1

open OMA.S_opg_ramsey_properties_of_cayley_graphs

/-- Bridge: the binary-logarithm integer bounds give the real logarithmic bounds. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G], 2 ≤ Fintype.card G →
      ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
        (∀ t : Finset G, (cayley S).IsClique (t : Set G) → t.card ≤ C * Nat.log 2 (Fintype.card G)) ∧
        (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
          t.card ≤ C * Nat.log 2 (Fintype.card G))) →
    ∃ c : ℝ, ∀ (G : Type) [AddCommGroup G] [Fintype G], 2 ≤ Fintype.card G →
      ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
        (∀ t : Finset G, (cayley S).IsClique (t : Set G) →
          (t.card : ℝ) ≤ c * Real.log (Fintype.card G)) ∧
        (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
          (t.card : ℝ) ≤ c * Real.log (Fintype.card G))

/-- Integer core: cliques and independent sets of size at most `C log₂ |G|`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G], 2 ≤ Fintype.card G →
    ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
      (∀ t : Finset G, (cayley S).IsClique (t : Set G) → t.card ≤ C * Nat.log 2 (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
        t.card ≤ C * Nat.log 2 (Fintype.card G))

theorem main : H1 → H2 → type_of% @OMA.S_opg_ramsey_properties_of_cayley_graphs.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_ramsey_properties_of_cayley_graphs_R1
