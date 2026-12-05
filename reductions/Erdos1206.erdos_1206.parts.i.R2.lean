import FormalConjectures.ErdosProblems.«1206»

/-!
# Erdős Problem 1206 (i): an integer core for linear-size Sidon sets of cubes

The target asks for a real `c > 0` such that, for large `N`, some Sidon set `S` of cubes `n³` with
`1 ≤ n ≤ N` has `|S| ≥ c N`. `H2` is the integer core: a natural `k > 0` such that, for large `N`,
some such Sidon set has `N ≤ k |S|`. `H1` is the bridge: take `c = 1/k`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1206_erdos_1206_parts_i_R2

open Filter

/-- Bridge: `N ≤ k |S|` for a natural `k > 0` gives `|S| ≥ N/k`. -/
def H1 : Prop :=
  (∃ k : ℕ, 0 < k ∧ ∀ᶠ N in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧ N ≤ k * S.card) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop, ∃ S : Finset ℕ,
      S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
      IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ)

/-- Integer core: some natural `k > 0` such that for large `N` a Sidon set of cubes has `N ≤ k |S|`. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ᶠ N in Filter.atTop, ∃ S : Finset ℕ,
    S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
    IsSidon (S : Set ℕ) ∧ N ≤ k * S.card

theorem main : H1 → H2 → type_of% @Erdos1206.erdos_1206.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1206_erdos_1206_parts_i_R2
