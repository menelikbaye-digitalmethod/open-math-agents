import FormalConjectures.ErdosProblems.«766»

namespace OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1

/--
Reduces Erdős Problem 766 (`minExtremalNumber_strictMonoOn`) by discharging `k ≤ 4`
unconditionally (where `Set.Ioc k (k ^ 2 / 4)` is empty) and replacing `StrictMonoOn` on `ℕ∞`
with the adjacent-step pure-`ℕ` extremal-number separation condition for `k ≥ 5` and
`k < l`, `l + 1 ≤ k ^ 2 / 4`.
-/
def H1 : Prop :=
  (∀ k : ℕ, 5 ≤ k → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l : ℕ, k < l → l + 1 ≤ k ^ 2 / 4 →
    ∃ G₁ : SimpleGraph (Fin k), G₁.edgeSet.ncard = l ∧
      ∀ G₂ : SimpleGraph (Fin k), G₂.edgeSet.ncard = l + 1 →
        SimpleGraph.extremalNumber n G₁ < SimpleGraph.extremalNumber n G₂) →
  ∀ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
    StrictMonoOn (Erdos766.minExtremalNumber n k) (Set.Ioc k (k ^ 2 / 4))

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l : ℕ, k < l → l + 1 ≤ k ^ 2 / 4 →
    ∃ G₁ : SimpleGraph (Fin k), G₁.edgeSet.ncard = l ∧
      ∀ G₂ : SimpleGraph (Fin k), G₂.edgeSet.ncard = l + 1 →
        SimpleGraph.extremalNumber n G₁ < SimpleGraph.extremalNumber n G₂

theorem main : H1 → H2 → type_of% @Erdos766.erdos_766.variants.minExtremalNumber_strictMonoOn :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos766_erdos_766_variants_minExtremalNumber_strictMonoOn_R1
