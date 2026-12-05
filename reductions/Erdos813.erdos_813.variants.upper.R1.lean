import FormalConjectures.ErdosProblems.«813»

namespace OMA.R_Erdos813_erdos_813_variants_upper_R1

/--
Reduces the open upper half of Erdős Problem 813 (`∃ c₂ > 0, h(n) = O(n^(1/2 - c₂))`) to a
purely combinatorial `ℕ`-polynomial statement: there exist integers `q ≥ 3` and `C > 0` such that
for every `n ≥ 7`, there is a `SimpleGraph (Fin n)` in which every 7 vertices contain a triangle
and which is `(k + 1)`-clique-free for some `k` with `k ^ (2 * q) ≤ C * n ^ (q - 2)`.
-/
def H1 : Prop :=
  (∃ q : ℕ, 3 ≤ q ∧ ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 7 ≤ n →
    ∃ G : SimpleGraph (Fin n),
      (∀ S : Finset (Fin n), S.card = 7 → ∃ t ⊆ S, G.IsNClique 3 t) ∧
      ∃ k : ℕ, k ^ (2 * q) ≤ C * n ^ (q - 2) ∧ G.CliqueFree (k + 1)) →
  ∃ c₂ > (0 : ℝ), Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ ↦ (Erdos813.h n : ℝ)) (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - c₂ : ℝ))

def H2 : Prop :=
  ∃ q : ℕ, 3 ≤ q ∧ ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 7 ≤ n →
    ∃ G : SimpleGraph (Fin n),
      (∀ S : Finset (Fin n), S.card = 7 → ∃ t ⊆ S, G.IsNClique 3 t) ∧
      ∃ k : ℕ, k ^ (2 * q) ≤ C * n ^ (q - 2) ∧ G.CliqueFree (k + 1)

theorem main : H1 → H2 → type_of% @Erdos813.erdos_813.variants.upper :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos813_erdos_813_variants_upper_R1
