import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R3

-- Credit: @Oceanswave

/-!
# Meyniel's Conjecture: Nowakowski–Winkler Corner-Retraction and `Fin n` Canonicalization

`MeynielConjecture.meyniel_conjecture.R3.H2` asks for `C : ℕ` such that every finite connected
simple graph `G` on an arbitrary finite type `V` satisfies
`MeynielConjecture.copNumber G ^ 2 ≤ C * Fintype.card V`.

This reduction performs two classical graph-theoretic simplifications:
1. **Canonicalization to `Fin n`**: graph isomorphism invariance of `copNumber` eliminates the
   arbitrary finite vertex type `V : Type` in favor of `Fin n`.
2. **Nowakowski–Winkler corner retraction (1983)**: if `G` contains a **corner** (a vertex `v`
   adjacent to a vertex `u ≠ v` whose closed neighborhood contains `N_G[v]`, i.e., `G.Adj u v`
   and `∀ w, G.Adj v w → w = u ∨ G.Adj u w`), then retracting `v ↦ u` onto `G - v` preserves
   connectedness and satisfies `copNumber G ≤ copNumber (G - v)`. Iterating corner removal by
   strong induction discharges all dismantlable graphs (in particular all connected graphs on
   `n ≤ 3` vertices) and reduces Meyniel's conjecture to **corner-free connected graphs on
   `Fin n` with `4 ≤ n`**.

* `H1`: Bridge proving that Meyniel's integer square bound (`1 ≤ C`) for all corner-free connected
  graphs on `Fin n` (`4 ≤ n`) implies the bound for all finite connected graphs `G` on arbitrary `V`.
* `H2`: Meyniel's integer square bound (`1 ≤ C`) restricted to corner-free connected graphs on
  `Fin n` with `4 ≤ n`.
-/

namespace OMA.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1

/-- Bridge: `copNumber` isomorphism invariance and Nowakowski–Winkler corner retraction reduce
Meyniel's integer square bound from all finite connected graphs to corner-free connected graphs on
`Fin n` with `4 ≤ n`. -/
def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C →
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 4 ≤ n →
      (∀ u v : Fin n, u ≠ v → G.Adj u v → ∃ w : Fin n, G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w) →
      MeynielConjecture.copNumber G ^ 2 ≤ C * n) →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      MeynielConjecture.copNumber G ^ 2 ≤ C * Fintype.card V

/-- Meyniel's integer square bound (`1 ≤ C`) restricted to corner-free connected simple graphs on
`Fin n` with `4 ≤ n`. -/
def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 4 ≤ n →
      (∀ u v : Fin n, u ≠ v → G.Adj u v → ∃ w : Fin n, G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w) →
      MeynielConjecture.copNumber G ^ 2 ≤ C * n

theorem main : H1 → H2 → OMA.R_MeynielConjecture_meyniel_conjecture_R3.H2 := by
  intro h1 h2
  obtain ⟨C, hC1, hcf⟩ := h2
  exact ⟨C, h1 C hC1 hcf⟩

end OMA.R_MeynielConjecture_meyniel_conjecture_R3_H2_R1
