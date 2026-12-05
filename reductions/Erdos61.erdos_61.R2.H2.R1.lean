import OMAReductions.R_Erdos61_erdos_61_R2

-- Reduction Erdos61.erdos_61.R2.H2.R1 of step Erdos61.erdos_61.R2.H2
-- Credit: @Oceanswave

/-!
# Small-Graph (`m ≤ 3`) Elimination & Complement-Density Reduction of Erdős–Hajnal (`Erdos61`)

Reduces `OMA.R_Erdos61_erdos_61_R2.H2` (the integer-exponent Erdős–Hajnal core for all finite
forbidden induced subgraphs `H : SimpleGraph (Fin m)`) to graphs on `m ≥ 4` vertices with at most
half the maximum number of edges:

* `H1`: **Small-Graph (`m ≤ 3`) Solution & Complement Symmetry** —
  1. Proves the integer Erdős–Hajnal bound unconditionally for every graph `H : SimpleGraph (Fin m)`
     with `m ≤ 3` (all cases `m = 0, 1, 2` and all 8 graphs on `Fin 3`, covering `K_3`, `E_3`,
     `P_3`, and `K_2 + K_1` with `k = 3` via greedy closed-neighborhood independent sets).
  2. Proves complement symmetry (`G` is `Hᶜ`-free iff `Gᶜ` is `H`-free, with
     `Gᶜ.indepNum = G.cliqueNum` and `Gᶜ.cliqueNum = G.indepNum`) and the edge-density dichotomy
     that either `H` or `Hᶜ` has at most `m * (m - 1) / 2` directed edges.
* `H2`: **Sparse `m ≥ 4` Core** — the integer Erdős–Hajnal property restricted to `4 ≤ m` and
  graphs `H : SimpleGraph (Fin m)` satisfying
  `2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1)`.
-/

namespace OMA.R_Erdos61_erdos_61_R2_H2_R1

open Filter SimpleGraph
open scoped Classical

/-- Unconditional integer Erdős–Hajnal bound for all `m ≤ 3`, complement symmetry, and
half-density dichotomy for directed adjacency pairs. -/
def H1 : Prop :=
  (∀ (m : ℕ), m ≤ 3 → ∀ (H : SimpleGraph (Fin m)),
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k) ∧
  (∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    (∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin m ↪ Fin n, Hᶜ = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k) →
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k) ∧
  (∀ (m : ℕ) (H : SimpleGraph (Fin m)),
    2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1) ∨
    2 * (Finset.univ.filter fun p : Fin m × Fin m => Hᶜ.Adj p.1 p.2).card ≤ m * (m - 1))

/-- Sparse `m ≥ 4` Erdős–Hajnal core: forbidden graphs on `m ≥ 4` vertices with at most half the
maximum edge density. -/
def H2 : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ (H : SimpleGraph (Fin m)),
    2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1) →
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k

theorem main : H1 → H2 → OMA.R_Erdos61_erdos_61_R2.H2 := by
  intro h1 h2 m H
  obtain ⟨hsmall, hcompl, hdens⟩ := h1
  by_cases hm : m ≤ 3
  · exact hsmall m hm H
  · have hm4 : 4 ≤ m := by omega
    rcases hdens m H with hH | hHc
    · exact h2 m hm4 H hH
    · exact hcompl m H (h2 m hm4 Hᶜ (by convert hHc))

end OMA.R_Erdos61_erdos_61_R2_H2_R1
