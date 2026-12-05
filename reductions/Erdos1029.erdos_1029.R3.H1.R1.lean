import OMAReductions.R_Erdos1029_erdos_1029_R3
import Mathlib

-- Reduction Erdos1029.erdos_1029.R3.H1.R1 of step Erdos1029.erdos_1029.R3.H1
-- Credit: @alpofreely

/-!
# Pure Graph-Amplification and Asymmetric Alteration Reduction for `Erdos1029.erdos_1029.R3.H1`

Reduces `Erdos1029.erdos_1029.R3.H1` (`∃ δ > 0, ∀ᶠ k, (2^(1/4) + δ) * R(k, k) ≤ R(k + 1, k)`)
by completely eliminating `SimpleGraph.classicalRamsey` from the open combinatorial target:

* `H1` (Critical Diagonal Witness Existence + Asymmetric Clique-Alteration Theorem for
  `classicalRamsey`, standalone provable theorem):
  (1) for all `a ≥ 1`, `1 ≤ classicalRamsey a a` and there exists a `(K_a, K_a)`-free witness
  graph on `classicalRamsey a a - 1` vertices;
  (2) any graph on `Fin M` whose red `a`-cliques and blue `b`-cliques total at most `B` proves
  `M - B < classicalRamsey a b`.
* `H2` (Pure Graph-Theoretic `(2^(1/4) + δ)`-Asymmetric Amplification Operator):
  there exists `δ > 0` such that eventually for all `k`, given any `(K_k, K_k)`-free graph `H`
  on `Fin N`, there exist `M, B` and a graph `G` on `Fin M` whose red `(k + 1)`-cliques and blue
  `k`-cliques total at most `B` with `(2^(1/4) + δ) * (N + 1) ≤ (M - B) + 1`.
  Lossless: any `(K_{k+1}, K_k)`-free graph on `R(k + 1, k) - 1` vertices satisfies `H2` with
  `B = 0`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R3_H1_R1

open Filter Finset SimpleGraph
open scoped Classical

/-- Critical Diagonal Witness Existence and Asymmetric Clique-Alteration Theorem for
`classicalRamsey`:
(1) for all `a ≥ 1`, `1 ≤ classicalRamsey a a` and a `(K_a, K_a)`-free graph exists on
`classicalRamsey a a - 1` vertices;
(2) any graph `G` on `Fin M` with at most `B` total red `a`-cliques and blue `b`-cliques
witnesses `M - B < classicalRamsey a b`. -/
def H1 : Prop :=
  (∀ a : ℕ, 1 ≤ a →
    1 ≤ SimpleGraph.classicalRamsey a a ∧
    ∃ H : SimpleGraph (Fin (SimpleGraph.classicalRamsey a a - 1)),
      H.CliqueFree a ∧ Hᶜ.CliqueFree a) ∧
  (∀ (M B a b : ℕ) (G : SimpleGraph (Fin M)),
    1 ≤ a → 1 ≤ b →
    (((Finset.univ : Finset (Fin M)).powersetCard a).filter
      (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)))).card +
    (((Finset.univ : Finset (Fin M)).powersetCard b).filter
      (fun S : Finset (Fin M) => Gᶜ.IsClique (S : Set (Fin M)))).card ≤ B →
    M - B < SimpleGraph.classicalRamsey a b)

/-- Pure Graph-Theoretic `(2^(1/4) + δ)`-Asymmetric Amplification Operator:
there exists `δ > 0` such that eventually for all `k`, any `(K_k, K_k)`-free graph `H` on
`Fin N` can be amplified to a graph `G` on `Fin M` with at most `B` total red `(k + 1)`-cliques
and blue `k`-cliques satisfying `(√√2 + δ) * (N + 1) ≤ (M - B) + 1`. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (N : ℕ) (H : SimpleGraph (Fin N)),
      H.CliqueFree k → Hᶜ.CliqueFree k →
      ∃ (M B : ℕ) (G : SimpleGraph (Fin M)),
        (((Finset.univ : Finset (Fin M)).powersetCard (k + 1)).filter
          (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)))).card +
        (((Finset.univ : Finset (Fin M)).powersetCard k).filter
          (fun S : Finset (Fin M) => Gᶜ.IsClique (S : Set (Fin M)))).card ≤ B ∧
        (Real.sqrt (Real.sqrt 2) + δ) * ((N : ℝ) + 1) ≤ (((M - B : ℕ) : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R3.H1 := by
  rintro ⟨hCrit, hAlt⟩ ⟨δ, hδ, hAmp⟩
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hAmp, Filter.eventually_ge_atTop 1] with k hkAmp hk1
  obtain ⟨hRpos, H, hHred, hHblue⟩ := hCrit k hk1
  obtain ⟨M, B, G, hBad, hScale⟩ :=
    hkAmp (SimpleGraph.classicalRamsey k k - 1) H hHred hHblue
  have hlt : M - B < SimpleGraph.classicalRamsey (k + 1) k :=
    hAlt M B (k + 1) k G (by omega) hk1 hBad
  have hSubAdd : ((SimpleGraph.classicalRamsey k k - 1 : ℕ) : ℝ) + 1 =
      (SimpleGraph.classicalRamsey k k : ℝ) := by
    have hnat : SimpleGraph.classicalRamsey k k - 1 + 1 = SimpleGraph.classicalRamsey k k := by
      omega
    exact_mod_cast hnat
  have hUpper : (((M - B : ℕ) : ℝ) + 1) ≤ (SimpleGraph.classicalRamsey (k + 1) k : ℝ) := by
    have hnat : M - B + 1 ≤ SimpleGraph.classicalRamsey (k + 1) k := Nat.succ_le_of_lt hlt
    exact_mod_cast hnat
  calc
    (Real.sqrt (Real.sqrt 2) + δ) * (SimpleGraph.classicalRamsey k k : ℝ)
        = (Real.sqrt (Real.sqrt 2) + δ) *
            (((SimpleGraph.classicalRamsey k k - 1 : ℕ) : ℝ) + 1) := by
          rw [hSubAdd]
    _ ≤ (((M - B : ℕ) : ℝ) + 1) := hScale
    _ ≤ (SimpleGraph.classicalRamsey (k + 1) k : ℝ) := hUpper

end OMA.R_Erdos1029_erdos_1029_R3_H1_R1
