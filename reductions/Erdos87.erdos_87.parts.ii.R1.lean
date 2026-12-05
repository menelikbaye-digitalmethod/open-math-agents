import FormalConjectures.ErdosProblems.«87»

open Filter

namespace OMA.R_Erdos87_erdos_87_parts_ii_R1

/-- Transporting finite graphs onto canonical `Fin n` vertex sets, proving graph-Ramsey
finiteness, and unpacking `chromaticNumber = k`, `diagonalGraphRamsey`, and `diagonalRamsey`
eliminates `V : Type`, `Fintype`, `sInf`, `ℕ∞`, and `ℝ`, reducing Erdős Problem 87(ii) to
pure-`ℕ` graph-Ramsey embedding witnesses. -/
def H1 : Prop :=
  (∃ M K : ℕ, 1 ≤ M ∧ ∀ k : ℕ, K ≤ k → ∃ m : ℕ,
      (∀ C : SimpleGraph (Fin m),
        (∃ S : Finset (Fin m), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C.Adj u v) ∨
        (∃ T : Finset (Fin m), T.card = k ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ C.Adj u v)) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∃ col : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → col u ≠ col v) →
        (∀ col : Fin n → Fin (k - 1), ∃ u v : Fin n, G.Adj u v ∧ col u = col v) →
        ∀ r : ℕ, M * r ≤ m →
          ∃ C : SimpleGraph (Fin r),
            (∀ f : Fin n → Fin r, Function.Injective f → ∃ u v : Fin n, G.Adj u v ∧ ¬ C.Adj (f u) (f v)) ∧
            (∀ f : Fin n → Fin r, Function.Injective f → ∃ u v : Fin n, G.Adj u v ∧ C.Adj (f u) (f v))) →
  ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.chromaticNumber = (k : ℕ∞) →
      (SimpleGraph.diagonalGraphRamsey G : ℝ) > c * (SimpleGraph.diagonalRamsey k : ℝ)

/-- There exist `M ≥ 1` and `K` such that for all `k ≥ K`, some `m` forces a monochromatic
`k`-clique or `k`-independent set on `Fin m`, while for every `k`-chromatic graph `G` on `Fin n`
and every `r` with `M * r ≤ m`, some graph `C` on `Fin r` avoids copies of `G` in both `C` and
`Cᶜ`. -/
def H2 : Prop :=
  ∃ M K : ℕ, 1 ≤ M ∧ ∀ k : ℕ, K ≤ k → ∃ m : ℕ,
    (∀ C : SimpleGraph (Fin m),
      (∃ S : Finset (Fin m), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → C.Adj u v) ∨
      (∃ T : Finset (Fin m), T.card = k ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ C.Adj u v)) ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∃ col : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → col u ≠ col v) →
      (∀ col : Fin n → Fin (k - 1), ∃ u v : Fin n, G.Adj u v ∧ col u = col v) →
      ∀ r : ℕ, M * r ≤ m →
        ∃ C : SimpleGraph (Fin r),
          (∀ f : Fin n → Fin r, Function.Injective f → ∃ u v : Fin n, G.Adj u v ∧ ¬ C.Adj (f u) (f v)) ∧
          (∀ f : Fin n → Fin r, Function.Injective f → ∃ u v : Fin n, G.Adj u v ∧ C.Adj (f u) (f v))

theorem main : H1 → H2 → type_of% @Erdos87.erdos_87.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos87_erdos_87_parts_ii_R1
