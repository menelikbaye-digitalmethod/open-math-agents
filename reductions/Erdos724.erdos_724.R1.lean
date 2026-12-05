import FormalConjectures.ErdosProblems.«724»

open Filter

namespace OMA.R_Erdos724_erdos_724_R1

/-- Proving by pigeonhole that pairwise orthogonal Latin squares of order `n ≥ 2` are
automatically distinct and squaring `(1 / C) * √n ≤ maxMOLS n` eliminates `LatinSquare`,
`IsOrthogonal`, `maxMOLS`, `sSup`, `Real.sqrt`, and `ℝ`, reducing Erdős Problem 724 to
pure-`ℕ` `t`-tuples of pairwise orthogonal Latin matrices with `n ≤ C ^ 2 * t ^ 2`. -/
def H1 : Prop :=
  (∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ t : ℕ, n ≤ C ^ 2 * t ^ 2 ∧
        ∃ L : Fin t → Fin n → Fin n → Fin n,
          (∀ a i, Function.Injective (fun j => L a i j)) ∧
          (∀ a j, Function.Injective (fun i => L a i j)) ∧
          ∀ a b : Fin t, a ≠ b →
            Function.Injective (fun p : Fin n × Fin n => (L a p.1 p.2, L b p.1 p.2))) →
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * Real.sqrt (n : ℝ) ≤ (Erdos724.maxMOLS n : ℝ)

/-- There exist `C ≥ 1` and `N₀` such that every `n ≥ N₀` admits `t` pairwise orthogonal Latin
matrices on `Fin n` with `n ≤ C ^ 2 * t ^ 2`. -/
def H2 : Prop :=
  ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
    ∃ t : ℕ, n ≤ C ^ 2 * t ^ 2 ∧
      ∃ L : Fin t → Fin n → Fin n → Fin n,
        (∀ a i, Function.Injective (fun j => L a i j)) ∧
        (∀ a j, Function.Injective (fun i => L a i j)) ∧
        ∀ a b : Fin t, a ≠ b →
          Function.Injective (fun p : Fin n × Fin n => (L a p.1 p.2, L b p.1 p.2))

theorem main : H1 → H2 → type_of% @Erdos724.erdos_724 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos724_erdos_724_R1
