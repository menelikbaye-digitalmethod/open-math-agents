import FormalConjectures.ErdosProblems.«624»

open Filter Finset

namespace OMA.R_Erdos624_erdos_624_R1

/-- Proving unconditionally that `{m | ExistsEventuallySurjective n m}` is nonempty for `n ≥ 1`
(since `m = n` works via a map sending singletons `{x}` to `x`) and exponentiating `k ≤ H n - log₂ n`
to `n * 2 ^ k ≤ 2 ^ (H n)` eliminates `Erdos624.H`, `ExistsEventuallySurjective`, `sInf`,
`Real.logb`, `Tendsto`, and `ℝ`, reducing Erdős Problem 624 to pure-`ℕ` non-surjectivity
witnesses for every `m` with `2 ^ m < n * 2 ^ k`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ m : ℕ, 2 ^ m < n * 2 ^ k →
        ∀ f : Finset (Fin n) → Fin n,
          ∃ Y : Finset (Fin n), m ≤ Y.card ∧ ∃ x : Fin n, ∀ A : Finset (Fin n), A ⊆ Y → f A ≠ x) →
  atTop.Tendsto (fun n : ℕ => Erdos624.H n - Real.logb 2 (n : ℝ)) atTop

/-- For every `k : ℕ`, for all sufficiently large `n`, whenever `2 ^ m < n * 2 ^ k` and
`f : Finset (Fin n) → Fin n`, some `Y ⊆ Fin n` of size at least `m` misses at least one
element `x : Fin n` from `{f A | A ⊆ Y}`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∀ m : ℕ, 2 ^ m < n * 2 ^ k →
      ∀ f : Finset (Fin n) → Fin n,
        ∃ Y : Finset (Fin n), m ≤ Y.card ∧ ∃ x : Fin n, ∀ A : Finset (Fin n), A ⊆ Y → f A ≠ x

theorem main : H1 → H2 → type_of% @Erdos624.erdos_624 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos624_erdos_624_R1
