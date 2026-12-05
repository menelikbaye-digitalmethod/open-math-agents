import FormalConjectures.ErdosProblems.«663»

/-!
# Erdős 663: from a fixed-error family to an `o(1)` error

The target asks, for each `k ≥ 2`, for `error = o(1)` such that for all large `n` the least prime
`q` not dividing `(n+1)⋯(n+k)` satisfies `q < (1 + error(n)) log n`. `H2` is the fixed-error
family: for each `k ≥ 2` and every `j`, eventually the same holds with error `1/(j+1)`.
`H1` is the diagonal bridge: pick thresholds `T j`, make them monotone
(`U j = max_{i ≤ j} T i + j`), let `K(n)` be the largest `j ≤ n` with `U j ≤ n`, and set the
error to `1/(K(n)+1)`. Then `K → ∞`, so the error is `o(1)`, and `n ≥ T (K n)` past `U 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos663_erdos_663_R2

open Filter Asymptotics

/-- Bridge: the fixed-error family gives a single `o(1)` error (diagonal argument). -/
def H1 : Prop :=
  (∀ k ≥ 2, ∀ j : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      let P : ℕ := ∏ i ∈ Finset.Icc 1 k, (n + i)
        ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ P → q ≤ p) ∧
          (q : ℝ) < (1 + 1 / ((j : ℝ) + 1)) * Real.log n) →
    ∀ k ≥ 2, ∃ error : ℕ → ℝ,
      error =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in atTop,
      let P : ℕ := ∏ i ∈ Finset.Icc 1 k, (n + i)
      ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ P → q ≤ p) ∧
        (q : ℝ) < (1 + error n) * Real.log n

/-- Fixed-error family: for each `k ≥ 2` and every `j`, eventually the least prime not dividing
`(n+1)⋯(n+k)` is below `(1 + 1/(j+1)) log n`. -/
def H2 : Prop :=
  ∀ k ≥ 2, ∀ j : ℕ, ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    let P : ℕ := ∏ i ∈ Finset.Icc 1 k, (n + i)
      ∃ q : ℕ, q.Prime ∧ ¬ q ∣ P ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ P → q ≤ p) ∧
        (q : ℝ) < (1 + 1 / ((j : ℝ) + 1)) * Real.log n

theorem main : H1 → H2 → type_of% @Erdos663.erdos_663 := fun h1 h2 => h1 h2

end OMA.R_Erdos663_erdos_663_R2
