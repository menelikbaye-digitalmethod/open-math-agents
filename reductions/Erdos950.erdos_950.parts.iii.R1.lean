import FormalConjectures.ErdosProblems.«950»

open Filter Asymptotics

namespace OMA.R_Erdos950_erdos_950_parts_iii_R1

/-- Reindexing `p < n` via prime shifts `d = n - p ∈ [1, n]` and comparing `Real.log (Real.log n)`
against `Nat.log 2 (Nat.log 2 n)` eliminates `Erdos950.f`, `=o[atTop]`, `Real.log`, and `ℝ`,
reducing Erdős Problem 950(iii) to pure-`ℕ/ℚ` decay of prime-shift reciprocal sums relative to
`Nat.log 2 (Nat.log 2 n)`. -/
def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (m : ℚ) * (∑ d ∈ (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℚ) / (d : ℚ)) ≤
        (Nat.log 2 (Nat.log 2 n) : ℚ)) →
  Erdos950.f =o[atTop] (fun n : ℕ ↦ Real.log (Real.log n))

/-- For every `m ≥ 1`, for all sufficiently large `n`, `m` times the rational reciprocal sum of
prime shifts `1 ≤ d ≤ n` with `n - d` prime is at most `Nat.log 2 (Nat.log 2 n)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    (m : ℚ) * (∑ d ∈ (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℚ) / (d : ℚ)) ≤
      (Nat.log 2 (Nat.log 2 n) : ℚ)

theorem main : H1 → H2 → type_of% @Erdos950.erdos_950.parts.iii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos950_erdos_950_parts_iii_R1
