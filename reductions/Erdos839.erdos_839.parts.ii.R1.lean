import FormalConjectures.ErdosProblems.«839»

namespace OMA.R_Erdos839_erdos_839_parts_ii_R1

/-- Passing to cumulative prefix sums `S n = ∑_{l < n} a l`, indexing reciprocals by `i ≤ N`
via `a i ≥ i + 1`, and comparing `Real.log N` against `Nat.log 2 N` eliminates
`SumOfConsecutiveFree`, `Set.HasLogDensity`, `Set.range`, `Real.log`, and `ℝ`, reducing Erdős
Problem 839(ii) to pure-`ℕ/ℚ` reciprocal-sum decay for chord-avoiding convex sequences. -/
def H1 : Prop :=
  (∀ S : ℕ → ℕ, S 0 = 0 → (∀ n, S n < S (n + 1)) →
      (∀ n, S (n + 1) - S n < S (n + 2) - S (n + 1)) →
      (∀ i j k : ℕ, j < k → k ≤ i → S (i + 1) + S j ≠ S i + S k) →
      ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (m : ℚ) * (∑ i ∈ (Finset.range (N + 1)).filter (fun i => S (i + 1) - S i ≤ N),
          (1 : ℚ) / ((S (i + 1) - S i : ℕ) : ℚ)) ≤ (Nat.log 2 N : ℚ)) →
  ∀ (a : ℕ → ℕ), (∀ n, 1 ≤ a n) → StrictMono a → Erdos839.SumOfConsecutiveFree a →
    Set.HasLogDensity (Set.range a) 0

/-- For every strictly convex integer sequence `S` with `S 0 = 0` satisfying the chord-avoidance
condition `S (i + 1) + S j ≠ S i + S k` (`j < k ≤ i`), the rational reciprocal sum of
consecutive differences `≤ N` is `o(Nat.log 2 N)`. -/
def H2 : Prop :=
  ∀ S : ℕ → ℕ, S 0 = 0 → (∀ n, S n < S (n + 1)) →
    (∀ n, S (n + 1) - S n < S (n + 2) - S (n + 1)) →
    (∀ i j k : ℕ, j < k → k ≤ i → S (i + 1) + S j ≠ S i + S k) →
    ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (m : ℚ) * (∑ i ∈ (Finset.range (N + 1)).filter (fun i => S (i + 1) - S i ≤ N),
        (1 : ℚ) / ((S (i + 1) - S i : ℕ) : ℚ)) ≤ (Nat.log 2 N : ℚ)

theorem main : H1 → H2 → type_of% @Erdos839.erdos_839.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos839_erdos_839_parts_ii_R1
