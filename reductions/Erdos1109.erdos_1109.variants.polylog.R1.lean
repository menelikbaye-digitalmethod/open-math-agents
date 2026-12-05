import FormalConjectures.ErdosProblems.«1109»

namespace OMA.R_Erdos1109_erdos_1109_variants_polylog_R1

/--
Reduces Erdős Problem 1109 (`polylog`), asking whether `f(N) = O((log N)^C)` for some `C > 0`,
to a pure-`ℕ` combinatorial bound: there exist integers `d ≥ 1` and `K ≥ 1` such that for every
`N ≥ 4` and every `A ⊆ Finset.Icc 1 N` whose elements all lie in a single odd residue class mod `4`
(`∀ a ∈ A, a % 4 = 1` or `∀ a ∈ A, a % 4 = 3`) and whose pairwise sums `a + b` (`a ≤ b`) are
divisible by no prime square `p ^ 2`, we have `A.card ≤ K * (Nat.log 2 N) ^ d`.
-/
def H1 : Prop :=
  (∃ d K : ℕ, 1 ≤ d ∧ 1 ≤ K ∧ ∀ N : ℕ, 4 ≤ N → ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N →
    ((∀ a ∈ A, a % 4 = 1) ∨ (∀ a ∈ A, a % 4 = 3)) →
    (∀ a ∈ A, ∀ b ∈ A, a ≤ b → ∀ p : ℕ, Nat.Prime p → ¬ p ^ 2 ∣ a + b) →
    A.card ≤ K * (Nat.log 2 N) ^ d) →
  ∃ C > (0 : ℝ), Asymptotics.IsBigO Filter.atTop
    (fun N : ℕ => (Erdos1109.f N : ℝ)) (fun N : ℕ => (Real.log (N : ℝ)) ^ C)

def H2 : Prop :=
  ∃ d K : ℕ, 1 ≤ d ∧ 1 ≤ K ∧ ∀ N : ℕ, 4 ≤ N → ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N →
    ((∀ a ∈ A, a % 4 = 1) ∨ (∀ a ∈ A, a % 4 = 3)) →
    (∀ a ∈ A, ∀ b ∈ A, a ≤ b → ∀ p : ℕ, Nat.Prime p → ¬ p ^ 2 ∣ a + b) →
    A.card ≤ K * (Nat.log 2 N) ^ d

theorem main : H1 → H2 → type_of% @Erdos1109.erdos_1109.variants.polylog :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1109_erdos_1109_variants_polylog_R1
