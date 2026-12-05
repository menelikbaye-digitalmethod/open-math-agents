import FormalConjectures.ErdosProblems.«955»

open scoped Classical

namespace OMA.R_Erdos955_erdos_955_R1

/-- Rewriting the aliquot sum `Erdos955.s x = σ 1 x - x` as `∑ d ∈ x.properDivisors, d` and
unpacking `Set.HasDensity 0` into pure-`ℕ` counting ratios eliminates `Erdos955.s`,
`ArithmeticFunction.sigma`, `Set.HasDensity`, `Tendsto`, and `ℝ`, reducing the Erdős–Granville–
Pomerance–Spiro conjecture (Erdős 955) to pure-`ℕ` density-0 preservation under proper-divisor sums. -/
def H1 : Prop :=
  (∀ A : Set ℕ,
      (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        m * ((Finset.range N).filter (fun n => n ∈ A)).card ≤ N) →
      ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        m * ((Finset.range N).filter (fun x => (∑ d ∈ x.properDivisors, d) ∈ A)).card ≤ N) →
  ∀ A : Set ℕ, A.HasDensity 0 → {x | Erdos955.s x ∈ A}.HasDensity 0

/-- For every `A : Set ℕ` with pure-`ℕ` counting density `0`, the preimage
`{x | ∑ d ∈ x.properDivisors, d ∈ A}` also has pure-`ℕ` counting density `0`. -/
def H2 : Prop :=
  ∀ A : Set ℕ,
    (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((Finset.range N).filter (fun n => n ∈ A)).card ≤ N) →
    ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      m * ((Finset.range N).filter (fun x => (∑ d ∈ x.properDivisors, d) ∈ A)).card ≤ N

theorem main : H1 → H2 → type_of% @Erdos955.erdos_955 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos955_erdos_955_R1
