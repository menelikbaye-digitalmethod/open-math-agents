import FormalConjectures.ErdosProblems.«382»

-- Reduction Erdos382.erdos_382.parts.ii.R1 of Erdős Problem 382 (part ii)
-- Credit: @Oceanswave

/-!
# Product-Free & `maxPrimeFac`-Free Smooth-Interval Reduction of Erdős Problem 382 (part ii)

Reduces Erdős Problem 382 part (ii) (`∀ k : ℕ, ∃ u v : ℕ, Erdos382.LargestPrimeRepeated u v ∧ k ≤ v - u`)
into two exact, lossless components:
1. `H1`: **Two-Case `p ^ 2`-Divisibility & `maxPrimeFac`-Elimination Bridge** — proves that if a
   prime `p` upper-bounds every prime divisor of every `m ∈ Finset.Icc u v` (`1 ≤ u ≤ v`, `2 ≤ v`)
   and either divides some `m ∈ Icc u v` to power `p ^ 2` or divides two distinct elements
   `m₁ ≠ m₂ ∈ Icc u v`, then `p ^ 2 ∣ ∏ m ∈ Icc u v, m` and `Nat.maxPrimeFac (∏ m ∈ Icc u v, m) = p`,
   yielding `Erdos382.LargestPrimeRepeated u v`.
2. `H2`: **Product-Free & `maxPrimeFac`-Free `p`-Smooth Interval Core** — eliminates
   `LargestPrimeRepeated`, `Nat.maxPrimeFac`, and the product `∏ m ∈ Finset.Icc u v, m` completely:
   for every `k : ℕ`, there exist `u, v, p : ℕ` with `1 ≤ u ≤ v`, `2 ≤ v`, `k ≤ v - u`, `p.Prime`,
   every prime divisor of every `m ∈ Icc u v` at most `p`, and either `∃ m ∈ Icc u v, p ^ 2 ∣ m`
   or `∃ m₁ ∈ Icc u v, ∃ m₂ ∈ Icc u v, m₁ ≠ m₂ ∧ p ∣ m₁ ∧ p ∣ m₂`.
-/

namespace OMA.R_Erdos382_erdos_382_parts_ii_R2

/-- Two-case `p ^ 2`-divisibility and `maxPrimeFac`-elimination bridge: product-free smooth-interval
witnesses imply `Erdos382.erdos_382.parts.ii`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ u v p : ℕ, 1 ≤ u ∧ u ≤ v ∧ 2 ≤ v ∧ k ≤ v - u ∧ p.Prime ∧
    (∀ m ∈ Finset.Icc u v, ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) ∧
    ((∃ m ∈ Finset.Icc u v, p ^ 2 ∣ m) ∨
     (∃ m₁ ∈ Finset.Icc u v, ∃ m₂ ∈ Finset.Icc u v, m₁ ≠ m₂ ∧ p ∣ m₁ ∧ p ∣ m₂))) →
  ∀ k : ℕ, ∃ u v : ℕ, Erdos382.LargestPrimeRepeated u v ∧ k ≤ v - u

/-- Product-free and `maxPrimeFac`-free `p`-smooth interval core: for every `k : ℕ`, there exist
`1 ≤ u ≤ v` (`2 ≤ v`, `k ≤ v - u`) and a prime `p` such that every `m ∈ [u, v]` is `p`-smooth
and either `p ^ 2` divides some `m ∈ [u, v]` or `p` divides two distinct elements of `[u, v]`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ u v p : ℕ, 1 ≤ u ∧ u ≤ v ∧ 2 ≤ v ∧ k ≤ v - u ∧ p.Prime ∧
    (∀ m ∈ Finset.Icc u v, ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) ∧
    ((∃ m ∈ Finset.Icc u v, p ^ 2 ∣ m) ∨
     (∃ m₁ ∈ Finset.Icc u v, ∃ m₂ ∈ Finset.Icc u v, m₁ ≠ m₂ ∧ p ∣ m₁ ∧ p ∣ m₂))

theorem main : H1 → H2 → type_of% @Erdos382.erdos_382.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos382_erdos_382_parts_ii_R2
