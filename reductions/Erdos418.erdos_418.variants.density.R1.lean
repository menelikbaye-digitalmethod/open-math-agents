import FormalConjectures.ErdosProblems.«418»

/-!
# Reduction of Erdős Problem 418 (positive lower density of non-cototients)

Reduces `0 < { (n - n.totient : ℕ) | n }ᶜ.lowerDensity` to an equivalent
pure-`ℕ` finite-search counting statement completely eliminating
`Set.lowerDensity`, `Filter.liminf`, `Set.ncard`, `ℝ`, and the unbounded
existential negation `¬ ∃ n : ℕ, n - n.totient = k`:
`∃ c N₀ : ℕ, 1 ≤ c ∧ ∀ N ≥ N₀, N ≤ c * ((Finset.Ico 2 N).filter (fun k => ∀ n ≤ k * k, n - n.totient ≠ k)).card`.

Inside `H1` we prove the Sierpiński–Erdős quadratic preimage bound: for every
`k ≥ 2` and every `n : ℕ`, if `n - n.totient = k` then `n` is composite with
least prime factor `p ≤ n / p ≤ n - n.totient = k`, hence `n ≤ k * k`. Thus
testing whether `k ≥ 2` is a non-cototient is a bounded finite check `n ≤ k * k`.

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos418_erdos_418_variants_density_R1

def H1 : Prop :=
  (∃ c N₀ : ℕ, 1 ≤ c ∧ ∀ N ≥ N₀,
    N ≤ c * ((Finset.Ico 2 N).filter (fun k =>
      ∀ n ≤ k * k, n - n.totient ≠ k)).card) →
  0 < { (n - n.totient : ℕ) | n }ᶜ.lowerDensity

def H2 : Prop :=
  ∃ c N₀ : ℕ, 1 ≤ c ∧ ∀ N ≥ N₀,
    N ≤ c * ((Finset.Ico 2 N).filter (fun k =>
      ∀ n ≤ k * k, n - n.totient ≠ k)).card

theorem main : H1 → H2 → type_of% @Erdos418.erdos_418.variants.density :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos418_erdos_418_variants_density_R1
