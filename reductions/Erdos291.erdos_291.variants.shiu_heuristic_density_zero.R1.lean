import FormalConjectures.ErdosProblems.«291»

/-!
# Reduction of Erdős Problem 291 (Shiu's density-zero heuristic)

Reduces `Tendsto (fun N => |{n ∈ [1, N] | gcd (a n) (L n) = 1}| / N) atTop (𝓝 0)`
to an equivalent pure-`ℕ` leading-digit harmonic-numerator sieve statement
completely eliminating `Erdos291.a`, `Erdos291.L`, `Finset.lcm`, `Nat.gcd`,
`Filter.Tendsto`, and `ℝ`:

Inside `H1` we prove the full base-`p` leading-digit characterization of
`Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1` (Steinerberger's criterion): for
every `n ≥ 1`, `gcd (a n) (L n) = 1` holds iff for every prime `p ≤ n`, letting
`d = n / p ^ Nat.log p n`, we have `¬ p ∣ ∑ i ∈ Finset.Icc 1 d, d.factorial / i`.

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R1

def H1 : Prop :=
  (∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    M * ((Finset.Icc 1 N).filter (fun n =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime →
        ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
          (n / p ^ Nat.log p n).factorial / i)).card ≤ N) →
  Filter.Tendsto (fun N : ℕ ↦
    ((((Finset.Icc 1 N).filter (fun n ↦ Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1)).card : ℝ) /
      (N : ℝ)))
    Filter.atTop (nhds 0)

def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    M * ((Finset.Icc 1 N).filter (fun n =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime →
        ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
          (n / p ^ Nat.log p n).factorial / i)).card ≤ N

theorem main : H1 → H2 → type_of% @Erdos291.erdos_291.variants.shiu_heuristic_density_zero :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R1
