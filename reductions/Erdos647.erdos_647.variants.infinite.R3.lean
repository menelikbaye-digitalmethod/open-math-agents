import FormalConjectures.ErdosProblems.«647»

/-! The fixed-window variant of Erdős 647 follows from a prime-chain conjecture.

For a window length `k`, the window condition at `n` says `τ(n - j) ≤ j + 2` for every
`1 ≤ j < k`. It holds whenever every `n - j` is `j` times a prime, since a positive `j` times a
prime has at most `2 τ(j) ≤ j + 2` divisors. `H1` asks for infinitely many such `n` for every
`k`: generalized Sophie Germain chains. `H2` is the elementary divisor bound.

Position of `H1`. Its `k = 3` instance is exactly the Sophie Germain conjecture
(`n - 2 = 2 q` and `n - 1 = 2 q + 1` both prime), which is also exactly the `k = 3` instance of
the target. Dickson's conjecture implies `H1`: for `L = lcm(1, …, k - 1)` the linear forms
`(L / j) X - 1` all take the value `-1` at `X = 0`, so they are admissible. Conversely, for
`3 ≤ k ≤ 5` the window condition at any `n > 100` forces the chain shape at every offset, and for
`k ≤ 2` both instances hold unconditionally, so for every `k ≤ 5` the `k`-th instance of `H1` is
equivalent to the `k`-th instance of the target. From `k = 6` on the window condition no longer
forces the chain shape: `n = 58680` satisfies it with `n - 5 = 25 * 2347`. -/

namespace OMA.R_Erdos647_erdos_647_variants_infinite_R3

open ArithmeticFunction.sigma

/-- Prime chains: for every `k` there are infinitely many `n` such that `n - j` is `j` times a
prime for every `1 ≤ j < k`. -/
def H1 : Prop :=
  ∀ k : ℕ, {n : ℕ | ∀ j : ℕ, 0 < j → j < k → ∃ p : ℕ, p.Prime ∧ n - j = j * p}.Infinite

/-- A positive integer `j` times a prime has at most `j + 2` divisors. -/
def H2 : Prop :=
  ∀ j p : ℕ, 0 < j → p.Prime → (j * p).divisors.card ≤ j + 2

/-- A chain of length `k` satisfies the window condition of length `k`. -/
lemma window_of_chain (hdiv : H2) {k n : ℕ}
    (hn : ∀ j : ℕ, 0 < j → j < k → ∃ p : ℕ, p.Prime ∧ n - j = j * p) :
    (⨆ m : Set.Ioo (n - k) n, (m : ℕ) + σ 0 m) ≤ n + 2 := by
  apply ciSup_le'
  rintro ⟨m, hlow, hhigh⟩
  change m + σ 0 m ≤ n + 2
  rw [ArithmeticFunction.sigma_zero_apply]
  obtain ⟨p, hp, he⟩ := hn (n - m) (by omega) (by omega)
  have hb := hdiv (n - m) p (by omega) hp
  rw [← he, show n - (n - m) = m by omega] at hb
  omega

theorem main : H1 → H2 → type_of% @Erdos647.erdos_647.variants.infinite := by
  intro hchains hdiv k
  exact Set.Infinite.mono (fun n hn => window_of_chain hdiv hn) (hchains k)

end OMA.R_Erdos647_erdos_647_variants_infinite_R3
