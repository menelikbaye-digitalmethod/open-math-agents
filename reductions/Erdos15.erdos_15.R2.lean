import FormalConjectures.ErdosProblems.«15»

/-!
# Erdős Problem 15: a rational Cauchy core for the convergence of `∑ (-1)^n n / p_n`

The partial sums `S(N) = ∑_{k<N} (-1)^{k+1} (k+1) / p_k` are rational. `H2` is the rational core:
for every `j ≥ 1` there is `N` with `j |S(m) - S(n)| ≤ 1` (in `ℚ`) for all `m, n ≥ N`. `H1` is the
bridge: the rational partial sums cast to the real ones, so they form a Cauchy sequence in `ℝ`,
and completeness of `ℝ` gives the limit.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos15_erdos_15_R2

open Filter Topology

/-- Bridge: the rational Cauchy bounds make the real partial sums converge. -/
def H1 : Prop :=
  (∀ j : ℕ, 0 < j → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (j : ℚ) * |(∑ k ∈ Finset.range m, (-1 : ℚ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) -
        ∑ k ∈ Finset.range n, (-1 : ℚ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)| ≤ 1) →
    ∃ l : ℝ, Tendsto (fun N => ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) atTop (𝓝 l)

/-- Rational core: the partial sums are Cauchy, `j |S(m) - S(n)| ≤ 1` for `m, n ≥ N(j)`. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    (j : ℚ) * |(∑ k ∈ Finset.range m, (-1 : ℚ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)) -
      ∑ k ∈ Finset.range n, (-1 : ℚ) ^ (k + 1) * (k + 1) / (k.nth Nat.Prime)| ≤ 1

theorem main : H1 → H2 → type_of% @Erdos15.erdos_15 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos15_erdos_15_R2
