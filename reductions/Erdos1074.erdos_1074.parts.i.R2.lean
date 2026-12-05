import FormalConjectures.ErdosProblems.«1074»

/-!
# Erdős Problem 1074 (i): a Cauchy integer core for the density of EHS numbers

With `c(n) = #{m < n : m is EHS}`, the target is that `c(n)/n` converges. `H2` is the integer
Cauchy core: for every `M > 0` there is `N > 0` with `M |c(N) n - c(n) N| ≤ N n` for all `n ≥ N`.
`H1` is the bridge: this makes `c(n)/n` a Cauchy sequence of reals, which converges by
completeness, and the partial density relative to `ℕ` is exactly `c(n)/n`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1074_erdos_1074_parts_i_R2

open Filter
open scoped Topology

/-- Bridge: the integer Cauchy core makes `c(n)/n` Cauchy, hence convergent, so a density exists. -/
def H1 : Prop :=
  (∀ M : ℕ, 0 < M → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      (M : ℤ) * |((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℤ) * n -
        ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℤ) * N| ≤ (N : ℤ) * n) →
    ∃ c, Erdos1074.EHSNumbers.HasDensity c

/-- Integer Cauchy core: for every `M > 0` some `N > 0` with `M |c(N) n - c(n) N| ≤ N n` for `n ≥ N`. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    (M : ℤ) * |((Erdos1074.EHSNumbers ∩ Set.Iio N).ncard : ℤ) * n -
      ((Erdos1074.EHSNumbers ∩ Set.Iio n).ncard : ℤ) * N| ≤ (N : ℤ) * n

theorem main : H1 → H2 → type_of% @Erdos1074.erdos_1074.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1074_erdos_1074_parts_i_R2
