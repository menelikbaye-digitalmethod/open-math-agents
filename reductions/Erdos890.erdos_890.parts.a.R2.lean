import FormalConjectures.ErdosProblems.«890»

/-!
# Erdős Problem 890 (a): an integer core for `liminf ∑_{i<k} ω_k(n+i) ≤ k`

The target is a `liminf` of `EReal`-valued sums. `H2` is the integer core: for every `k ≥ 1`
and every threshold `N₀`, some `n ≥ N₀` has `∑_{i<k} ω_{>k}(n+i) ≤ k` in `ℕ`.
`H1` is the bridge: the natural-number sum casts to the `EReal` sum, and a bound holding
frequently bounds the `liminf`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos890_erdos_890_parts_a_R2

open Filter Finset

/-- Bridge: a frequent integer bound on the window sum bounds the `EReal` liminf. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      ∑ i ∈ range k, Erdos890.omegaGt k (n + i) ≤ k) →
    ∀ k ≥ 1, liminf (fun n ↦ (∑ i ∈ range k, (Erdos890.omegaGt k (n + i) : EReal))) atTop ≤ k

/-- Integer core: arbitrarily far out, the `k`-window has at most `k` large prime factors in total. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
    ∑ i ∈ range k, Erdos890.omegaGt k (n + i) ≤ k

theorem main : H1 → H2 → type_of% @Erdos890.erdos_890.parts.a := fun h1 h2 => h1 h2

end OMA.R_Erdos890_erdos_890_parts_a_R2
