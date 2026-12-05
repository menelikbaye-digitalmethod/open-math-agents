import FormalConjectures.ErdosProblems.«158»

/-!
# Erdős Problem 158: an integer core for `liminf |A ∩ [0, N)| / √N = 0`

The target is a real `liminf` with the real power `N^(-1/2)`. `H2` is the integer core: for every
infinite `B₂[2]` set `A` and every `k`, arbitrarily large `N` have `k² |A ∩ [0, N)|² < N`.
`H1` is the bridge: the sequence is nonnegative, and `k² |A ∩ [0,N)|² < N` gives
`|A ∩ [0,N)| N^(-1/2) ≤ 1/k` frequently, so the liminf is squeezed to `0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos158_erdos_158_R2

open Filter Real

/-- Bridge: frequent integer square bounds for every `k` force the real liminf to be `0`. -/
def H1 : Prop :=
  (∀ A : Set ℕ, A.Infinite → Erdos158.B2 2 A → ∀ k N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      k ^ 2 * (A ∩ Set.Iio N).ncard ^ 2 < N) →
    ∀ A : Set ℕ, A.Infinite → Erdos158.B2 2 A →
      liminf (fun N : ℕ => (A ∩ .Iio N).ncard * (N : ℝ) ^ (- 1 / 2 : ℝ)) atTop = 0

/-- Integer core: for every `k`, arbitrarily large `N` have `k² |A ∩ [0, N)|² < N`. -/
def H2 : Prop :=
  ∀ A : Set ℕ, A.Infinite → Erdos158.B2 2 A → ∀ k N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    k ^ 2 * (A ∩ Set.Iio N).ncard ^ 2 < N

theorem main : H1 → H2 → type_of% @Erdos158.erdos_158 := fun h1 h2 => h1 h2

end OMA.R_Erdos158_erdos_158_R2
