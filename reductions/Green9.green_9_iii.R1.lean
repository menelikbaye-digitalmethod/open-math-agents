import FormalConjectures.GreensOpenProblems.«9»

/-!
# Green's problem 9 (iii): an integer core for `r₄(𝔽₅ⁿ) ≪ (5^n)^(1-c)`

The target asks for a real `c > 0` with the real power `(5^n)^(1-c)`. `H2` is the integer core with
`c = 1/k`: naturals `k ≥ 1`, `C`, `N₀` with `r^k 5^n ≤ C^k (5^n)^k` for `n ≥ N₀`, where `r` is the
largest 4-AP-free subset of `𝔽₅ⁿ` (natural powers only). `H1` is the bridge:
`((5^n)^(1-1/k))^k 5^n = (5^n)^k`, so `k`-th roots give `r ≤ C (5^n)^(1-1/k)`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green9_green_9_iii_R1

open Filter

/-- Bridge: the integer `k`-th power bound gives the real `(5^n)^(1-1/k)` bound. -/
def H1 : Prop :=
  (∃ k C N₀ : ℕ, 0 < k ∧ ∀ n : ℕ, N₀ ≤ n →
      ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4) ^ k * 5 ^ n ≤ C ^ k * (5 ^ n) ^ k) →
    ∃ c > (0 : ℝ), (fun (n : ℕ) ↦ ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4 : ℝ))
      ≪ fun (n : ℕ) ↦ ((5 : ℝ) ^ n) ^ (1 - c)

/-- Integer core: `r^k 5^n ≤ C^k (5^n)^k` for large `n`, for some `k ≥ 1`. -/
def H2 : Prop :=
  ∃ k C N₀ : ℕ, 0 < k ∧ ∀ n : ℕ, N₀ ≤ n →
    ((Finset.univ : Finset (𝔽₅ n)).maxAPFreeCard 4) ^ k * 5 ^ n ≤ C ^ k * (5 ^ n) ^ k

theorem main : H1 → H2 → type_of% @Green9.green_9_iii := fun h1 h2 => h1 h2

end OMA.R_Green9_green_9_iii_R1
