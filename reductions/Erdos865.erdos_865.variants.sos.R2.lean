import FormalConjectures.ErdosProblems.«865»

/-!
# Erdős Problem 865 (Erdős–Sós constant): an integer core for `f_k(N) ~ c_k N`

The target is the real asymptotic `f_k(N) ~ ½(1 + Σ_{1 ≤ r ≤ k-2} 4^{-r}) N`. Clearing the
denominator `D_k = 2 · 4^(k-2)`, the constant is `A_k / D_k` with the natural number
`A_k = 4^(k-2) + Σ_{1 ≤ r ≤ k-2} 4^(k-2-r)`. `H2` is the integer core: for every `j ≥ 1`, eventually
`j D_k f_k(N) ≤ (j+1) A_k N` and `(j-1) A_k N ≤ j D_k f_k(N)`. `H1` is the bridge:
`c_k D_k = A_k`, so `|f_k(N) - c_k N| ≤ c_k N / j`, which is the little-o form of `~`.
-/

-- Credit: @dogaozden

open Finset Filter
open scoped Asymptotics

namespace OMA.R_Erdos865_erdos_865_variants_sos_R2

/-- Bridge: the cleared-denominator integer squeeze gives the real `~`. -/
def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∀ j : ℕ, 1 ≤ j → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      j * (2 * 4 ^ (k - 2) * Erdos865.f N k) ≤
        (j + 1) * ((4 ^ (k - 2) + ∑ r ∈ Icc 1 (k - 2), 4 ^ (k - 2 - r)) * N) ∧
      (j - 1) * ((4 ^ (k - 2) + ∑ r ∈ Icc 1 (k - 2), 4 ^ (k - 2 - r)) * N) ≤
        j * (2 * 4 ^ (k - 2) * Erdos865.f N k)) →
    ∀ᵉ (k : ℕ) (hk : 2 ≤ k),
      (fun N ↦ (Erdos865.f N k : ℝ)) ~[atTop] (fun N ↦ (1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 (k - 2),
        (1 / 4 : ℝ) ^ r) * N)

/-- Integer core: the cleared-denominator `j`-squeeze of `f_k(N)` around `A_k N / D_k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ j : ℕ, 1 ≤ j → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    j * (2 * 4 ^ (k - 2) * Erdos865.f N k) ≤
      (j + 1) * ((4 ^ (k - 2) + ∑ r ∈ Icc 1 (k - 2), 4 ^ (k - 2 - r)) * N) ∧
    (j - 1) * ((4 ^ (k - 2) + ∑ r ∈ Icc 1 (k - 2), 4 ^ (k - 2 - r)) * N) ≤
      j * (2 * 4 ^ (k - 2) * Erdos865.f N k)

theorem main : H1 → H2 → type_of% @Erdos865.erdos_865.variants.sos := fun h1 h2 => h1 h2

end OMA.R_Erdos865_erdos_865_variants_sos_R2
