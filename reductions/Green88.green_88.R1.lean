import FormalConjectures.GreensOpenProblems.«88»

/-!
# Green's problem 88: an integer core for `|S| ≤ N^(2-δ)`

The target asks for a real `δ > 0` with the real power `N^(2-δ)`. `H2` is the integer core with
`δ = 1/k`: a natural `k ≥ 1` with `|S|^k N ≤ N^(2k)` for every `N` and every pairwise
2-comparable `S ⊆ [N]^3`. `H1` is the bridge: `(N^(2-1/k))^k N = N^(2k)`, so `k`-th roots give
`|S| ≤ N^(2-1/k)` for `N ≥ 1`, and for `N = 0` the cube `[0]^3` is empty.
-/

-- Credit: @dogaozden

namespace OMA.R_Green88_green_88_R1

open Arxiv.«1609.08688»

/-- Bridge: the integer `k`-th power bound gives the real `N^(2-δ)` bound with `δ = 1/k`. -/
def H1 : Prop :=
  (∃ k : ℕ, 0 < k ∧ ∀ (N : ℕ) (S : Finset (Fin 3 → Fin N)),
      (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂ → S.card ^ k * N ≤ N ^ (2 * k)) →
    ∃ δ > (0 : ℝ), ∀ (N : ℕ) (S : Finset (Fin 3 → Fin N)),
      (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂ →
        (S.card : ℝ) ≤ (N : ℝ) ^ (2 - δ)

/-- Integer core: `|S|^k N ≤ N^(2k)` for all pairwise 2-comparable `S ⊆ [N]^3`, for some `k ≥ 1`. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ (N : ℕ) (S : Finset (Fin 3 → Fin N)),
    (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂ → S.card ^ k * N ≤ N ^ (2 * k)

theorem main : H1 → H2 → type_of% @Green88.green_88 := fun h1 h2 => h1 h2

end OMA.R_Green88_green_88_R1
