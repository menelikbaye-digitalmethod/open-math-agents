import FormalConjectures.GreensOpenProblems.«43»

/-!
# Green's problem 43: an integer core

`green_43` asks for `N^(1-ε) ≤ #{n ∈ [1, N] : n ≡ a(p) mod p for some prime p ∈ [N^0.51, 2N^0.51)}`
for every `ε > 0` and all large `N`. Both the real exponent `1 - ε` and the real sieving range
`[N^0.51, 2 N^0.51)` are removed in the integer core `H2`: the range becomes
`N^51 ≤ p^100 < 2^100 N^51`, and the bound becomes `N^(k-1) ≤ (count)^k` for every `k ≥ 1`.
`H1` is the bridge: the sieved sets coincide (raise both range inequalities to the 100th power),
and for `ε > 0` the choice `k = ⌈1/ε⌉` gives `N^(1-ε) ≤ N^(1-1/k) ≤ count`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green43_green_43_R1

open Filter

open Classical in
/-- Integer core: for every `k ≥ 1`, eventually every residue choice `a` sieves out at least
`N^((k-1)/k)` elements, stated as `N^(k-1) ≤ (count)^k`, with the sieving range
`N^51 ≤ p^100 < 2^100 N^51`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    N ^ (k - 1) ≤ (((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => ∃ p, Nat.Prime p ∧
      N ^ 51 ≤ p ^ 100 ∧ p ^ 100 < 2 ^ 100 * N ^ 51 ∧ (p : ℤ) ∣ (n - a p)).card) ^ k

open Classical in
/-- Bridge: the integer core implies Problem 43 as stated. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    N ^ (k - 1) ≤ (((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => ∃ p, Nat.Prime p ∧
      N ^ 51 ≤ p ^ 100 ∧ p ^ 100 < 2 ^ 100 * N ^ 51 ∧ (p : ℤ) ∣ (n - a p)).card) ^ k) →
  Green43.SievedLowerBoundExp (0.51 : ℝ)

theorem main : H1 → H2 → type_of% @Green43.green_43 := fun h1 h2 => h1 h2

end OMA.R_Green43_green_43_R1
