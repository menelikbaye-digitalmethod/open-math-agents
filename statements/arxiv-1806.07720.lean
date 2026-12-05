import Mathlib

/-!
# Ramsey numbers of k-uniform loose cycles

Source: https://arxiv.org/abs/1806.07720
Credit: @max-otc

Claim: for all n ≥ m ≥ 3 and k ≥ 3, R(C^k_n, C^k_m) = (k-1)n + ⌊(m-1)/2⌋, where C^k_n is the k-uniform loose cycle with n edges.
Conventions: C^k_n has vertices 0..(k-1)n-1 and edge i is {i(k-1)+j mod (k-1)n : 0 ≤ j < k}, for i < n.
A 2-coloring is a map from Finsets of Fin N to Bool (only k-subsets matter). R is stated as the least N such that every coloring has a true-colored C_n or false-colored C_m.
Not stated here: the paper's partial results (k = 5, n large).
-/

namespace OMA.S_arxiv_1806_07720

/-- A monochromatic copy of the k-uniform loose cycle with n edges, in color b,
given by an injective map f on the first (k-1)n naturals into Fin N. -/
def HasCycle (N k n : ℕ) (col : Finset (Fin N) → Bool) (b : Bool) : Prop :=
  ∃ f : ℕ → Fin N, Set.InjOn f (Set.Iio ((k - 1) * n)) ∧
    ∀ i < n, col ((Finset.range k).image
      (fun j => f ((i * (k - 1) + j) % ((k - 1) * n)))) = b

/-- The Ramsey property: every 2-coloring has a true-colored C_n or false-colored C_m. -/
def RamseyProp (k n m N : ℕ) : Prop :=
  ∀ col : Finset (Fin N) → Bool, HasCycle N k n col true ∨ HasCycle N k m col false

theorem main : ∀ k n m : ℕ, 3 ≤ k → 3 ≤ m → m ≤ n →
    IsLeast {N | RamseyProp k n m N} ((k - 1) * n + (m - 1) / 2) := by
  sorry

end OMA.S_arxiv_1806_07720
