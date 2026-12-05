import Mathlib

/-!
# Avoiding long Berge cycles, case k = r + 2

Source: https://arxiv.org/abs/1805.04195
Credit: @max-otc

Conjecture: for r ≥ 2 and n ≥ k = r + 2, every n-vertex r-uniform hypergraph H with
|H| > (n-1)/(k-2) * C(k-1, r) = (n-1)/r * C(r+1, r) contains a Berge cycle of length at least k.
Conventions: vertices are Fin n; a Berge cycle of length l (l ≥ 2) consists of l distinct vertices
v 0..v (l-1) and l distinct edges e 0..e (l-1) of H, with v i, v ((i+1) mod l) both in e i.
The case r = 2 is taken to be the smallest uniformity (graphs). The proven case k ≥ r+3 is not stated here.
-/

namespace OMA.S_arxiv_1805_04195

/-- `H` has a Berge cycle of length `l`: distinct vertices `v i` and distinct edges `e i` of `H`
(indices `i < l`) with `v i` and `v ((i+1) % l)` both in `e i`. -/
def HasBergeCycle {n : ℕ} (H : Finset (Finset (Fin n))) (l : ℕ) : Prop :=
  ∃ (v : ℕ → Fin n) (e : ℕ → Finset (Fin n)),
    Set.InjOn v (Set.Iio l) ∧ Set.InjOn e (Set.Iio l) ∧
    ∀ i, i < l → e i ∈ H ∧ v i ∈ e i ∧ v ((i + 1) % l) ∈ e i

theorem main : ∀ r : ℕ, 2 ≤ r → ∀ n : ℕ, r + 2 ≤ n →
    ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = r) →
      (((n : ℚ) - 1) / (r : ℚ)) * (Nat.choose (r + 1) r : ℚ) < (H.card : ℚ) →
      ∃ l : ℕ, r + 2 ≤ l ∧ HasBergeCycle H l := by
  sorry

end OMA.S_arxiv_1805_04195
