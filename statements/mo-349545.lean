import Mathlib

/-!
# Packings with block size equal to 6?

Source: https://mathoverflow.net/questions/349545
Credit: @bry789123-star

The post defines a `(v,k)`-packing as a family of `k`-subsets (blocks) of a `v`-element
set such that any pair of distinct points lies in at most one block, and quotes the Johnson
bound `D(v,k) ≤ ⌊(v/k) ⌊(v-1)/(k-1)⌋⌋` on the maximal number of blocks, from which it deduces
`v₀ ≥ 56`, i.e. every `(v,6)`-packing with `v ≤ 55` has fewer than `100` blocks.
Both claims are stated here (the bound for `k ≥ 2`, where the formula is defined; the point
set is taken to be `Fin v`). The post's actual question (the exact value of `v₀`) is not
what is stated.
-/

namespace OMA.S_mo_349545

/-- `B` is a `(v,k)`-packing on the point set `Fin v`: every block has `k` points and any
two distinct points lie together in at most one block. -/
def IsPacking (v k : ℕ) (B : Finset (Finset (Fin v))) : Prop :=
  (∀ b ∈ B, b.card = k) ∧
    ∀ x y : Fin v, x ≠ y → ∀ b ∈ B, ∀ c ∈ B, x ∈ b → y ∈ b → x ∈ c → y ∈ c → b = c

theorem main :
    (∀ v k : ℕ, 2 ≤ k → ∀ B : Finset (Finset (Fin v)), IsPacking v k B →
      B.card ≤ v * ((v - 1) / (k - 1)) / k) ∧
    (∀ v : ℕ, v ≤ 55 → ∀ B : Finset (Finset (Fin v)), IsPacking v 6 B → B.card < 100) := by
  sorry

end OMA.S_mo_349545
