import Mathlib

/-!
# Partitioning F₂ⁿ into good sets for a graph

Source: https://mathoverflow.net/questions/143392
Credit: @petepp2

Let `G` be a simple graph on `[n]` with neighbourhoods `N(i)`. Call `S ⊆ 𝔽₂ⁿ` good if for all
`x ≠ y` in `S`, with `z = x + y`: whenever `z_i = 1`, some `j ∈ N(i)` has `z_j = 1`. The claim to
prove: if a good set of size `2^k` exists, then `𝔽₂ⁿ` can be partitioned into `2^{n-k}` good sets.

Without a size condition the claim is trivial (singletons), so each part is required to have size
`2^k`. We state the claim.
-/

namespace OMA.S_mo_143392

/-- `S` is good for `G`. -/
def Good {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n → ZMod 2)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ i, (x + y) i = 1 → ∃ j, G.Adj i j ∧ (x + y) j = 1

/-- MathOverflow 143392: a good set of size `2^k` yields a partition of `𝔽₂ⁿ` into `2^{n-k}` good
sets of size `2^k`. -/
theorem main : ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    (∃ I : Finset (Fin n → ZMod 2), Good G I ∧ I.card = 2 ^ k) →
    ∃ P : Fin (2 ^ (n - k)) → Finset (Fin n → ZMod 2),
      (∀ j, Good G (P j) ∧ (P j).card = 2 ^ k) ∧
      Pairwise fun a b => Disjoint (P a) (P b) := by
  sorry

end OMA.S_mo_143392
