import Mathlib

/-!
# Pro-p dense subgroups of a free group (MathOverflow 209687)

Let `p` be a prime and `F` the free group of rank `n`. The pro-`p` topology on `F` has the
normal subgroups `N` with `F ⧸ N` a finite `p`-group as a fundamental system of neighbourhoods
of the identity. A subgroup `H` is dense in this topology exactly when `H * N = F` (that is,
`H ⊔ N = ⊤`) for every such `N`.

The question asks whether (as claimed by Margolis, Sapir and Weil) every finitely generated
subgroup `H` of `F` that is pro-`p` dense contains a subgroup of rank `n` (that is, a subgroup
isomorphic to the free group on `n` generators) which is again pro-`p` dense.
-/

namespace OMA.S_mo_209687

/-- `H` is dense in the pro-`p` topology of the group `G`: for every normal subgroup `N`
such that `G ⧸ N` is a finite `p`-group, `H ⊔ N = ⊤` (equivalently `H * N = G`). -/
def ProPDense (p : ℕ) {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ (N : Subgroup G) [N.Normal],
    Finite (G ⧸ N) → IsPGroup p (G ⧸ N) → H ⊔ N = ⊤

/-- Every finitely generated pro-`p` dense subgroup of the free group of rank `n` contains a
pro-`p` dense subgroup of rank `n`. -/
theorem main : ∀ (p : ℕ), p.Prime → ∀ (n : ℕ) (H : Subgroup (FreeGroup (Fin n))),
    H.FG → ProPDense p H →
    ∃ K : Subgroup (FreeGroup (Fin n)), K ≤ H ∧ Nonempty (K ≃* FreeGroup (Fin n)) ∧
      ProPDense p K := by
  sorry

end OMA.S_mo_209687
