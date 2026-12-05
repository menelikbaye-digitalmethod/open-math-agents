import Mathlib

/-!
# Dynamics of virtual automorphisms of free group

Source: https://mathoverflow.net/questions/140431

Use the word metric associated to a free basis. The chain length is requested
to tend to infinity with the radius. Equivalently, ask for a chain of any
prescribed length at any prescribed radius: one may use a larger radius and
truncate the resulting chain. Subgroup indices are compared as cardinals.
-/

namespace OMA.S_mo_140431

theorem main :
    ∀ (rank : ℕ) (H H' : Subgroup (FreeGroup (Fin rank))),
      H.index = 2 → H'.index = 2 → ∀ (τ : H ≃* H') (r n : ℕ),
    ∃ G : Fin n → Subgroup (FreeGroup (Fin rank)),
      (∀ i, (G i).Normal) ∧
      (∀ i j, Cardinal.mk (FreeGroup (Fin rank) ⧸ G i) =
        Cardinal.mk (FreeGroup (Fin rank) ⧸ G j)) ∧
      (∀ i x, x ∈ G i → x.norm ≤ r → x = 1) ∧
      (∀ i, ¬ G i ≤ H ∧ ¬ G i ≤ H') ∧
      (∀ i j, j.val = i.val + 1 →
        ((G i).subgroupOf H).map τ.toMonoidHom = (G j).subgroupOf H') := by
  sorry

end OMA.S_mo_140431
