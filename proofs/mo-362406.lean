import OMAStatements.S_mo_362406

/-!
Disproof of the statement of MathOverflow 362406: the Jaccard kernel of the Cayley embedding is not
right invariant in general.

Counterexample: the dihedral group of order 6, `DihedralGroup 3`, which is isomorphic to `S₃`.
Number its elements `0, 1, 2, 3, 4, 5 ↦ r 0, r 1, r 2, sr 0, sr 1, sr 2` and take `g = sr 0`,
`h = 1`, `x = r 1`. Then `J(g,h) = 6/24 = 1/4` but `J(gx,hx) = J(sr 1, r 1) = 2/28 = 1/14`.
The counts are checked by `decide` on the labels `Fin 6`. Left invariance does hold in general.
Right invariance fails for every numbering of `S₃`, which was checked by exact computation
outside Lean.
-/

open OMA.S_mo_362406 DihedralGroup

namespace OMA.Disproof_mo_362406

/-- The numbering `0, 1, 2, 3, 4, 5 ↦ r 0, r 1, r 2, sr 0, sr 1, sr 2` of `DihedralGroup 3`. -/
def lab : Fin 6 ≃ DihedralGroup 3 where
  toFun := ![r 0, r 1, r 2, sr 0, sr 1, sr 2]
  invFun
    | r j => Fin.castAdd 3 j
    | sr j => Fin.natAdd 3 j
  left_inv := by decide
  right_inv := by decide

theorem card_inter_gh : (X (cayleyPerm lab (sr 0)) ∩ X (cayleyPerm lab 1)).card = 6 := by
  decide

theorem card_union_gh : (X (cayleyPerm lab (sr 0)) ∪ X (cayleyPerm lab 1)).card = 24 := by
  decide

theorem card_inter_gxhx :
    (X (cayleyPerm lab (sr 0 * r 1)) ∩ X (cayleyPerm lab (1 * r 1))).card = 2 := by
  decide

theorem card_union_gxhx :
    (X (cayleyPerm lab (sr 0 * r 1)) ∪ X (cayleyPerm lab (1 * r 1))).card = 28 := by
  decide

/-- With labels `Fin m`, where `m = 6`, the numbering `lab` and `g = sr 0`, `h = 1`, `x = r 1`
violate `J(g,h) = J(gx,hx)`. -/
theorem not_bi_invariant (m : ℕ) (hm : m = 6) :
    ¬ ∀ (e : Fin m ≃ DihedralGroup 3) (g h x : DihedralGroup 3),
      J (cayleyPerm e g) (cayleyPerm e h) = J (cayleyPerm e (g * x)) (cayleyPerm e (h * x)) ∧
        J (cayleyPerm e (g * x)) (cayleyPerm e (h * x)) =
          J (cayleyPerm e (x * g)) (cayleyPerm e (x * h)) := by
  subst hm
  intro H
  have h1 := (H lab (sr 0) 1 (r 1)).1
  unfold J at h1
  rw [card_inter_gh, card_union_gh, card_inter_gxhx, card_union_gxhx] at h1
  norm_num at h1

end OMA.Disproof_mo_362406

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362406.main) := by
  intro H
  exact OMA.Disproof_mo_362406.not_bi_invariant (Nat.card (DihedralGroup 3))
    (by rw [DihedralGroup.nat_card]) (H (DihedralGroup 3))
