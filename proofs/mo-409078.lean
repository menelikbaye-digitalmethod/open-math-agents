import OMAStatements.S_mo_409078
import Mathlib

open OMA.S_mo_409078 in
theorem OMA.solution : type_of% @OMA.S_mo_409078.main := by
  intro m n k counts
  classical
  haveI : Fintype (Colorings m n k counts) := by
    unfold Colorings; infer_instance
  have key := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Perms m n)
    (Colorings m n k counts)
  have hG : Fintype.card (Perms m n) = m.factorial * n.factorial := by
    simp [Perms, Fintype.card_prod, Fintype.card_perm]
  rw [Nat.card_eq_fintype_card, ← hG, ← key]
  apply Finset.sum_congr rfl
  intro g _
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro A
  show g • A = A ↔ _
  constructor
  · intro h x
    have h2 := congrArg (fun B : Colorings m n k counts => B.val (permute g x)) h
    simpa [HSMul.hSMul, SMul.smul, act] using h2.symm
  · intro h
    apply Subtype.ext
    funext x
    show A.val ((permute g).symm x) = A.val x
    have := h ((permute g).symm x)
    simpa using this.symm
