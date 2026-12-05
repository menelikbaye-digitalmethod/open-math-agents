import OMAStatements.S_mo_417824

open OMA.S_mo_417824

theorem OMA.solution : type_of% @OMA.S_mo_417824.main := by
  intro V _ G k
  classical
  let P : CyclicTuple G k → Prop := fun f => Function.Injective f.val
  let Bad := {f : CyclicTuple G k // ¬ P f}
  have collision (f : Bad) : ∃ i j, f.val.val i = f.val.val j ∧ i ≠ j :=
    Function.not_injective_iff.mp f.property
  choose left right hval hne using collision
  let encode (f : Bad) : Fin (k + 1) × Fin (k + 1) × (Fin k → V) :=
    (left f, right f, fun t => f.val.val ((left f).succAbove t))
  have hencode : Function.Injective encode := by
    intro f g h
    have hl : left f = left g := congrArg Prod.fst h
    have hr : right f = right g := congrArg (fun x => x.2.1) h
    have ht (t : Fin k) : f.val.val ((left f).succAbove t) =
        g.val.val ((left f).succAbove t) := by
      have heq := congrFun (congrArg (fun x => x.2.2) h) t
      change f.val.val ((left f).succAbove t) = g.val.val ((left g).succAbove t) at heq
      rwa [← hl] at heq
    have hkeep (i : Fin (k + 1)) (hi : i ≠ left f) : f.val.val i = g.val.val i := by
      obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hi
      exact ht t
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i = left f
    · subst i
      calc
        f.val.val (left f) = f.val.val (right f) := hval f
        _ = g.val.val (right f) := hkeep _ (hne f).symm
        _ = g.val.val (left f) := by rw [hl, hr, hval g]
    · exact hkeep i hi
  haveI : Fintype (CyclicTuple G k) := by
    unfold CyclicTuple
    infer_instance
  change Nat.card (CyclicTuple G k) - Nat.card {f : CyclicTuple G k // P f} ≤ _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_subtype_compl P]
  change Fintype.card Bad ≤ _
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Nat.mul_assoc] using
    Fintype.card_le_of_injective encode hencode
