import OMAStatements.S_mo_433631
import Mathlib

open OMA.S_mo_433631

theorem OMA.solution : type_of% @OMA.S_mo_433631.main := by
  let s : Preorder PreorderModel :=
    { le := fun P Q => Nonempty (P.carrier ↪o Q.carrier)
      le_refl := fun P => ⟨RelEmbedding.refl (fun x y : P.carrier => x ≤ y)⟩
      le_trans := fun P Q R hPQ hQR =>
        hPQ.elim (fun f => hQR.elim (fun g => ⟨f.trans g⟩)) }
  refine ⟨s, ?_, ?_, ?_⟩
  · intro P Q
    rfl
  · intro P P' Q Q' e f
    constructor
    · rintro ⟨g⟩
      exact ⟨(e.symm.toOrderEmbedding.trans g).trans f.toOrderEmbedding⟩
    · rintro ⟨g⟩
      exact ⟨(e.toOrderEmbedding.trans g).trans f.symm.toOrderEmbedding⟩
  · let P : PreorderModel := ⟨ULift (Fin 1), inferInstance⟩
    let Q : PreorderModel := ⟨ULift (Fin 2), inferInstance⟩
    refine ⟨P, Q, ?_, ?_⟩
    · exact ⟨(ULift.orderIso.toOrderEmbedding.trans (Fin.castLEOrderEmb (by decide))).trans
        ULift.orderIso.symm.toOrderEmbedding⟩
    · rintro ⟨e⟩
      let f : Fin 2 ↪o Fin 1 :=
        (ULift.orderIso.symm.toOrderEmbedding.trans e).trans ULift.orderIso.toOrderEmbedding
      have h := Fintype.card_le_of_injective f f.injective
      norm_num at h
