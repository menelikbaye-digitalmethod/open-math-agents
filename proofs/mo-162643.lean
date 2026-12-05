import OMAStatements.S_mo_162643
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic
namespace D8Simple
lemma core_bot {G : Type*} [Group G] [IsSimpleGroup G] (K : Subgroup G) (hK : K < ⊤) :
    K.normalCore=⊥ := by
  rcases K.normalCore_normal.eq_bot_or_eq_top with hb | ht
  · exact hb
  · have htop : (⊤ : Subgroup G) ≤ K := ht ▸ K.normalCore_le
    exact False.elim (hK.ne (top_le_iff.mp htop))

lemma impossible {G : Type*} [Group G] [Finite G] (K : Subgroup G) (hK : K < ⊤)
    (N : Subgroup K) [N.Normal] (e : (K ⧸ N) ≃* (G ⧸ K.normalCore)) :
    ¬ IsSimpleGroup G := by
  intro hs
  letI := hs
  have hc := core_bot K hK
  have hquot : Nat.card (G ⧸ K.normalCore)=Nat.card G := by
    rw [hc]
    exact Nat.card_congr QuotientGroup.quotientBot.toEquiv
  have he : Nat.card G ≤ Nat.card K := by
    rw [← hquot,← Nat.card_congr e.toEquiv]
    exact Nat.card_le_card_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite K
  have hlt : Fintype.card K < Fintype.card G := by
    apply Fintype.card_lt_of_injective_not_surjective (Subtype.val : K → G) Subtype.val_injective
    intro hsur
    apply hK.ne
    apply top_le_iff.mp
    intro g _
    obtain ⟨x,rfl⟩ := hsur g
    exact x.property
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at he
  exact (Nat.not_le_of_lt hlt) he
end D8Simple

theorem OMA.solution : type_of% @OMA.S_mo_162643.main := by
  intro G _ _ H K _ hK _ h
  obtain ⟨φ,_⟩ := h
  exact D8Simple.impossible K hK (H.subgroupOf K).normalCore φ
