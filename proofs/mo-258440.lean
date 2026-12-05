import OMAStatements.S_mo_258440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258440.main := by
  intro V _ _ 𝓑 t k l hk hl
  have key : ∑ T ∈ (Finset.univ : Finset V).powersetCard t, (𝓑.filter (fun B => T ⊆ B)).card
      = ∑ B ∈ 𝓑, (B.powersetCard t).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [← Finset.card_filter]
    congr 1
    ext T
    simp [Finset.mem_powersetCard, and_comm]
  have h1 : ∑ T ∈ (Finset.univ : Finset V).powersetCard t, (𝓑.filter (fun B => T ⊆ B)).card
      = ∑ T ∈ (Finset.univ : Finset V).powersetCard t, l :=
    Finset.sum_congr rfl (fun T hT => hl T (Finset.mem_powersetCard.mp hT).2)
  have h2 : ∑ B ∈ 𝓑, (B.powersetCard t).card = ∑ B ∈ 𝓑, k.choose t :=
    Finset.sum_congr rfl (fun B hB => by rw [Finset.card_powersetCard, hk B hB])
  rw [h1, h2] at key
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul] at key
  rw [mul_comm]; exact key
