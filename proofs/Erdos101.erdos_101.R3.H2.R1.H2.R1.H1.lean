import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1

/-!
# Step Erdos101.erdos_101.R3.H2.R1.H2.R1.H1

The probabilistic method, made deterministic by averaging.

* Let `P` be the finite set of all labelled points. A colouring `χ : P → Fin 4 × Fin 4` agrees with
  the injective labelling `f L` on its 16 points for exactly `16 ^ (|P| - 16)` of the `16 ^ |P|`
  colourings (`card_fix`).
* Summing over colourings, the average number of lines `L` with `χ ∘ f L = id` is `|A| / 16 ^ 16`.
  So some colouring achieves at least that many (`Finset.exists_le_of_sum_le`).
-/

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R1
-- Credit: @SulkBash

namespace Erdos101Colouring

open Finset Function

/-- Colourings of a finite type `γ` by `β` that are prescribed on an injective copy of `β`:
there are `|β| ^ (|γ| - |β|)` of them (they are free on the complement). -/
theorem card_fix {γ β : Type*} [Fintype γ] [DecidableEq γ] [Fintype β] [DecidableEq β]
    (x : β → γ) (hx : Injective x) :
    Fintype.card {χ : γ → β // ∀ s, χ (x s) = s} =
      Fintype.card β ^ (Fintype.card γ - Fintype.card β) := by
  classical
  let e : {χ : γ → β // ∀ s, χ (x s) = s} ≃ ({c : γ // c ∉ Set.range x} → β) :=
    { toFun := fun χ c => χ.1 c.1
      invFun := fun g => ⟨fun c => if h : c ∈ Set.range x then
          (Equiv.ofInjective x hx).symm ⟨c, h⟩ else g ⟨c, h⟩, fun s => by
          have hs : x s ∈ Set.range x := ⟨s, rfl⟩
          simp only [dif_pos hs]
          exact (Equiv.ofInjective x hx).symm_apply_eq.mpr rfl⟩
      left_inv := fun χ => by
        apply Subtype.ext
        funext c
        by_cases h : c ∈ Set.range x
        · simp only [dif_pos h]
          obtain ⟨s, rfl⟩ := h
          rw [χ.2 s]
          exact (Equiv.ofInjective x hx).symm_apply_eq.mpr rfl
        · simp only [dif_neg h]
      right_inv := fun g => by
        funext c
        simp only [dif_neg c.2] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_subtype_compl,
    Set.card_range_of_injective hx]

/-- Averaging over colourings: for a family of injective labellings by `β`, some colouring
agrees with at least a `|β| ^ (-|β|)` fraction of them. -/
theorem colour {α β ι : Type*} [DecidableEq α] [Fintype β] [DecidableEq β] [Inhabited β]
    (A : Finset ι) (f : ι → β → α) (hf : ∀ L ∈ A, Injective (f L)) :
    ∃ χ : α → β, ∃ G ⊆ A, A.card ≤ Fintype.card β ^ Fintype.card β * G.card ∧
      ∀ L ∈ G, ∀ s, χ (f L s) = s := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨L0, hL0⟩
  · exact ⟨fun _ => default, ∅, empty_subset _, by simp, by simp⟩
  set P : Finset α := A.biUnion (fun L => (univ : Finset β).image (f L)) with hP
  have memP : ∀ L ∈ A, ∀ s, f L s ∈ P := fun L hL s =>
    mem_biUnion.mpr ⟨L, hL, mem_image.mpr ⟨s, mem_univ _, rfl⟩⟩
  let ext : (↥P → β) → α → β := fun χ a => if h : a ∈ P then χ ⟨a, h⟩ else default
  let good : (↥P → β) → ι → Prop := fun χ L => ∀ s, ext χ (f L s) = s
  have hcount : ∀ L ∈ A, ((univ : Finset (↥P → β)).filter (fun χ => good χ L)).card =
      Fintype.card β ^ (P.card - Fintype.card β) := by
    intro L hL
    let x : β → ↥P := fun s => ⟨f L s, memP L hL s⟩
    have hx : Injective x := fun s t h => hf L hL (congrArg Subtype.val h)
    have hiff : ∀ χ : ↥P → β, good χ L ↔ ∀ s, χ (x s) = s := by
      intro χ
      simp only [good, ext, x, dif_pos (memP L hL _)]
    have h1 : ((univ : Finset (↥P → β)).filter (fun χ => good χ L)) =
        (univ : Finset (↥P → β)).filter (fun χ => ∀ s, χ (x s) = s) := by
      ext χ; simp only [mem_filter, mem_univ, true_and, hiff]
    rw [h1, ← Fintype.card_subtype, card_fix x hx, Fintype.card_coe]
  have hsum : ∑ χ : ↥P → β, (A.filter (good χ)).card =
      A.card * Fintype.card β ^ (P.card - Fintype.card β) := by
    have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset (↥P → β))) (t := A) (r := fun χ L => good χ L)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hdc
    rw [hdc, sum_congr rfl hcount, sum_const, smul_eq_mul]
  have hPβ : Fintype.card β ≤ P.card := by
    have hsub : (univ : Finset β).image (f L0) ⊆ P := fun a ha => by
      obtain ⟨s, -, rfl⟩ := mem_image.mp ha
      exact memP L0 hL0 s
    have := card_le_card hsub
    rwa [card_image_of_injective _ (hf L0 hL0), card_univ] at this
  have key : ∑ _χ : ↥P → β, A.card ≤
      ∑ χ : ↥P → β, Fintype.card β ^ Fintype.card β * (A.filter (good χ)).card := by
    rw [← mul_sum, hsum, sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, smul_eq_mul]
    have hpow : Fintype.card β ^ P.card =
        Fintype.card β ^ Fintype.card β * Fintype.card β ^ (P.card - Fintype.card β) := by
      rw [← pow_add, Nat.add_sub_cancel' hPβ]
    rw [hpow]
    apply le_of_eq
    ring
  obtain ⟨χ, -, hχ⟩ := exists_le_of_sum_le univ_nonempty key
  exact ⟨ext χ, A.filter (good χ), filter_subset _ _, hχ,
    fun L hL => (mem_filter.mp hL).2⟩

end Erdos101Colouring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1.H1 := by
  classical
  intro A f hf
  have h16 : Fintype.card (Fin 4 × Fin 4) = 16 := by simp
  obtain ⟨χ, G, hG, hcard, hχ⟩ := Erdos101Colouring.colour A f hf
  rw [h16] at hcard
  exact ⟨χ, G, hG, hcard, hχ⟩
