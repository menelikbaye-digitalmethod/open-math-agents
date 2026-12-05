import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R3
-- Credit: @davidtorcivia
-- Colour coding by double counting: among all colourings of B, each line is correctly coloured by a 12^(-12) fraction.

namespace OMA.CC

noncomputable def fix {β : Type*} (v : Fin 12 → β) (f : β → Fin 12) : β → Fin 12 :=
  fun b => by
    classical
    exact if h : ∃ i, v i = b then h.choose else f b

lemma fix_spec {β : Type*} (v : Fin 12 → β) (hv : Function.Injective v) (f : β → Fin 12) (i : Fin 12) :
    fix v f (v i) = i := by
  classical
  have h : ∃ j, v j = v i := ⟨i, rfl⟩
  unfold fix
  rw [dif_pos h]
  exact hv h.choose_spec

lemma fix_other {β : Type*} (v : Fin 12 → β) (f : β → Fin 12) (b : β) (h : ¬ ∃ i, v i = b) :
    fix v f b = f b := by
  classical
  unfold fix
  rw [dif_neg h]

lemma key {β : Type*} [Fintype β] [DecidableEq β] (v : Fin 12 → β) (hv : Function.Injective v) :
    Fintype.card (β → Fin 12) ≤
      (Finset.univ.filter (fun g : β → Fin 12 => ∀ i, g (v i) = i)).card * 12 ^ 12 := by
  classical
  have h1 : Fintype.card (β → Fin 12) ≤
      Fintype.card ({g : β → Fin 12 // ∀ i, g (v i) = i} × (Fin 12 → Fin 12)) := by
    apply Fintype.card_le_of_injective
      (fun f => (⟨fix v f, fix_spec v hv f⟩, fun i => f (v i)))
    intro f f' hff
    have ha : fix v f = fix v f' := congrArg (fun z => (z.1 : β → Fin 12)) hff
    have hb : (fun i => f (v i)) = (fun i => f' (v i)) := congrArg Prod.snd hff
    funext b
    by_cases h : ∃ i, v i = b
    · obtain ⟨i, rfl⟩ := h
      exact congrFun hb i
    · rw [← fix_other v f b h, ← fix_other v f' b h, ha]
  rw [Fintype.card_prod, Fintype.card_subtype] at h1
  simpa using h1

end OMA.CC

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3.H1 := by
  classical
  intro B A w hw
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → (B → Fin 12) → Prop :=
    fun L f => ∀ i, ∀ h : w L i ∈ B, f ⟨w L i, h⟩ = i
  have hgood : ∀ L ∈ A, Fintype.card (B → Fin 12) ≤
      (Finset.univ.filter (fun f : B → Fin 12 => P L f)).card * 12 ^ 12 := by
    intro L hL
    have hk := OMA.CC.key (β := B) (fun i => ⟨w L i, (hw L hL).2 i⟩)
      (fun i j hij => (hw L hL).1 (congrArg Subtype.val hij))
    refine hk.trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    exact ⟨hg.1, fun i h => hg.2 i⟩
  have hsum : ∑ _f : B → Fin 12, A.card ≤
      ∑ f : B → Fin 12, 12 ^ 12 * (A.filter (fun L => P L f)).card := by
    have e1 : ∑ f : B → Fin 12, 12 ^ 12 * (A.filter (fun L => P L f)).card =
        ∑ L ∈ A, (Finset.univ.filter (fun f : B → Fin 12 => P L f)).card * 12 ^ 12 := by
      simp_rw [Finset.card_filter, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun L _ => Finset.sum_congr rfl (fun f _ => ?_))
      ring
    rw [e1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    calc A.card * Fintype.card (B → Fin 12) = ∑ _L ∈ A, Fintype.card (B → Fin 12) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hgood
  obtain ⟨f, -, hf⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty (α := B → Fin 12)) hsum
  refine ⟨fun a => if h : a ∈ B then f ⟨a, h⟩ else 0, hf.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
  intro L hL
  rw [Finset.mem_filter] at hL ⊢
  refine ⟨hL.1, fun i => ?_⟩
  have hmem : w L i ∈ B := (hw L hL.1).2 i
  show (if h : w L i ∈ B then f ⟨w L i, h⟩ else 0) = i
  rw [dif_pos hmem]
  exact hL.2 i hmem
