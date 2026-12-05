import OMAStatements.S_mo_483878

open OMA.S_mo_483878

section GLProof

private def neg (φ : Form) : Form := Form.imp φ Form.bot

private inductive Deriv : List Form → Form → Prop
  | mem {Γ : List Form} {ψ : Form} : ψ ∈ Γ → Deriv Γ ψ
  | ofGL {Γ : List Form} {ψ : Form} : ProvableGL ψ → Deriv Γ ψ
  | mp {Γ : List Form} {ψ χ : Form} : Deriv Γ (Form.imp ψ χ) → Deriv Γ ψ → Deriv Γ χ

private lemma deriv_nil {ψ : Form} (h : Deriv [] ψ) : ProvableGL ψ := by
  generalize hΓ : ([] : List Form) = Γ at h
  induction h with
  | mem hm => subst hΓ; cases hm
  | ofGL hp => exact hp
  | mp _ _ ih1 ih2 => exact ProvableWith.mp ih1 ih2

private lemma deriv_mono {Γ₁ Γ₂ : List Form} {ψ : Form}
    (hsub : ∀ χ ∈ Γ₁, χ ∈ Γ₂) (hd : Deriv Γ₁ ψ) : Deriv Γ₂ ψ := by
  induction hd with
  | mem hm => exact Deriv.mem (hsub _ hm)
  | ofGL hp => exact Deriv.ofGL hp
  | mp _ _ ih1 ih2 => exact Deriv.mp ih1 ih2

private lemma gl_imp_refl (φ : Form) : ProvableGL (Form.imp φ φ) := by
  have h1 : ProvableGL (Form.imp (Form.imp φ (Form.imp (Form.imp φ φ) φ))
      (Form.imp (Form.imp φ (Form.imp φ φ)) (Form.imp φ φ))) :=
    ProvableWith.ax2 φ (Form.imp φ φ) φ
  have h2 : ProvableGL (Form.imp φ (Form.imp (Form.imp φ φ) φ)) :=
    ProvableWith.ax1 φ (Form.imp φ φ)
  have h3 : ProvableGL (Form.imp φ (Form.imp φ φ)) :=
    ProvableWith.ax1 φ φ
  exact ProvableWith.mp (ProvableWith.mp h1 h2) h3

private lemma deduction {Γ : List Form} {α β : Form} (hd : Deriv (α :: Γ) β) :
    Deriv Γ (Form.imp α β) := by
  generalize hΓ : α :: Γ = Γ' at hd
  induction hd generalizing α Γ with
  | mem hm =>
    subst hΓ
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact Deriv.ofGL (gl_imp_refl _)
    · exact Deriv.mp (Deriv.ofGL (ProvableWith.ax1 _ _)) (Deriv.mem hm')
  | ofGL hp =>
    exact Deriv.mp (Deriv.ofGL (ProvableWith.ax1 _ _)) (Deriv.ofGL hp)
  | mp _ _ ih1 ih2 =>
    have i1 := ih1 hΓ
    have i2 := ih2 hΓ
    exact Deriv.mp (Deriv.mp (Deriv.ofGL (ProvableWith.ax2 α _ _)) i1) i2

private lemma gl_exfalso (φ : Form) : ProvableGL (Form.imp Form.bot φ) := by
  apply deriv_nil
  apply deduction
  have h1 : Deriv [Form.bot] (Form.imp (Form.imp φ Form.bot) Form.bot) :=
    Deriv.mp (Deriv.ofGL (ProvableWith.ax1 Form.bot (Form.imp φ Form.bot))) (Deriv.mem (by simp))
  exact Deriv.mp (Deriv.ofGL (ProvableWith.ax3 φ)) h1

private lemma deriv_of_neg_bot {Γ : List Form} {ψ : Form} (hd : Deriv (neg ψ :: Γ) Form.bot) :
    Deriv Γ ψ :=
  Deriv.mp (Deriv.ofGL (ProvableWith.ax3 ψ)) (deduction hd)

private lemma gl_k_list (Γ : List Form) {ψ : Form} (hd : Deriv Γ ψ) :
    Deriv (Γ.map Form.box) (Form.box ψ) := by
  induction Γ generalizing ψ with
  | nil =>
    exact Deriv.ofGL (ProvableWith.nec (deriv_nil hd))
  | cons α Γ ih =>
    have hd_imp : Deriv Γ (Form.imp α ψ) := deduction hd
    have hd_box : Deriv (Γ.map Form.box) (Form.box (Form.imp α ψ)) := ih hd_imp
    have hd_w : Deriv (Form.box α :: Γ.map Form.box) (Form.box (Form.imp α ψ)) :=
      deriv_mono (fun _ h => List.mem_cons_of_mem _ h) hd_box
    have hd_imp_box : Deriv (Form.box α :: Γ.map Form.box) (Form.imp (Form.box α) (Form.box ψ)) :=
      Deriv.mp (Deriv.ofGL (ProvableWith.axK α ψ)) hd_w
    exact Deriv.mp hd_imp_box (Deriv.mem (by simp))

private lemma gl_four (ψ : Form) : ProvableGL (Form.imp (Form.box ψ) (Form.box (Form.box ψ))) := by
  let A : Form := Form.imp (Form.imp ψ (Form.imp (Form.box ψ) Form.bot)) Form.bot
  have hA_left : Deriv [A] ψ := by
    apply deriv_of_neg_bot
    have h1 : Deriv [neg ψ, A] (Form.imp ψ (Form.imp (Form.box ψ) Form.bot)) := by
      apply deduction
      have hbot : Deriv [ψ, neg ψ, A] Form.bot :=
        Deriv.mp (Deriv.mem (List.mem_cons_of_mem _ List.mem_cons_self)) (Deriv.mem List.mem_cons_self)
      exact Deriv.mp (Deriv.ofGL (gl_exfalso (Form.imp (Form.box ψ) Form.bot))) hbot
    exact Deriv.mp (Deriv.mem (List.mem_cons_of_mem _ List.mem_cons_self)) h1
  have hA_right : Deriv [A] (Form.box ψ) := by
    apply deriv_of_neg_bot
    have h1 : Deriv [neg (Form.box ψ), A] (Form.imp ψ (Form.imp (Form.box ψ) Form.bot)) :=
      Deriv.mp (Deriv.ofGL (ProvableWith.ax1 (Form.imp (Form.box ψ) Form.bot) ψ))
        (Deriv.mem List.mem_cons_self)
    exact Deriv.mp (Deriv.mem (List.mem_cons_of_mem _ List.mem_cons_self)) h1
  have hA_intro : Deriv [Form.box A, ψ] A := by
    apply deduction
    have hbox_psi : Deriv [Form.imp ψ (Form.imp (Form.box ψ) Form.bot), Form.box A, ψ] (Form.box ψ) :=
      deriv_mono (fun z hz => by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
        subst hz
        exact List.mem_cons_of_mem _ List.mem_cons_self) (gl_k_list [A] hA_left)
    have himp : Deriv [Form.imp ψ (Form.imp (Form.box ψ) Form.bot), Form.box A, ψ]
        (Form.imp (Form.box ψ) Form.bot) :=
      Deriv.mp (Deriv.mem List.mem_cons_self)
        (Deriv.mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    exact Deriv.mp himp hbox_psi
  have h_psi_to_boxA : Deriv [ψ] (Form.imp (Form.box A) A) := deduction hA_intro
  have h_box_psi_to_boxL : Deriv [Form.box ψ] (Form.box (Form.imp (Form.box A) A)) :=
    gl_k_list [ψ] h_psi_to_boxA
  have h_box_psi_to_boxA : Deriv [Form.box ψ] (Form.box A) :=
    Deriv.mp (Deriv.ofGL (ProvableWith.axL A)) h_box_psi_to_boxL
  have h_boxA_to_boxbox : Deriv [Form.box A] (Form.box (Form.box ψ)) :=
    gl_k_list [A] hA_right
  have h_chain : Deriv [Form.box ψ] (Form.box (Form.box ψ)) :=
    Deriv.mp (deduction h_boxA_to_boxbox |> deriv_mono (fun _ h => by cases h)) h_box_psi_to_boxA
  exact deriv_nil (deduction h_chain)

private lemma deriv_cut {Γ : List Form} {α β : Form}
    (h1 : Deriv Γ α) (h2 : Deriv (α :: Γ) β) : Deriv Γ β :=
  Deriv.mp (deduction h2) h1

private def sub : Form → Finset Form
  | Form.var n => {Form.var n}
  | Form.bot => {Form.bot}
  | Form.imp α β => insert (Form.imp α β) (sub α ∪ sub β)
  | Form.box α => insert (Form.box α) (sub α)

private lemma mem_sub_self (φ : Form) : φ ∈ sub φ := by
  cases φ <;> simp [sub]

private lemma sub_imp_left {φ α β : Form} (h : Form.imp α β ∈ sub φ) : α ∈ sub φ := by
  induction φ with
  | var _ => simp [sub] at h
  | bot => simp [sub] at h
  | imp γ δ ih1 ih2 =>
    simp only [sub, Finset.mem_insert, Finset.mem_union] at h ⊢
    rcases h with heq | h1 | h2
    · injection heq with hα _; subst hα; exact Or.inr (Or.inl (mem_sub_self _))
    · exact Or.inr (Or.inl (ih1 h1))
    · exact Or.inr (Or.inr (ih2 h2))
  | box γ ih =>
    simp only [sub, Finset.mem_insert] at h ⊢
    rcases h with heq | h1
    · injection heq
    · exact Or.inr (ih h1)

private lemma sub_imp_right {φ α β : Form} (h : Form.imp α β ∈ sub φ) : β ∈ sub φ := by
  induction φ with
  | var _ => simp [sub] at h
  | bot => simp [sub] at h
  | imp γ δ ih1 ih2 =>
    simp only [sub, Finset.mem_insert, Finset.mem_union] at h ⊢
    rcases h with heq | h1 | h2
    · injection heq with _ hβ; subst hβ; exact Or.inr (Or.inr (mem_sub_self _))
    · exact Or.inr (Or.inl (ih1 h1))
    · exact Or.inr (Or.inr (ih2 h2))
  | box γ ih =>
    simp only [sub, Finset.mem_insert] at h ⊢
    rcases h with heq | h1
    · injection heq
    · exact Or.inr (ih h1)

private lemma sub_box {φ α : Form} (h : Form.box α ∈ sub φ) : α ∈ sub φ := by
  induction φ with
  | var _ => simp [sub] at h
  | bot => simp [sub] at h
  | imp γ δ ih1 ih2 =>
    simp only [sub, Finset.mem_insert, Finset.mem_union] at h ⊢
    rcases h with heq | h1 | h2
    · injection heq
    · exact Or.inr (Or.inl (ih1 h1))
    · exact Or.inr (Or.inr (ih2 h2))
  | box γ ih =>
    simp only [sub, Finset.mem_insert] at h ⊢
    rcases h with heq | h1
    · injection heq with hα; subst hα; exact Or.inr (mem_sub_self _)
    · exact Or.inr (ih h1)

private def Consistent (Γ : List Form) : Prop := ¬ Deriv Γ Form.bot

private lemma lindenbaum_aux (acc : List Form) (hcons : Consistent acc) (L : List Form) :
    ∃ acc' : List Form, Consistent acc' ∧ (∀ x ∈ acc, x ∈ acc') ∧
      (∀ x ∈ L, x ∈ acc' ∨ neg x ∈ acc') := by
  induction L generalizing acc with
  | nil => exact ⟨acc, hcons, fun _ hx => hx, fun _ hx => by cases hx⟩
  | cons x L ih =>
    by_cases hcx : Consistent (x :: acc)
    · obtain ⟨acc', hc', hsub, hmem⟩ := ih (x :: acc) hcx
      refine ⟨acc', hc', fun y hy => hsub y (List.mem_cons_of_mem _ hy), fun y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact Or.inl (hsub y (by simp))
      · exact hmem y hy'
    · have hcneg : Consistent (neg x :: acc) := by
        intro hbot
        apply hcons
        have hd_x_bot : Deriv (x :: acc) Form.bot := by
          by_contra hn
          exact hcx hn
        have h1 : Deriv acc (neg x) := deduction hd_x_bot
        have h2 : Deriv acc x := deriv_of_neg_bot hbot
        exact Deriv.mp h1 h2
      obtain ⟨acc', hc', hsub, hmem⟩ := ih (neg x :: acc) hcneg
      refine ⟨acc', hc', fun y hy => hsub y (List.mem_cons_of_mem _ hy), fun y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact Or.inr (hsub (neg y) (by simp))
      · exact hmem y hy'

private noncomputable def lits (φ₀ : Form) (S : Finset Form) : List Form :=
  (sub φ₀).toList.map fun ψ => if ψ ∈ S then ψ else neg ψ

private def MCS (φ₀ : Form) : Type :=
  { S : Finset Form // S ⊆ sub φ₀ ∧ Consistent (lits φ₀ S) }

private lemma mcs_finite (φ₀ : Form) : Finite (MCS φ₀) := by
  refine Finite.of_injective (fun Δ : MCS φ₀ => (⟨Δ.1, Finset.mem_powerset.mpr Δ.2.1⟩ :
      { S : Finset Form // S ∈ (sub φ₀).powerset })) ?_
  intro a b hab
  cases a; cases b; simp only [Subtype.mk.injEq] at hab; subst hab; rfl

private lemma mem_lits_of_mem {φ₀ : Form} {S : Finset Form} {ψ : Form}
    (hsub : ψ ∈ sub φ₀) (hmem : ψ ∈ S) : ψ ∈ lits φ₀ S := by
  rw [lits, List.mem_map]
  exact ⟨ψ, Finset.mem_toList.mpr hsub, by simp [hmem]⟩

private lemma neg_mem_lits_of_not_mem {φ₀ : Form} {S : Finset Form} {ψ : Form}
    (hsub : ψ ∈ sub φ₀) (hnot : ψ ∉ S) : neg ψ ∈ lits φ₀ S := by
  rw [lits, List.mem_map]
  exact ⟨ψ, Finset.mem_toList.mpr hsub, by simp [hnot]⟩

private lemma lits_deriv_mem {φ₀ : Form} (Δ : MCS φ₀) {ψ : Form}
    (hsub : ψ ∈ sub φ₀) (hd : Deriv (lits φ₀ Δ.1) ψ) : ψ ∈ Δ.1 := by
  by_contra hnot
  apply Δ.2.2
  exact Deriv.mp (Deriv.mem (neg_mem_lits_of_not_mem hsub hnot)) hd

private lemma extend_mcs (φ₀ : Form) {Γ : List Form} (hcons : Consistent Γ) :
    ∃ Δ : MCS φ₀, ∀ ψ ∈ sub φ₀, (ψ ∈ Γ → ψ ∈ Δ.1) ∧ (neg ψ ∈ Γ → ψ ∉ Δ.1) := by
  obtain ⟨acc', hc', hsub_acc, hmem⟩ := lindenbaum_aux Γ hcons (sub φ₀).toList
  let S : Finset Form := (sub φ₀).filter (· ∈ acc')
  have hS_sub : S ⊆ sub φ₀ := Finset.filter_subset _ _
  have hlits_sub : ∀ χ ∈ lits φ₀ S, χ ∈ acc' := by
    intro χ hχ
    rw [lits, List.mem_map] at hχ
    obtain ⟨ψ, hψ_list, rfl⟩ := hχ
    have hψ_sub : ψ ∈ sub φ₀ := Finset.mem_toList.mp hψ_list
    split_ifs with hψ_S
    · exact (Finset.mem_filter.mp hψ_S).2
    · rcases hmem ψ hψ_list with h1 | h2
      · exact absurd (Finset.mem_filter.mpr ⟨hψ_sub, h1⟩) hψ_S
      · exact h2
  have hS_cons : Consistent (lits φ₀ S) := fun hbot => hc' (deriv_mono hlits_sub hbot)
  refine ⟨⟨S, hS_sub, hS_cons⟩, fun ψ hψ_sub => ?_⟩
  constructor
  · intro hψ_Γ
    exact Finset.mem_filter.mpr ⟨hψ_sub, hsub_acc ψ hψ_Γ⟩
  · intro hneg_Γ hψ_S
    apply hc'
    exact Deriv.mp (Deriv.mem (hsub_acc (neg ψ) hneg_Γ))
      (Deriv.mem (Finset.mem_filter.mp hψ_S).2)

private lemma mcs_bot_not_mem {φ₀ : Form} (Δ : MCS φ₀) : Form.bot ∉ Δ.1 := by
  intro hbot
  by_cases hsub : Form.bot ∈ sub φ₀
  · exact Δ.2.2 (Deriv.mem (mem_lits_of_mem hsub hbot))
  · exact hsub (Δ.2.1 hbot)

private lemma mcs_imp_iff {φ₀ : Form} (Δ : MCS φ₀) {α β : Form}
    (himp : Form.imp α β ∈ sub φ₀) :
    Form.imp α β ∈ Δ.1 ↔ (α ∈ Δ.1 → β ∈ Δ.1) := by
  have hα : α ∈ sub φ₀ := sub_imp_left himp
  have hβ : β ∈ sub φ₀ := sub_imp_right himp
  constructor
  · intro hmem hα_mem
    apply lits_deriv_mem Δ hβ
    exact Deriv.mp (Deriv.mem (mem_lits_of_mem himp hmem))
      (Deriv.mem (mem_lits_of_mem hα hα_mem))
  · intro hcond
    by_contra hnot
    have hneg_imp : neg (Form.imp α β) ∈ lits φ₀ Δ.1 := neg_mem_lits_of_not_mem himp hnot
    by_cases hα_mem : α ∈ Δ.1
    · have hβ_mem : β ∈ Δ.1 := hcond hα_mem
      have hd : Deriv (lits φ₀ Δ.1) (Form.imp α β) :=
        Deriv.mp (Deriv.ofGL (ProvableWith.ax1 β α)) (Deriv.mem (mem_lits_of_mem hβ hβ_mem))
      exact Δ.2.2 (Deriv.mp (Deriv.mem hneg_imp) hd)
    · have hneg_α : neg α ∈ lits φ₀ Δ.1 := neg_mem_lits_of_not_mem hα hα_mem
      have hd : Deriv (lits φ₀ Δ.1) (Form.imp α β) := by
        have h1 : Deriv (α :: lits φ₀ Δ.1) Form.bot :=
          Deriv.mp (Deriv.mem (List.mem_cons_of_mem _ hneg_α)) (Deriv.mem (by simp))
        exact deduction (Deriv.mp (Deriv.ofGL (gl_exfalso β)) h1)
      exact Δ.2.2 (Deriv.mp (Deriv.mem hneg_imp) hd)

private def canonRel (φ₀ : Form) (Δ Θ : MCS φ₀) : Prop :=
  (∀ χ : Form, Form.box χ ∈ sub φ₀ → Form.box χ ∈ Δ.1 → χ ∈ Θ.1 ∧ Form.box χ ∈ Θ.1) ∧
  (∃ χ : Form, Form.box χ ∈ sub φ₀ ∧ Form.box χ ∈ Θ.1 ∧ Form.box χ ∉ Δ.1)

private lemma canonRel_irrefl {φ₀ : Form} (Δ : MCS φ₀) : ¬ canonRel φ₀ Δ Δ := by
  rintro ⟨_, χ, _, h1, h2⟩
  exact h2 h1

private lemma canonRel_trans {φ₀ : Form} {Δ Θ Ξ : MCS φ₀}
    (h1 : canonRel φ₀ Δ Θ) (h2 : canonRel φ₀ Θ Ξ) : canonRel φ₀ Δ Ξ := by
  refine ⟨fun χ hsub hmem => ?_, ?_⟩
  · have hθ := (h1.1 χ hsub hmem).2
    exact h2.1 χ hsub hθ
  · obtain ⟨χ, hsub, hmem_θ, hnot⟩ := h1.2
    exact ⟨χ, hsub, (h2.1 χ hsub hmem_θ).2, hnot⟩

private lemma deriv_subst {Γ₁ Γ₂ : List Form} {ψ : Form}
    (hsub : ∀ χ ∈ Γ₁, Deriv Γ₂ χ) (hd : Deriv Γ₁ ψ) : Deriv Γ₂ ψ := by
  induction hd with
  | mem hm => exact hsub _ hm
  | ofGL hp => exact Deriv.ofGL hp
  | mp _ _ ih1 ih2 => exact Deriv.mp ih1 ih2

private lemma mcs_box_iff {φ₀ : Form} (Δ : MCS φ₀) {α : Form}
    (hbox : Form.box α ∈ sub φ₀) :
    Form.box α ∈ Δ.1 ↔ ∀ Θ : MCS φ₀, canonRel φ₀ Δ Θ → α ∈ Θ.1 := by
  have hα_sub : α ∈ sub φ₀ := sub_box hbox
  constructor
  · intro hmem Θ hrel
    exact (hrel.1 α hbox hmem).1
  · intro hfor
    by_contra hnot
    let boxes : List Form := (sub φ₀).toList.filterMap fun ψ =>
      match ψ with
      | Form.box χ => if Form.box χ ∈ Δ.1 then some χ else none
      | _ => none
    let S : List Form := neg α :: Form.box α :: (boxes ++ boxes.map Form.box)
    have hboxes_mem : ∀ {χ : Form}, χ ∈ boxes → Form.box χ ∈ sub φ₀ ∧ Form.box χ ∈ Δ.1 := by
      intro χ hχ
      rw [List.mem_filterMap] at hχ
      obtain ⟨ψ, hψ_sub, hψ_eq⟩ := hχ
      cases ψ with
      | box γ =>
        simp only at hψ_eq
        split_ifs at hψ_eq with hmem
        · injection hψ_eq with hγ; subst hγ
          exact ⟨Finset.mem_toList.mp hψ_sub, hmem⟩
      | var _ => simp at hψ_eq
      | imp _ _ => simp at hψ_eq
      | bot => simp at hψ_eq
    have hmem_boxes : ∀ {χ : Form}, Form.box χ ∈ sub φ₀ → Form.box χ ∈ Δ.1 → χ ∈ boxes := by
      intro χ hsub hmem
      rw [List.mem_filterMap]
      refine ⟨Form.box χ, Finset.mem_toList.mpr hsub, ?_⟩
      simp [hmem]
    have hcons_S : Consistent S := by
      intro hbot
      have hd1 : Deriv (boxes ++ boxes.map Form.box) (Form.imp (Form.box α) α) :=
        deduction (deriv_of_neg_bot (deriv_mono (fun _ h => by
          simp only [S, List.mem_cons] at h ⊢
          rcases h with rfl | rfl | h
          · simp
          · right; left; rfl
          · right; right; exact h) hbot))
      have hd2 : Deriv ((boxes ++ boxes.map Form.box).map Form.box) (Form.box (Form.imp (Form.box α) α)) :=
        gl_k_list _ hd1
      have hd3 : Deriv (boxes.map Form.box) (Form.box (Form.imp (Form.box α) α)) := by
        refine deriv_subst (fun z hz => ?_) hd2
        rw [List.mem_map] at hz
        obtain ⟨u, hu_mem, rfl⟩ := hz
        rw [List.mem_append] at hu_mem
        rcases hu_mem with hu_b | hu_mb
        · exact Deriv.mem (List.mem_map.mpr ⟨u, hu_b, rfl⟩)
        · rw [List.mem_map] at hu_mb
          obtain ⟨v, hv_b, rfl⟩ := hu_mb
          exact Deriv.mp (Deriv.ofGL (gl_four v)) (Deriv.mem (List.mem_map.mpr ⟨v, hv_b, rfl⟩))
      have hd4 : Deriv (boxes.map Form.box) (Form.box α) :=
        Deriv.mp (Deriv.ofGL (ProvableWith.axL α)) hd3
      have hd5 : Deriv (lits φ₀ Δ.1) (Form.box α) := by
        refine deriv_mono (fun z hz => ?_) hd4
        rw [List.mem_map] at hz
        obtain ⟨χ, hχ, rfl⟩ := hz
        obtain ⟨hsub_χ, hmem_χ⟩ := hboxes_mem hχ
        exact mem_lits_of_mem hsub_χ hmem_χ
      exact hnot (lits_deriv_mem Δ hbox hd5)
    obtain ⟨Θ, hΘ⟩ := extend_mcs φ₀ hcons_S
    have hrel : canonRel φ₀ Δ Θ := by
      refine ⟨fun χ hsub_χ hmem_χ => ?_, α, hbox, ?_, hnot⟩
      · have hχ_b : χ ∈ boxes := hmem_boxes hsub_χ hmem_χ
        have h1 : χ ∈ S := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append.mpr (Or.inl hχ_b)))
        have h2 : Form.box χ ∈ S := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨χ, hχ_b, rfl⟩))))
        exact ⟨(hΘ χ (sub_box hsub_χ)).1 h1, (hΘ (Form.box χ) hsub_χ).1 h2⟩
      · exact (hΘ (Form.box α) hbox).1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hα_in : α ∈ Θ.1 := hfor Θ hrel
    have hα_out : α ∉ Θ.1 := (hΘ α hα_sub).2 List.mem_cons_self
    exact hα_out hα_in

private def eval {W : Type} (rel : W → W → Prop) (val : W → ℕ → Prop) : W → Form → Prop
  | w, Form.var n => val w n
  | _, Form.bot => False
  | w, Form.imp α β => eval rel val w α → eval rel val w β
  | w, Form.box α => ∀ v, rel w v → eval rel val v α

private lemma truth_lemma (φ₀ : Form) (Δ : MCS φ₀) (ψ : Form) (hsub : ψ ∈ sub φ₀) :
    ψ ∈ Δ.1 ↔ eval (canonRel φ₀) (fun Θ n => Form.var n ∈ Θ.1) Δ ψ := by
  induction ψ generalizing Δ with
  | var n =>
    simp [eval]
  | bot =>
    simp only [eval, iff_false]
    exact mcs_bot_not_mem Δ
  | imp α β ih1 ih2 =>
    rw [mcs_imp_iff Δ hsub, eval, ih1 Δ (sub_imp_left hsub), ih2 Δ (sub_imp_right hsub)]
  | box α ih =>
    rw [mcs_box_iff Δ hsub, eval]
    constructor
    · intro h Θ hrel
      exact (ih Θ (sub_box hsub)).mp (h Θ hrel)
    · intro h Θ hrel
      exact (ih Θ (sub_box hsub)).mpr (h Θ hrel)

private lemma boxIter_eval_of_card_lt {W : Type} [Fintype W]
    {rel : W → W → Prop} [DecidableRel rel]
    (hirr : ∀ w, ¬ rel w w) (htrans : ∀ {u v w}, rel u v → rel v w → rel u w)
    (val : W → ℕ → Prop) (n : ℕ) :
    ∀ w : W, (Finset.univ.filter (rel w)).card < n → eval rel val w (boxIter n Form.bot) := by
  induction n with
  | zero =>
    intro w hw
    omega
  | succ n ih =>
    intro w hw v hrel
    apply ih v
    have hsub : Finset.univ.filter (rel v) ⊂ Finset.univ.filter (rel w) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun u hu => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact htrans hrel hu
      · have hv_mem : v ∈ Finset.univ.filter (rel w) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hrel
        rw [← heq] at hv_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
        exact hirr v hv_mem
    have hlt := Finset.card_lt_card hsub
    omega

private lemma soundness_axL {W : Type} [Fintype W] [DecidableEq W]
    {rel : W → W → Prop} [DecidableRel rel]
    (hirr : ∀ w, ¬ rel w w) (htrans : ∀ {u v w}, rel u v → rel v w → rel u w)
    (val : W → ℕ → Prop) (φ : Form) (w : W) :
    eval rel val w (Form.imp (Form.box (Form.imp (Form.box φ) φ)) (Form.box φ)) := by
  have haux : ∀ k : ℕ, ∀ v : W, (Finset.univ.filter (rel v)).card = k →
      ¬ eval rel val v φ → ∃ u : W, (u = v ∨ rel v u) ∧ ¬ eval rel val u φ ∧
        eval rel val u (Form.box φ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hcard hv_false
      by_cases hbox : eval rel val v (Form.box φ)
      · exact ⟨v, Or.inl rfl, hv_false, hbox⟩
      · simp only [eval, not_forall] at hbox
        obtain ⟨v', hv'_rel, hv'_false⟩ := hbox
        have hsub : Finset.univ.filter (rel v') ⊂ Finset.univ.filter (rel v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun u hu => ?_, fun heq => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact htrans hv'_rel hu
          · have hv_mem : v' ∈ Finset.univ.filter (rel v) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hv'_rel
            rw [← heq] at hv_mem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
            exact hirr v' hv_mem
        have hlt : (Finset.univ.filter (rel v')).card < k := hcard ▸ Finset.card_lt_card hsub
        obtain ⟨u, hu_or, hu_false, hu_box⟩ := ih _ hlt v' rfl hv'_false
        refine ⟨u, Or.inr ?_, hu_false, hu_box⟩
        rcases hu_or with rfl | hu_rel
        · exact hv'_rel
        · exact htrans hv'_rel hu_rel
  intro hL
  by_contra hnot
  simp only [eval, not_forall] at hnot
  obtain ⟨v, hv_rel, hv_false⟩ := hnot
  obtain ⟨u, hu_or, hu_false, hu_box⟩ := haux _ v rfl hv_false
  have hwu : rel w u := by
    rcases hu_or with rfl | hu_rel
    · exact hv_rel
    · exact htrans hv_rel hu_rel
  exact hu_false (hL u hwu hu_box)

private lemma soundness_with {W : Type} [Fintype W] [DecidableEq W]
    {rel : W → W → Prop} [DecidableRel rel]
    (hirr : ∀ w, ¬ rel w w) (htrans : ∀ {u v w}, rel u v → rel v w → rel u w)
    (val : W → ℕ → Prop) {A : Set Form} (hA : ∀ α ∈ A, ∀ w : W, eval rel val w α)
    {ψ : Form} (hp : ProvableWith A ψ) : ∀ w : W, eval rel val w ψ := by
  induction hp with
  | extra ha => exact hA _ ha
  | ax1 φ ψ => intro w hφ _; exact hφ
  | ax2 φ ψ χ => intro w h1 h2 hφ; exact h1 hφ (h2 hφ)
  | ax3 φ =>
    intro w hnn
    by_contra hnot
    exact hnn hnot
  | axK φ ψ => intro w h1 h2 v hv; exact h1 v hv (h2 v hv)
  | axL φ => exact soundness_axL hirr htrans val φ
  | mp _ _ ih1 ih2 => intro w; exact ih1 w (ih2 w)
  | nec _ ih => intro w v _; exact ih v

end GLProof

theorem OMA.solution : type_of% @OMA.S_mo_483878.main := by
  intro φ hnot
  have hcons : Consistent [neg φ] := by
    intro hbot
    apply hnot
    exact deriv_nil (deriv_of_neg_bot hbot)
  obtain ⟨Δ₀, hΔ₀⟩ := extend_mcs φ hcons
  have hΔ₀_false : ¬ eval (canonRel φ) (fun Θ n => Form.var n ∈ Θ.1) Δ₀ φ := by
    rw [← truth_lemma φ Δ₀ φ (mem_sub_self φ)]
    exact (hΔ₀ φ (mem_sub_self φ)).2 List.mem_cons_self
  have hfin : Finite (MCS φ) := mcs_finite φ
  classical
  let _ : Fintype (MCS φ) := Fintype.ofFinite (MCS φ)
  let n : ℕ := Fintype.card (MCS φ) + 1
  refine ⟨n, fun hprov => ?_⟩
  have hA : ∀ α ∈ ({boxIter n Form.bot} : Set Form), ∀ w : MCS φ,
      eval (canonRel φ) (fun Θ m => Form.var m ∈ Θ.1) w α := by
    rintro α rfl w
    apply boxIter_eval_of_card_lt canonRel_irrefl canonRel_trans _ n w
    have hle : (Finset.univ.filter (canonRel φ w)).card ≤ Fintype.card (MCS φ) :=
      Finset.card_le_univ _
    omega
  have htrue := soundness_with canonRel_irrefl canonRel_trans
    (fun Θ m => Form.var m ∈ Θ.1) hA hprov Δ₀
  exact hΔ₀_false htrue


