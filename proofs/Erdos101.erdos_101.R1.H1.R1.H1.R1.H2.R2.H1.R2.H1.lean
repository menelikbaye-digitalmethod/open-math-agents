import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H1.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H1.R2
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2.H1 := by
  classical
  intro α β ι T key C w hfib hw hinj
  let K : Finset β := T.image key
  have hFne : ∀ k : K, (T.filter (fun t => key t = k.1)).Nonempty := by
    intro k
    obtain ⟨t, htT, htk⟩ := Finset.mem_image.mp k.2
    exact ⟨t, Finset.mem_filter.mpr ⟨htT, htk⟩⟩
  let a0 : K → α := fun k => (hFne k).choose
  have ha0 : ∀ k : K, a0 k ∈ T.filter (fun t => key t = k.1) := fun k => (hFne k).choose_spec
  let a1 : K → α := fun k =>
    if h : ((T.filter (fun t => key t = k.1)).erase (a0 k)).Nonempty then h.choose else a0 k
  have ha1 : ∀ k : K, a1 k ∈ T.filter (fun t => key t = k.1) := by
    intro k
    dsimp only [a1]
    split_ifs with h
    · exact Finset.mem_of_mem_erase h.choose_spec
    · exact ha0 k
  let pick : K → Bool → α := fun k b => if b then a1 k else a0 k
  have hpick_mem : ∀ k b, pick k b ∈ T ∧ key (pick k b) = k.1 := by
    intro k b
    cases b
    · exact Finset.mem_filter.mp (ha0 k)
    · exact Finset.mem_filter.mp (ha1 k)
  have hpick_cov : ∀ (k : K) (t : α), t ∈ T → key t = k.1 → ∃ b : Bool, pick k b = t := by
    intro k t htT htk
    have htF : t ∈ T.filter (fun x => key x = k.1) := Finset.mem_filter.mpr ⟨htT, htk⟩
    by_cases hta : t = a0 k
    · exact ⟨false, hta.symm⟩
    · have hte : t ∈ (T.filter (fun x => key x = k.1)).erase (a0 k) :=
        Finset.mem_erase.mpr ⟨hta, htF⟩
      have hne : ((T.filter (fun x => key x = k.1)).erase (a0 k)).Nonempty := ⟨t, hte⟩
      have hcard : ((T.filter (fun x => key x = k.1)).erase (a0 k)).card ≤ 1 := by
        have h1 := Finset.card_erase_of_mem (ha0 k)
        have h2 := hfib k.1
        omega
      have heq : hne.choose = t :=
        Finset.card_le_one.mp hcard _ hne.choose_spec _ hte
      refine ⟨true, ?_⟩
      simp only [pick, a1, ite_true, dif_pos hne, heq]
  let M : (K → Bool) → Finset α := fun σ => K.attach.image (fun k => pick k (σ k))
  let Dsub : (K → Bool) → Finset C := fun σ =>
    C.attach.filter (fun e => ∀ j : Fin 4, w e j ∈ M σ)
  have hcount : ∀ e : C,
      Fintype.card (K → Bool) ≤
        16 * (Finset.univ.filter (fun σ : K → Bool => ∀ j : Fin 4, w e j ∈ M σ)).card := by
    intro e
    let kj : Fin 4 → K := fun j => ⟨key (w e j), Finset.mem_image_of_mem key (hw e j)⟩
    have hkj_inj : Function.Injective kj := by
      intro j1 j2 h
      exact hinj e (congrArg Subtype.val h)
    have hbj_ex : ∀ j : Fin 4, ∃ b : Bool, pick (kj j) b = w e j :=
      fun j => hpick_cov (kj j) (w e j) (hw e j) rfl
    let bj : Fin 4 → Bool := fun j => (hbj_ex j).choose
    have hbj : ∀ j : Fin 4, pick (kj j) (bj j) = w e j := fun j => (hbj_ex j).choose_spec
    let Good : Finset (K → Bool) :=
      Finset.univ.filter (fun σ : K → Bool => ∀ j : Fin 4, σ (kj j) = bj j)
    let ψ : (K → Bool) → (Fin 4 → Bool) × (K → Bool) := fun σ =>
      (fun j => σ (kj j), fun k => if h : ∃ j : Fin 4, kj j = k then bj h.choose else σ k)
    have hψ_maps : ∀ σ ∈ (Finset.univ : Finset (K → Bool)),
        ψ σ ∈ (Finset.univ : Finset (Fin 4 → Bool)) ×ˢ Good := by
      intro σ _
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
      dsimp only [ψ]
      have hex : ∃ j' : Fin 4, kj j' = kj j := ⟨j, rfl⟩
      rw [dif_pos hex]
      have : hex.choose = j := hkj_inj hex.choose_spec
      rw [this]
    have hψ_inj : Set.InjOn ψ (Finset.univ : Finset (K → Bool)) := by
      intro σ1 _ σ2 _ h
      have h1 : (ψ σ1).1 = (ψ σ2).1 := congrArg Prod.fst h
      have h2 : (ψ σ1).2 = (ψ σ2).2 := congrArg Prod.snd h
      funext k
      by_cases hex : ∃ j : Fin 4, kj j = k
      · obtain ⟨j, rfl⟩ := hex
        exact congrFun h1 j
      · have hk := congrFun h2 k
        dsimp only [ψ] at hk
        rwa [dif_neg hex, dif_neg hex] at hk
    have hle1 : (Finset.univ : Finset (K → Bool)).card ≤
        ((Finset.univ : Finset (Fin 4 → Bool)) ×ˢ Good).card :=
      Finset.card_le_card_of_injOn ψ hψ_maps hψ_inj
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ] at hle1
    have h16 : Fintype.card (Fin 4 → Bool) = 16 := by decide
    rw [h16] at hle1
    have hsub : Good ⊆ Finset.univ.filter (fun σ : K → Bool => ∀ j : Fin 4, w e j ∈ M σ) := by
      intro σ hσ
      have hσ' := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
      refine Finset.mem_image.mpr ⟨kj j, Finset.mem_attach _ _, ?_⟩
      rw [hσ' j, hbj j]
    exact hle1.trans (Nat.mul_le_mul_left 16 (Finset.card_le_card hsub))
  have hsum_le : C.card * Fintype.card (K → Bool) ≤ 16 * ∑ σ : K → Bool, (Dsub σ).card := by
    have h1 : C.card * Fintype.card (K → Bool) = ∑ _e ∈ C.attach, Fintype.card (K → Bool) := by
      rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
    have h2 : ∑ e ∈ C.attach,
        (Finset.univ.filter (fun σ : K → Bool => ∀ j : Fin 4, w e j ∈ M σ)).card =
        ∑ σ : K → Bool, (Dsub σ).card := by
      simp only [Dsub, Finset.card_filter]
      exact Finset.sum_comm
    calc C.card * Fintype.card (K → Bool)
        = ∑ _e ∈ C.attach, Fintype.card (K → Bool) := h1
      _ ≤ ∑ e ∈ C.attach, 16 * (Finset.univ.filter (fun σ : K → Bool => ∀ j : Fin 4, w e j ∈ M σ)).card :=
          Finset.sum_le_sum fun e _ => hcount e
      _ = 16 * ∑ e ∈ C.attach, (Finset.univ.filter (fun σ : K → Bool => ∀ j : Fin 4, w e j ∈ M σ)).card :=
          (Finset.mul_sum _ _ _).symm
      _ = 16 * ∑ σ : K → Bool, (Dsub σ).card := by rw [h2]
  have hex_σ : ∃ σ : K → Bool, C.card ≤ 16 * (Dsub σ).card := by
    by_contra hno
    push_neg at hno
    have hlt : ∑ σ : K → Bool, 16 * (Dsub σ).card < ∑ _σ : K → Bool, C.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨fun _ => false⟩)
        fun σ _ => hno σ
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [Nat.mul_comm] at hsum_le
    omega
  obtain ⟨σ, hσ⟩ := hex_σ
  refine ⟨M σ, ?_, ?_, (Dsub σ).image Subtype.val, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hpick_mem k (σ k)).1
  · intro x hx y hy hxy
    obtain ⟨k1, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k2, _, rfl⟩ := Finset.mem_image.mp hy
    have hk : k1 = k2 := Subtype.ext (by
      rw [← (hpick_mem k1 (σ k1)).2, ← (hpick_mem k2 (σ k2)).2, hxy])
    rw [hk]
  · intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    exact e.2
  · have hcardD : ((Dsub σ).image Subtype.val).card = (Dsub σ).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [hcardD]
    exact hσ
  · intro e he j
    obtain ⟨e', he', heq⟩ := Finset.mem_image.mp he
    have hee : e' = e := Subtype.ext heq
    rw [← hee]
    exact (Finset.mem_filter.mp he').2 j
