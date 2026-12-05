import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R2

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R2.H1 := by
  intro α β ι I E W hI
  classical
  let U := I.biUnion (fun i => (E i).biUnion W)
  have hU : ∀ i ∈ I, ∀ p ∈ E i, ∀ a ∈ W p, a ∈ U := fun i hi p hp a ha =>
    Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_biUnion.2 ⟨p, hp, ha⟩⟩
  let cU : ({b // b ∈ U} → Fin 4) → β → Fin 4 := fun f b => if h : b ∈ U then f ⟨b, h⟩ else 0
  let good : ι → ({b // b ∈ U} → Fin 4) → Prop := fun i f =>
    ∃ label : α → Fin 4, Set.InjOn label (E i) ∧ ∀ p ∈ E i, ∀ a ∈ W p, cU f a = label p
  -- per edge: a 4^(-16) fraction of colourings is good
  have key : ∀ i ∈ I, Fintype.card ({b // b ∈ U} → Fin 4) ≤
      4 ^ 16 * (Finset.univ.filter (fun f => good i f)).card := by
    intro i hi
    obtain ⟨hcard, hdisj, hW⟩ := hI i hi
    let L0 : α → Fin 4 := fun p => if h : p ∈ E i then Fin.castLE hcard ((E i).equivFin ⟨p, h⟩) else 0
    have L0inj : Set.InjOn L0 (E i) := by
      intro p hp q hq hpq
      simp only [L0, dif_pos (Finset.mem_coe.1 hp), dif_pos (Finset.mem_coe.1 hq)] at hpq
      have := (E i).equivFin.injective (Fin.castLE_injective hcard hpq)
      exact congrArg Subtype.val this
    let inV : {b // b ∈ U} → Prop := fun a => ∃ p ∈ E i, a.1 ∈ W p
    let Φ : ({b // b ∈ U} → Fin 4) → ({b // b ∈ U} → Fin 4) := fun f a =>
      if h : inV a then L0 (Classical.choose h) else f a
    have hΦ : ∀ f, good i (Φ f) := by
      intro f
      refine ⟨L0, L0inj, fun p hp a ha => ?_⟩
      have haU := hU i hi p hp a ha
      have hin : inV ⟨a, haU⟩ := ⟨p, hp, ha⟩
      simp only [cU, dif_pos haU, Φ, dif_pos hin]
      obtain ⟨hp', ha'⟩ := Classical.choose_spec hin
      congr 1
      by_contra hne
      exact (Finset.disjoint_left.1 (hdisj hp' hp hne)) ha' ha
    have hVcard : Fintype.card {a : {b // b ∈ U} // inV a} ≤ 16 := by
      have h1 : Fintype.card {a : {b // b ∈ U} // inV a} ≤
          Fintype.card {b // b ∈ (E i).biUnion W} := by
        refine Fintype.card_le_of_injective (fun a => ⟨a.1.1, ?_⟩) ?_
        · obtain ⟨p, hp, ha⟩ := a.2
          exact Finset.mem_biUnion.2 ⟨p, hp, ha⟩
        · intro a b hab
          simp only [Subtype.mk.injEq] at hab
          exact Subtype.ext (Subtype.ext hab)
      have h2 : ((E i).biUnion W).card ≤ 16 := by
        calc ((E i).biUnion W).card ≤ ∑ p ∈ E i, (W p).card := Finset.card_biUnion_le
          _ ≤ (E i).card * 4 := by
              rw [← smul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hW
          _ ≤ 16 := by omega
      rw [Fintype.card_coe] at h1
      omega
    rw [← Finset.card_univ]
    refine Finset.card_le_mul_card_image_of_maps_to (f := Φ)
      (fun f _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hΦ f⟩) _ ?_
    intro g _
    calc (Finset.univ.filter (fun f => Φ f = g)).card
        ≤ (Finset.univ : Finset ({a : {b // b ∈ U} // inV a} → Fin 4)).card := by
          refine Finset.card_le_card_of_injOn (fun f a => f a.1) (fun _ _ => Finset.mem_univ _) ?_
          intro f1 hf1 f2 hf2 h12
          have e1 := (Finset.mem_filter.1 hf1).2
          have e2 := (Finset.mem_filter.1 hf2).2
          funext a
          by_cases ha : inV a
          · exact congrFun h12 ⟨a, ha⟩
          · have := congrFun (e1.trans e2.symm) a
            simpa only [Φ, dif_neg ha] using this
      _ = 4 ^ Fintype.card {a : {b // b ∈ U} // inV a} := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      _ ≤ 4 ^ 16 := Nat.pow_le_pow_right (by norm_num) hVcard
  -- averaging over all colourings
  have avg : ∃ f : {b // b ∈ U} → Fin 4, I.card ≤ 4 ^ 16 * (I.filter (fun i => good i f)).card := by
    by_contra hc
    push Not at hc
    have hlt : ∑ f : {b // b ∈ U} → Fin 4, 4 ^ 16 * (I.filter (fun i => good i f)).card
        < ∑ _f : {b // b ∈ U} → Fin 4, I.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => hc f)
    have hswap : ∑ f : {b // b ∈ U} → Fin 4, (I.filter (fun i => good i f)).card
        = ∑ i ∈ I, (Finset.univ.filter (fun f => good i f)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [← Finset.mul_sum, hswap, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hlt
    have hge : ∑ i ∈ I, Fintype.card ({b // b ∈ U} → Fin 4) ≤
        ∑ i ∈ I, 4 ^ 16 * (Finset.univ.filter (fun f => good i f)).card :=
      Finset.sum_le_sum fun i hi => key i hi
    rw [Finset.sum_const, smul_eq_mul] at hge
    rw [mul_comm] at hlt
    omega
  obtain ⟨f, hf⟩ := avg
  exact ⟨cU f, I.filter (fun i => good i f), Finset.filter_subset _ _, hf,
    fun i hi => (Finset.mem_filter.1 hi).2⟩
