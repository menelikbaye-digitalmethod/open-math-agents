import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1

open scoped Classical Finset

lemma rainF_card : Fintype.card {h : Fin 4 → Fin 4 //
    ∀ i, (Finset.univ.filter (fun j => h j = i)).card = 1} = 24 := by
  rw [Fintype.card_subtype]; decide

lemma rain_sub_card {α : Type} [Fintype α] [DecidableEq α] (hα : Fintype.card α = 4) :
    Fintype.card {g : α → Fin 4 // ∀ i, (Finset.univ.filter (fun t => g t = i)).card = 1} = 24 := by
  have σ := Fintype.equivFinOfCardEq hα
  rw [← rainF_card]
  refine Fintype.card_congr ((σ.arrowCongr (Equiv.refl _)).subtypeEquiv ?_)
  intro g
  refine forall_congr' fun i => ?_
  rw [Finset.card_filter, Finset.card_filter]
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  rw [Equiv.sum_comp σ.symm (fun t => if g t = i then 1 else 0)]


lemma key {P : Type} [Fintype P] [DecidableEq P] (T : Finset P) (hT : T.card = 4) :
    Fintype.card (P → Fin 4) ≤ 16 * (Finset.univ.filter (fun f : P → Fin 4 =>
      ∀ i : Fin 4, (T.filter (fun p => f p = i)).card = 1)).card := by
  let e := Equiv.piEquivPiSubtypeProd (fun p => p ∈ T) (fun _ => Fin 4)
  have hTc : Fintype.card {p // p ∈ T} = 4 := by simp [hT]
  have h1 : (Finset.univ.filter (fun f : P → Fin 4 =>
      ∀ i : Fin 4, (T.filter (fun p => f p = i)).card = 1)).card
      = Fintype.card {g : {p // p ∈ T} → Fin 4 //
          ∀ i, (Finset.univ.filter (fun t => g t = i)).card = 1} *
        Fintype.card ({p // p ∉ T} → Fin 4) := by
    rw [← Fintype.card_prod, ← Fintype.card_subtype]
    refine Fintype.card_congr ((e.subtypeEquiv (q := fun x => ∀ i,
      (Finset.univ.filter (fun t => x.1 t = i)).card = 1) ?_).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun g : {p // p ∈ T} → Fin 4 =>
        ∀ i, (Finset.univ.filter (fun t => g t = i)).card = 1)))
    intro f
    refine forall_congr' fun i => ?_
    rw [Finset.card_filter, Finset.card_filter]
    rw [← Finset.sum_coe_sort T]
    rfl
  have h2 : Fintype.card (P → Fin 4) = 256 * Fintype.card ({p // p ∉ T} → Fin 4) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
    congr 1
    simp [hT]
  rw [h1, h2, rain_sub_card hTc]
  omega

lemma main_fin {P E : Type} [Fintype P] [DecidableEq P] (F : Finset E) (row : E → Finset P)
    (h : ∀ e ∈ F, (row e).card = 4) :
    ∃ color : P → Fin 4, F.card ≤ 16 * (F.filter (fun e =>
      ∀ i : Fin 4, ((row e).filter (fun p => color p = i)).card = 1)).card := by
  by_contra hc
  push Not at hc
  have hlt : ∑ f : P → Fin 4, 16 * (F.filter (fun e =>
      ∀ i : Fin 4, ((row e).filter (fun p => f p = i)).card = 1)).card
      < ∑ _f : P → Fin 4, F.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => hc f)
  have hswap : ∑ f : P → Fin 4, (F.filter (fun e =>
      ∀ i : Fin 4, ((row e).filter (fun p => f p = i)).card = 1)).card
      = ∑ e ∈ F, (Finset.univ.filter (fun f : P → Fin 4 =>
      ∀ i : Fin 4, ((row e).filter (fun p => f p = i)).card = 1)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [← Finset.mul_sum, hswap, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hlt
  have hge : ∑ e ∈ F, Fintype.card (P → Fin 4) ≤ ∑ e ∈ F, 16 * (Finset.univ.filter
      (fun f : P → Fin 4 => ∀ i : Fin 4, ((row e).filter (fun p => f p = i)).card = 1)).card :=
    Finset.sum_le_sum fun e he => key (row e) (h e he)
  rw [Finset.sum_const, smul_eq_mul] at hge
  rw [mul_comm] at hlt
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1.H1 := by
  intro P E _ F row hrow
  classical
  let S := F.biUnion row
  have hS : ∀ e ∈ F, ∀ p ∈ row e, p ∈ S := fun e he p hp => Finset.mem_biUnion.2 ⟨e, he, hp⟩
  let row' : E → Finset {p // p ∈ S} := fun e => (row e).subtype (· ∈ S)
  have hcard' : ∀ e ∈ F, ∀ q : {p // p ∈ S} → Prop, ∀ [DecidablePred q],
      ((row' e).filter q).card = ((row e).filter (fun p => ∃ h : p ∈ S, q ⟨p, h⟩)).card := by
    intro e he q _
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext p
    simp only [row', Finset.mem_map, Finset.mem_filter, Finset.mem_subtype,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, hx, h2⟩
    · rintro ⟨h1, hx, h2⟩
      exact ⟨⟨p, hx⟩, ⟨h1, h2⟩, rfl⟩
  have hrow' : ∀ e ∈ F, (row' e).card = 4 := by
    intro e he
    have := hcard' e he (fun _ => True)
    rw [Finset.filter_true] at this
    rw [this, ← hrow e he]
    congr 1
    exact Finset.filter_true_of_mem fun p hp => ⟨hS e he p hp, trivial⟩
  obtain ⟨c, hc⟩ := main_fin F row' hrow'
  let color : P → Fin 4 := fun p => if h : p ∈ S then c ⟨p, h⟩ else 0
  refine ⟨color, _, Finset.filter_subset _ F, hc, ?_⟩
  intro e he i
  rw [Finset.mem_filter] at he
  rw [← he.2 i, hcard' e he.1 (fun x => c x = i)]
  congr 1
  refine Finset.filter_congr fun p hp => ?_
  have hpS := hS e he.1 p hp
  simp [color, hpS]

