import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R2

-- Credit: @Oceanswave

/-!
Proves `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3.R2.H1`: proves the sharp
7-vertex lower bound for any connected graph of radius `≥ 3` with a vertex of degree `≥ 3`
(explicitly exhibiting 7 pairwise distinct vertices via `SimpleGraph.dist`), and transports the
tree to `Fin (Fintype.card W)` via `SimpleGraph.Iso.comap`.
-/

open GyarfasSumnerConjecture

private lemma card_ge_seven_of_radius_three_deg_three
    {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (hconn : T.Connected) (hrad : ¬ ∃ c : W, ∀ w : W, T.dist c w ≤ 2)
    (w₀ : W) (hdeg : 3 ≤ T.degree w₀) : 7 ≤ Fintype.card W := by
  have hx_ex : ∃ x : W, 3 ≤ T.dist w₀ x := by
    by_contra hno
    apply hrad
    refine ⟨w₀, fun w => ?_⟩
    by_contra hgt
    exact hno ⟨w, by omega⟩
  obtain ⟨x, hx_dist⟩ := hx_ex
  obtain ⟨p, hp_len⟩ := SimpleGraph.exists_walk_of_dist_ne_zero (by omega : T.dist w₀ x ≠ 0)
  cases p with
  | nil => rw [T.dist_self] at hx_dist; omega
  | @cons _ v₁ _ h01 p₁ =>
    cases p₁ with
    | nil => simp at hp_len; omega
    | @cons _ v₂ _ h12 p₂ =>
      cases p₂ with
      | nil => simp at hp_len; omega
      | @cons _ v₃ _ h23 p₃ =>
        simp only [SimpleGraph.Walk.length_cons] at hp_len
        have hd0 : T.dist w₀ w₀ = 0 := T.dist_self
        have hd1 : T.dist w₀ v₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h01
        have hd2 : T.dist w₀ v₂ = 2 := by
          have hle : T.dist w₀ v₂ ≤ 2 :=
            T.dist_le (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil))
          have hge : 2 ≤ T.dist w₀ v₂ := by
            by_contra hlt
            obtain ⟨q, hq_len⟩ := (hconn w₀ v₂).exists_walk_length_eq_dist
            have hw := T.dist_le (q.append (SimpleGraph.Walk.cons h23 p₃))
            simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons] at hw
            omega
          omega
        have hd3 : T.dist w₀ v₃ = 3 := by
          have hle : T.dist w₀ v₃ ≤ 3 :=
            T.dist_le (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12
              (SimpleGraph.Walk.cons h23 .nil)))
          have hge : 3 ≤ T.dist w₀ v₃ := by
            by_contra hlt
            obtain ⟨q, hq_len⟩ := (hconn w₀ v₃).exists_walk_length_eq_dist
            have hw := T.dist_le (q.append p₃)
            simp only [SimpleGraph.Walk.length_append] at hw
            omega
          omega
        have hv1_nb : v₁ ∈ T.neighborFinset w₀ := (T.mem_neighborFinset w₀ v₁).mpr h01
        have herase_card : 2 ≤ ((T.neighborFinset w₀).erase v₁).card := by
          rw [Finset.card_erase_of_mem hv1_nb, T.card_neighborFinset_eq_degree]
          omega
        obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq herase_card
        obtain ⟨u₂, u₃, hu23, hU_eq⟩ := Finset.card_eq_two.mp hU_card
        have hu2_er : u₂ ∈ (T.neighborFinset w₀).erase v₁ := hU_sub (by rw [hU_eq]; simp)
        have hu3_er : u₃ ∈ (T.neighborFinset w₀).erase v₁ := hU_sub (by rw [hU_eq]; simp)
        have hu2_ne_v1 : u₂ ≠ v₁ := (Finset.mem_erase.mp hu2_er).1
        have hu3_ne_v1 : u₃ ≠ v₁ := (Finset.mem_erase.mp hu3_er).1
        have hu2_adj : T.Adj w₀ u₂ :=
          (T.mem_neighborFinset w₀ u₂).mp (Finset.mem_erase.mp hu2_er).2
        have hu3_adj : T.Adj w₀ u₃ :=
          (T.mem_neighborFinset w₀ u₃).mp (Finset.mem_erase.mp hu3_er).2
        have hdu2 : T.dist w₀ u₂ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hu2_adj
        have hdu3 : T.dist w₀ u₃ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hu3_adj
        have hy_ex : ∃ y : W, ¬ T.dist v₁ y ≤ 2 := by
          by_contra hno
          apply hrad
          refine ⟨v₁, fun w => ?_⟩
          by_contra hgt
          exact hno ⟨w, hgt⟩
        obtain ⟨y, hy_far⟩ := hy_ex
        have hv1_w0 : T.dist v₁ w₀ ≤ 2 := by
          have := SimpleGraph.dist_eq_one_iff_adj.mpr h01.symm; omega
        have hv1_v1 : T.dist v₁ v₁ ≤ 2 := by rw [T.dist_self]; omega
        have hv1_v2 : T.dist v₁ v₂ ≤ 2 := by
          have := SimpleGraph.dist_eq_one_iff_adj.mpr h12; omega
        have hv1_v3 : T.dist v₁ v₃ ≤ 2 :=
          T.dist_le (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23 .nil))
        have hv1_u2 : T.dist v₁ u₂ ≤ 2 :=
          T.dist_le (SimpleGraph.Walk.cons h01.symm (SimpleGraph.Walk.cons hu2_adj .nil))
        have hv1_u3 : T.dist v₁ u₃ ≤ 2 :=
          T.dist_le (SimpleGraph.Walk.cons h01.symm (SimpleGraph.Walk.cons hu3_adj .nil))
        let S : Finset W := {y, w₀, v₁, v₂, v₃, u₂, u₃}
        have hS_card : S.card = 7 := by
          have hne_y : y ∉ ({w₀, v₁, v₂, v₃, u₂, u₃} : Finset W) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> contradiction
          have hne_w0 : w₀ ∉ ({v₁, v₂, v₃, u₂, u₃} : Finset W) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h | h | h | h)
            · rw [← h] at hd1; omega
            · rw [← h] at hd2; omega
            · rw [← h] at hd3; omega
            · rw [← h] at hdu2; omega
            · rw [← h] at hdu3; omega
          have hne_v1 : v₁ ∉ ({v₂, v₃, u₂, u₃} : Finset W) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h | h | h)
            · rw [h] at hd1; omega
            · rw [h] at hd1; omega
            · exact hu2_ne_v1 h.symm
            · exact hu3_ne_v1 h.symm
          have hne_v2 : v₂ ∉ ({v₃, u₂, u₃} : Finset W) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h | h) <;> (rw [h] at hd2; omega)
          have hne_v3 : v₃ ∉ ({u₂, u₃} : Finset W) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h) <;> (rw [h] at hd3; omega)
          have hne_u2 : u₂ ∉ ({u₃} : Finset W) := by
            simp only [Finset.mem_singleton]
            exact hu23
          simp only [S]
          rw [Finset.card_insert_of_notMem hne_y,
            Finset.card_insert_of_notMem hne_w0,
            Finset.card_insert_of_notMem hne_v1,
            Finset.card_insert_of_notMem hne_v2,
            Finset.card_insert_of_notMem hne_v3,
            Finset.card_insert_of_notMem hne_u2,
            Finset.card_singleton]
        have hle := Finset.card_le_univ S
        omega

private lemma iso_dist_eq {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (i : G ≃g H) (u v : V) :
    G.dist u v = H.dist (i u) (i v) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (hH (i u) (i v)).exists_walk_length_eq_dist
    have hle := G.dist_le ((p.map i.symm.toHom).copy (i.symm_apply_apply u) (i.symm_apply_apply v))
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hp] at hle
    exact hle
  · obtain ⟨p, hp⟩ := (hG u v).exists_walk_length_eq_dist
    have hle := H.dist_le (p.map i.toHom)
    rw [SimpleGraph.Walk.length_map, hp] at hle
    exact hle

theorem OMA.solution :
    OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R2.H1 := by
  intro h2 W _ _ T _ hT hrad ⟨w₀, hdeg⟩
  have hcard7 : 7 ≤ Fintype.card W :=
    card_ge_seven_of_radius_three_deg_three T hT.connected hrad w₀ hdeg
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let T' : SimpleGraph (Fin (Fintype.card W)) := T.comap e.symm
  let iso : T' ≃g T := SimpleGraph.Iso.comap e.symm T
  have hT' : T'.IsTree := iso.isTree_iff.mpr hT
  have hrad' : ¬ ∃ c : Fin (Fintype.card W), ∀ w : Fin (Fintype.card W), T'.dist c w ≤ 2 := by
    rintro ⟨c, hc⟩
    apply hrad
    refine ⟨iso c, fun w => ?_⟩
    have hstep := hc (iso.symm w)
    rw [iso_dist_eq hT'.connected hT.connected iso c (iso.symm w), iso.apply_symm_apply] at hstep
    exact hstep
  have hdeg' : ∃ w : Fin (Fintype.card W), 3 ≤ T'.degree w := by
    refine ⟨iso.symm w₀, ?_⟩
    have hnb_eq : (T'.neighborFinset (iso.symm w₀)).map ⟨iso, iso.injective⟩ =
        T.neighborFinset w₀ := by
      ext v
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hadj := iso.map_rel_iff.mpr hu
        rwa [iso.apply_symm_apply] at hadj
      · intro hv
        refine ⟨iso.symm v, ?_, iso.apply_symm_apply v⟩
        exact iso.map_rel_iff.mp (by rwa [iso.apply_symm_apply, iso.apply_symm_apply])
    have hcard_eq : T'.degree (iso.symm w₀) = T.degree w₀ := by
      rw [← T'.card_neighborFinset_eq_degree, ← T.card_neighborFinset_eq_degree,
        ← hnb_eq, Finset.card_map]
    omega
  obtain ⟨f, hf⟩ := h2 (Fintype.card W) hcard7 T' hT' hrad' hdeg'
  refine ⟨f, fun {V} _ _ G _ hfree => hf G fun hT'G => ?_⟩
  exact hfree (SimpleGraph.IsIndContained.trans ⟨iso.symm.toEmbedding⟩ hT'G)
