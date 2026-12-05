import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R2

-- Step Erdos101.erdos_101.R5.H2.R5.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R5.H2.R2
-- Credit: @tarnhold

open EuclideanGeometry
open scoped Classical

private lemma greedy_packing {α : Type} (B : Finset α) (star : α → Finset α)
    (hsize : ∀ p ∈ B, (star p).card ≤ 7)
    (hdeg : ∀ z, (B.filter (fun q => z ∈ star q)).card ≤ 9)
    (hself : ∀ p ∈ B, p ∈ star p) :
    ∀ n : ℕ, ∀ W : Finset α, W ⊆ B → W.card = n →
      ∃ S ⊆ W, W.card ≤ 63 * S.card ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (star p) (star q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hWB hWcard
    by_cases hWne : W.Nonempty
    · obtain ⟨p0, hp0W⟩ := hWne
      let Conf : Finset α := W.filter (fun q => ¬ Disjoint (star p0) (star q))
      have hp0Conf : p0 ∈ Conf := by
        refine Finset.mem_filter.mpr ⟨hp0W, ?_⟩
        rw [Finset.not_disjoint_iff]
        exact ⟨p0, hself p0 (hWB hp0W), hself p0 (hWB hp0W)⟩
      have hConf_sub : Conf ⊆ (star p0).biUnion (fun z => B.filter (fun q => z ∈ star q)) := by
        intro q hq
        obtain ⟨hqW, hnd⟩ := Finset.mem_filter.mp hq
        obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.mem_biUnion.mpr ⟨z, hz1, Finset.mem_filter.mpr ⟨hWB hqW, hz2⟩⟩
      have hConf_card : Conf.card ≤ 63 := by
        calc
          Conf.card ≤ ((star p0).biUnion (fun z => B.filter (fun q => z ∈ star q))).card :=
            Finset.card_le_card hConf_sub
          _ ≤ ∑ z ∈ star p0, (B.filter (fun q => z ∈ star q)).card := Finset.card_biUnion_le
          _ ≤ ∑ _z ∈ star p0, 9 := Finset.sum_le_sum fun z _ => hdeg z
          _ = (star p0).card * 9 := by simp
          _ ≤ 7 * 9 := Nat.mul_le_mul_right 9 (hsize p0 (hWB hp0W))
          _ = 63 := by decide
      let W' : Finset α := W \ Conf
      have hW'sub : W' ⊆ W := Finset.sdiff_subset
      have hW'lt : W'.card < n := by
        rw [← hWcard]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hW'sub, ?_⟩
        intro heq
        have : p0 ∈ W' := heq ▸ hp0W
        exact (Finset.mem_sdiff.mp this).2 hp0Conf
      obtain ⟨S', hS'W', hS'card, hS'disj⟩ := ih W'.card hW'lt W' (hW'sub.trans hWB) rfl
      have hp0notS' : p0 ∉ S' := fun h => (Finset.mem_sdiff.mp (hS'W' h)).2 hp0Conf
      refine ⟨insert p0 S', Finset.insert_subset hp0W (hS'W'.trans hW'sub), ?_, ?_⟩
      · have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W : Conf ⊆ W)
        change W'.card + Conf.card = W.card at hsplit
        rw [Finset.card_insert_of_notMem hp0notS']
        omega
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hpS'
        · rcases Finset.mem_insert.mp hq with rfl | hqS'
          · exact (hpq rfl).elim
          · have hqW' := Finset.mem_sdiff.mp (hS'W' hqS')
            by_contra hnd
            exact hqW'.2 (Finset.mem_filter.mpr ⟨hqW'.1, hnd⟩)
        · rcases Finset.mem_insert.mp hq with rfl | hqS'
          · have hpW' := Finset.mem_sdiff.mp (hS'W' hpS')
            by_contra hnd
            exact hpW'.2 (Finset.mem_filter.mpr ⟨hpW'.1, fun hd => hnd hd.symm⟩)
          · exact hS'disj p hpS' q hqS' hpq
    · rw [Finset.not_nonempty_iff_eq_empty] at hWne
      subst hWne
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

private lemma four_card_of_lines {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (V.filter (fun x => x ∈ L)).card = 4 := by
  have heq : ((V.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (V : Set ℝ²) := by
    ext x; simp [and_comm]
  have h := hL.2
  rw [← heq, Set.ncard_coe_finset] at h
  exact h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R2.H1 := by
  intro V B u v w hBV huV hvV hwV hnc hB
  let foci : Fin 3 → ℝ² := ![u, v, w]
  have hfociV : ∀ i : Fin 3, foci i ∈ V := by
    intro i; fin_cases i <;> assumption
  have hfoci_ne : ∀ i j : Fin 3, i ≠ j → foci i ≠ foci j := by
    have huv : u ≠ v := fun h => hnc (by
      have heq : ({u, v, w} : Set ℝ²) = {v, w} := by ext x; simp [h]
      rw [heq]; exact collinear_pair ℝ v w)
    have huw : u ≠ w := fun h => hnc (by
      have heq : ({u, v, w} : Set ℝ²) = {v, w} := by ext x; simp [h]
      rw [heq]; exact collinear_pair ℝ v w)
    have hvw : v ≠ w := fun h => hnc (by
      have heq : ({u, v, w} : Set ℝ²) = {u, w} := by ext x; simp [h]
      rw [heq]; exact collinear_pair ℝ u w)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [foci] at hij ⊢
    · exact huv
    · exact huw
    · exact huv.symm
    · exact hvw
    · exact huw.symm
    · exact hvw.symm
  have hp_not_focus : ∀ p ∈ B, ∀ i : Fin 3, p ≠ foci i := by
    intro p hp i heq
    have h := hB p hp
    fin_cases i
    · exact h.1 (heq ▸ left_mem_affineSpan_pair ℝ u v)
    · exact h.1 (heq ▸ right_mem_affineSpan_pair ℝ u v)
    · exact h.2.1 (heq ▸ right_mem_affineSpan_pair ℝ v w)
  have hray_four : ∀ p ∈ B, ∀ i : Fin 3,
      line[ℝ, foci i, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    intro p hp i
    have h := hB p hp
    fin_cases i
    · exact h.2.2.2.1
    · exact h.2.2.2.2.1
    · exact h.2.2.2.2.2
  have hray_avoids_other_focus : ∀ p ∈ B, ∀ i j : Fin 3, i ≠ j → foci j ∉ line[ℝ, foci i, p] := by
    intro p hp i j hij hmem
    have h1 : line[ℝ, foci i, foci j] = line[ℝ, foci i, p] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hmem (hfoci_ne i j hij)
    have hp_on : p ∈ line[ℝ, foci i, foci j] := h1 ▸ right_mem_affineSpan_pair ℝ _ _
    have h := hB p hp
    fin_cases i <;> fin_cases j <;> simp [foci] at hij hp_on ⊢
    · exact h.1 hp_on
    · rw [Set.pair_comm] at hp_on; exact h.2.2.1 hp_on
    · rw [Set.pair_comm] at hp_on; exact h.1 hp_on
    · exact h.2.1 hp_on
    · exact h.2.2.1 hp_on
    · rw [Set.pair_comm] at hp_on; exact h.2.1 hp_on
  have hray_inter : ∀ p ∈ B, ∀ i j : Fin 3, i ≠ j →
      ∀ x, x ∈ line[ℝ, foci i, p] → x ∈ line[ℝ, foci j, p] → x = p := by
    intro p hp i j hij x hxi hxj
    by_contra hxp
    have h1 : line[ℝ, x, p] = line[ℝ, foci i, p] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hxi (right_mem_affineSpan_pair ℝ _ _) hxp
    have h2 : line[ℝ, x, p] = line[ℝ, foci j, p] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hxj (right_mem_affineSpan_pair ℝ _ _) hxp
    have hfj : foci j ∈ line[ℝ, foci i, p] := by
      rw [← h1, h2]
      exact left_mem_affineSpan_pair ℝ _ _
    exact hray_avoids_other_focus p hp i j hij hfj
  let comp : ℝ² → Fin 3 → Finset ℝ² := fun p i =>
    (V.filter (fun x => x ∈ line[ℝ, foci i, p])) \ {foci i, p}
  have hcomp_card : ∀ p ∈ B, ∀ i : Fin 3, (comp p i).card = 2 := by
    intro p hp i
    have h4 := four_card_of_lines (hray_four p hp i)
    have hsub : ({foci i, p} : Finset ℝ²) ⊆ V.filter (fun x => x ∈ line[ℝ, foci i, p]) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨hfociV i, left_mem_affineSpan_pair ℝ _ _⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_filter.mpr ⟨hBV hp, right_mem_affineSpan_pair ℝ _ _⟩
    have h2 : ({foci i, p} : Finset ℝ²).card = 2 := Finset.card_pair (Ne.symm (hp_not_focus p hp i))
    have hdiff := Finset.card_sdiff_add_card_eq_card hsub
    change (comp p i).card + ({foci i, p} : Finset ℝ²).card =
      (V.filter (fun x => x ∈ line[ℝ, foci i, p])).card at hdiff
    omega
  let star : ℝ² → Finset ℝ² := fun p =>
    insert p (Finset.univ.biUnion (fun i : Fin 3 => comp p i))
  have hstar_card : ∀ p ∈ B, (star p).card ≤ 7 := by
    intro p hp
    have hbi : (Finset.univ.biUnion (fun i : Fin 3 => comp p i)).card ≤ 6 := by
      calc
        (Finset.univ.biUnion (fun i : Fin 3 => comp p i)).card
            ≤ ∑ i : Fin 3, (comp p i).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin 3, 2 := Finset.sum_congr rfl fun i _ => hcomp_card p hp i
        _ = 6 := by simp
    exact (Finset.card_insert_le _ _).trans (by omega)
  have hstar_deg : ∀ z, (B.filter (fun q => z ∈ star q)).card ≤ 9 := by
    intro z
    have hsub : B.filter (fun q => z ∈ star q) ⊆
        Finset.univ.biUnion (fun i : Fin 3 => B.filter (fun q => z ∈ line[ℝ, foci i, q])) := by
      intro q hq
      obtain ⟨hqB, hzstar⟩ := Finset.mem_filter.mp hq
      rcases Finset.mem_insert.mp hzstar with rfl | hzbi
      · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hqB, right_mem_affineSpan_pair ℝ _ _⟩⟩
      · obtain ⟨i, _, hzc⟩ := Finset.mem_biUnion.mp hzbi
        have hzL : z ∈ line[ℝ, foci i, q] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzc).1).2
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hqB, hzL⟩⟩
    by_cases hzfoc : ∃ i : Fin 3, z = foci i
    · obtain ⟨i, rfl⟩ := hzfoc
      have hempty : B.filter (fun q => foci i ∈ star q) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        obtain ⟨hqB, hmem⟩ := Finset.mem_filter.mp hq
        rcases Finset.mem_insert.mp hmem with hqeq | hbi
        · exact hp_not_focus q hqB i hqeq.symm
        · obtain ⟨j, _, hcj⟩ := Finset.mem_biUnion.mp hbi
          obtain ⟨hjL, hjnot⟩ := Finset.mem_sdiff.mp hcj
          by_cases hij : j = i
          · subst hij
            exact hjnot (Finset.mem_insert_self _ _)
          · exact hray_avoids_other_focus q hqB j i hij (Finset.mem_filter.mp hjL).2
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le 9
    · push Not at hzfoc
      calc
        (B.filter (fun q => z ∈ star q)).card
            ≤ (Finset.univ.biUnion (fun i : Fin 3 => B.filter (fun q => z ∈ line[ℝ, foci i, q]))).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ i : Fin 3, (B.filter (fun q => z ∈ line[ℝ, foci i, q])).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin 3, 3 := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hne : (B.filter (fun q => z ∈ line[ℝ, foci i, q])).Nonempty
            · obtain ⟨q0, hq0⟩ := hne
              obtain ⟨hq0B, hzq0⟩ := Finset.mem_filter.mp hq0
              have hzf : z ≠ foci i := hzfoc i
              have hsubi : B.filter (fun q => z ∈ line[ℝ, foci i, q]) ⊆
                  (V.filter (fun x => x ∈ line[ℝ, foci i, z])).erase (foci i) := by
                intro q hq
                obtain ⟨hqB, hzq⟩ := Finset.mem_filter.mp hq
                have hline : line[ℝ, foci i, z] = line[ℝ, foci i, q] :=
                  affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hzq (Ne.symm hzf)
                refine Finset.mem_erase.mpr ⟨hp_not_focus q hqB i, Finset.mem_filter.mpr ⟨hBV hqB, ?_⟩⟩
                rw [hline]
                exact right_mem_affineSpan_pair ℝ _ _
              have hline0 : line[ℝ, foci i, z] = line[ℝ, foci i, q0] :=
                affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hzq0 (Ne.symm hzf)
              have h4 : (V.filter (fun x => x ∈ line[ℝ, foci i, z])).card = 4 := by
                rw [hline0]; exact four_card_of_lines (hray_four q0 hq0B i)
              have hfmem : foci i ∈ V.filter (fun x => x ∈ line[ℝ, foci i, z]) :=
                Finset.mem_filter.mpr ⟨hfociV i, left_mem_affineSpan_pair ℝ _ _⟩
              have h3 : ((V.filter (fun x => x ∈ line[ℝ, foci i, z])).erase (foci i)).card = 3 := by
                rw [Finset.card_erase_of_mem hfmem, h4]
              exact (Finset.card_le_card hsubi).trans_eq h3
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              rw [hne, Finset.card_empty]
              exact Nat.zero_le 3
        _ = 9 := by simp
  obtain ⟨S, hSB, hScard, hSdisj⟩ :=
    greedy_packing B star hstar_card (fun z => by convert hstar_deg z) (fun p _ => Finset.mem_insert_self _ _)
      B.card B (Finset.Subset.refl _) rfl
  have hex_pair : ∀ (p : ↥S) (i : Fin 3),
      ∃ x y : ℝ², x ≠ y ∧ x ∈ comp p.val i ∧ y ∈ comp p.val i := by
    intro p i
    have h2 := hcomp_card p.val (hSB p.property) i
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (comp p.val i).card)
    exact ⟨x, y, hxy, hx, hy⟩
  let eFun : (↥S × Option (Fin 3 × Bool)) → ℝ² := fun a =>
    match a.2 with
    | none => a.1.val
    | some (i, false) => Classical.choose (hex_pair a.1 i)
    | some (i, true) => Classical.choose (Classical.choose_spec (hex_pair a.1 i))
  have he_mem_comp : ∀ (p : ↥S) (i : Fin 3) (b : Bool), eFun (p, some (i, b)) ∈ comp p.val i := by
    intro p i b
    cases b
    · exact (Classical.choose_spec (Classical.choose_spec (hex_pair p i))).2.1
    · exact (Classical.choose_spec (Classical.choose_spec (hex_pair p i))).2.2
  have he_ne_bool : ∀ (p : ↥S) (i : Fin 3), eFun (p, some (i, false)) ≠ eFun (p, some (i, true)) := by
    intro p i
    exact (Classical.choose_spec (Classical.choose_spec (hex_pair p i))).1
  have he_mem_star : ∀ a : ↥S × Option (Fin 3 × Bool), eFun a ∈ star a.1.val := by
    rintro ⟨p, opt⟩
    cases opt with
    | none => exact Finset.mem_insert_self _ _
    | some ib =>
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨ib.1, Finset.mem_univ _, he_mem_comp p ib.1 ib.2⟩)
  have he_inj : Function.Injective eFun := by
    rintro ⟨p1, o1⟩ ⟨p2, o2⟩ heq
    have hp_eq : p1 = p2 := by
      by_contra hne
      have hdisj := hSdisj p1.val p1.property p2.val p2.property (fun h => hne (Subtype.ext h))
      have h1 := he_mem_star (p1, o1)
      have h2 := he_mem_star (p2, o2)
      rw [heq] at h1
      exact Finset.disjoint_left.mp hdisj h1 h2
    subst hp_eq
    congr 1
    cases o1 with
    | none =>
      cases o2 with
      | none => rfl
      | some ib2 =>
        have hmem := he_mem_comp p1 ib2.1 ib2.2
        rw [← heq] at hmem
        exact ((Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
    | some ib1 =>
      cases o2 with
      | none =>
        have hmem := he_mem_comp p1 ib1.1 ib1.2
        rw [heq] at hmem
        exact ((Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
      | some ib2 =>
        rcases ib1 with ⟨i1, b1⟩
        rcases ib2 with ⟨i2, b2⟩
        have hi_eq : i1 = i2 := by
          by_contra hne
          have h1 := he_mem_comp p1 i1 b1
          have h2 := he_mem_comp p1 i2 b2
          have hL1 : eFun (p1, some (i1, b1)) ∈ line[ℝ, foci i1, p1.val] :=
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
          have hL2 : eFun (p1, some (i1, b1)) ∈ line[ℝ, foci i2, p1.val] := by
            rw [heq]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
          have hxp := hray_inter p1.val (hSB p1.property) i1 i2 hne _ hL1 hL2
          exact (Finset.mem_sdiff.mp h1).2 (by rw [hxp]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        subst hi_eq
        cases b1 <;> cases b2
        · rfl
        · exact (he_ne_bool p1 i1 heq).elim
        · exact (he_ne_bool p1 i1 heq.symm).elim
        · rfl
  refine ⟨S, hSB, hScard, ⟨eFun, he_inj⟩, ?_, ?_, ?_⟩
  · rintro ⟨p, opt⟩
    have hstar_val : eFun (p, opt) ∈ V ∧ ∀ j : Fin 3, eFun (p, opt) ≠ foci j := by
      cases opt with
      | none =>
        exact ⟨hBV (hSB p.property), fun j => hp_not_focus p.val (hSB p.property) j⟩
      | some ib =>
        have hmc := he_mem_comp p ib.1 ib.2
        have hV : eFun (p, some ib) ∈ V := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmc).1).1
        have hL : eFun (p, some ib) ∈ line[ℝ, foci ib.1, p.val] :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmc).1).2
        refine ⟨hV, fun j heqj => ?_⟩
        by_cases hij : ib.1 = j
        · subst hij
          exact (Finset.mem_sdiff.mp hmc).2 (by rw [heqj]; exact Finset.mem_insert_self _ _)
        · exact hray_avoids_other_focus p.val (hSB p.property) ib.1 j hij (heqj ▸ hL)
    refine ⟨hstar_val.1, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hstar_val.2 0, hstar_val.2 1, hstar_val.2 2⟩
  · intro p
    rfl
  · intro p i b
    have hmc := he_mem_comp p i b
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmc).1).2
