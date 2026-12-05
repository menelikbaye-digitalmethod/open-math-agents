import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R2
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3.H3.R2.H1
(non-vertical four-class high-degree core extraction by vertical-line removal and iterative peeling).
-/

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma four_card_filter {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (V.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((V.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ V := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma eq_affineSpan_of_mem_four {V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    L = affineSpan ℝ {p, q} := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq).symm

private lemma mem_vertical_line {p q r : ℝ²} (hpq : p ≠ q) (hpq0 : p 0 = q 0) (hr0 : r 0 = p 0) :
    r ∈ affineSpan ℝ {p, q} := by
  have hpq1 : p 1 ≠ q 1 := by
    intro h1
    apply hpq
    ext i
    fin_cases i
    · exact hpq0
    · exact h1
  let t : ℝ := (r 1 - p 1) / (q 1 - p 1)
  have hmem : AffineMap.lineMap p q t ∈ affineSpan ℝ {p, q} :=
    AffineMap.lineMap_mem_affineSpan_pair t p q
  have heq : AffineMap.lineMap p q t = r := by
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i
    · change (1 - t) * p 0 + t * q 0 = r 0
      rw [← hpq0, hr0]
      ring
    · change (1 - t) * p 1 + t * q 1 = r 1
      dsimp only [t]
      have hne : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr hpq1.symm
      field_simp [hne]
      ring
  rwa [heq] at hmem

private lemma card_vertical_le (V : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²))
    (hG4 : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ V.card := by
  let Gv := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let f : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0 then (Classical.choose h) 0 else 0
  have hle : Gv.card ≤ (V.image (fun p : ℝ² => p 0)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro L hL
      have hcond := (Finset.mem_filter.mp hL).2
      simp only [f, dif_pos hcond, Finset.mem_coe, Finset.mem_image]
      exact ⟨Classical.choose hcond, (Classical.choose_spec hcond).1, rfl⟩
    · intro L1 hL1 L2 hL2 hfeq
      have h1G := (Finset.mem_filter.mp hL1).1
      have h2G := (Finset.mem_filter.mp hL2).1
      have h1 := (Finset.mem_filter.mp hL1).2
      have h2 := (Finset.mem_filter.mp hL2).2
      simp only [f, dif_pos h1, dif_pos h2] at hfeq
      set p1 := Classical.choose h1
      obtain ⟨_, q1, _, hp1L1, hq1L1, hp1q1, hp1q10⟩ := Classical.choose_spec h1
      set p2 := Classical.choose h2
      obtain ⟨_, q2, _, hp2L2, hq2L2, hp2q2, hp2q20⟩ := Classical.choose_spec h2
      have hL1eq : L1 = affineSpan ℝ {p1, q1} :=
        eq_affineSpan_of_mem_four (hG4 L1 h1G) hp1L1 hq1L1 hp1q1
      have hL2eq : L2 = affineSpan ℝ {p2, q2} :=
        eq_affineSpan_of_mem_four (hG4 L2 h2G) hp2L2 hq2L2 hp2q2
      have hp2L1 : p2 ∈ L1 := by
        rw [hL1eq]
        exact mem_vertical_line hp1q1 hp1q10 hfeq.symm
      have hq2L1 : q2 ∈ L1 := by
        rw [hL1eq]
        exact mem_vertical_line hp1q1 hp1q10 (by linarith)
      have hL1eq2 : L1 = affineSpan ℝ {p2, q2} :=
        eq_affineSpan_of_mem_four (hG4 L1 h1G) hp2L1 hq2L1 hp2q2
      rw [hL1eq2, ← hL2eq]
  exact hle.trans Finset.card_image_le

private lemma card_pencil_le (V : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²))
    (hG4 : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) (p : ℝ²) :
    (G.filter (fun L => p ∈ L)).card ≤ V.card := by
  let Gp := G.filter (fun L => p ∈ L)
  have hex : ∀ L ∈ Gp, ∃ q ∈ V, q ∈ L ∧ q ≠ p := by
    intro L hL
    have h4 := four_card_filter (hG4 L (Finset.mem_filter.mp hL).1)
    have hsub : (V.filter (fun q => q ∈ L)).erase p ⊆ V.filter (fun q => q ∈ L ∧ q ≠ p) := by
      intro q hq
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
      obtain ⟨hqV, hqL⟩ := Finset.mem_filter.mp hmem
      exact Finset.mem_filter.mpr ⟨hqV, hqL, hne⟩
    have hcard : 3 ≤ ((V.filter (fun q => q ∈ L)).erase p).card := by
      have h1 := Finset.pred_card_le_card_erase (s := V.filter (fun q => q ∈ L)) (a := p)
      omega
    have hpos : 0 < (V.filter (fun q => q ∈ L ∧ q ≠ p)).card :=
      lt_of_lt_of_le (by omega) (hcard.trans (Finset.card_le_card hsub))
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    obtain ⟨hqV, hqL, hqp⟩ := Finset.mem_filter.mp hq
    exact ⟨q, hqV, hqL, hqp⟩
  let g : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : ∃ q ∈ V, q ∈ L ∧ q ≠ p then Classical.choose h else p
  apply Finset.card_le_card_of_injOn g
  · intro L hL
    have h := hex L hL
    simp only [g, dif_pos h, Finset.mem_coe]
    exact (Classical.choose_spec h).1
  · intro L1 hL1 L2 hL2 hgeq
    have h1 := hex L1 hL1
    have h2 := hex L2 hL2
    simp only [g, dif_pos h1, dif_pos h2] at hgeq
    set q := Classical.choose h1
    have hq1 := Classical.choose_spec h1
    have hq2 := Classical.choose_spec h2
    have hp1 : p ∈ L1 := (Finset.mem_filter.mp hL1).2
    have hp2 : p ∈ L2 := (Finset.mem_filter.mp hL2).2
    have hqL1 : q ∈ L1 := hq1.2.1
    have hqL2 : q ∈ L2 := by rw [hgeq]; exact hq2.2.1
    have hqp : p ≠ q := hq1.2.2.symm
    have e1 := eq_affineSpan_of_mem_four (hG4 L1 (Finset.mem_filter.mp hL1).1) hp1 hqL1 hqp
    have e2 := eq_affineSpan_of_mem_four (hG4 L2 (Finset.mem_filter.mp hL2).1) hp2 hqL2 hqp
    rw [e1, ← e2]

private lemma peel_step {U : Fin 4 → Finset ℝ²}
    {G_nv : Finset (AffineSubspace ℝ ℝ²)} {thresh : ℝ}
    (k : ℕ) :
    ∀ (U' : Fin 4 → Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
      (∑ i : Fin 4, (U' i).card = k) →
      (∀ i, U' i ⊆ U i) →
      G' ⊆ G_nv →
      (∀ L ∈ G', ∀ i, ∃ p ∈ U' i, p ∈ L) →
      ((G_nv.card : ℝ) - (G'.card : ℝ) ≤
        thresh * ((∑ i : Fin 4, (U i \ U' i).card : ℕ) : ℝ)) →
      ∃ (U'' : Fin 4 → Finset ℝ²) (G'' : Finset (AffineSubspace ℝ ℝ²)),
        (∀ i, U'' i ⊆ U i) ∧ G'' ⊆ G_nv ∧
        (∀ L ∈ G'', ∀ i, ∃ p ∈ U'' i, p ∈ L) ∧
        ((G_nv.card : ℝ) - (G''.card : ℝ) ≤
          thresh * ((∑ i : Fin 4, (U i \ U'' i).card : ℕ) : ℝ)) ∧
        (∀ i, ∀ p ∈ U'' i, thresh ≤ ((G''.filter (fun L => p ∈ L)).card : ℝ)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U' G' hk hU'sub hG'sub hhit hloss
    by_cases hlow : ∃ i : Fin 4, ∃ p ∈ U' i, ((G'.filter (fun L => p ∈ L)).card : ℝ) < thresh
    · obtain ⟨i0, p0, hp0, hdeg⟩ := hlow
      let U'' : Fin 4 → Finset ℝ² := fun i => if i = i0 then (U' i).erase p0 else U' i
      let G'' : Finset (AffineSubspace ℝ ℝ²) := G'.filter (fun L => p0 ∉ L)
      have hU''sub : ∀ i, U'' i ⊆ U i := by
        intro i
        dsimp only [U'']
        split_ifs
        · exact (Finset.erase_subset p0 (U' i)).trans (hU'sub i)
        · exact hU'sub i
      have hG''sub : G'' ⊆ G_nv := (Finset.filter_subset _ _).trans hG'sub
      have hhit'' : ∀ L ∈ G'', ∀ i, ∃ p ∈ U'' i, p ∈ L := by
        intro L hL i
        obtain ⟨hLG', hp0notL⟩ := Finset.mem_filter.mp hL
        obtain ⟨p, hpU', hpL⟩ := hhit L hLG' i
        refine ⟨p, ?_, hpL⟩
        dsimp only [U'']
        split_ifs
        · exact Finset.mem_erase.mpr ⟨fun heq => hp0notL (heq ▸ hpL), hpU'⟩
        · exact hpU'
      have hcard_dec : ∑ i : Fin 4, (U'' i).card < k := by
        have hsum_eq :
            (∑ i : Fin 4, (U'' i).card) + 1 = ∑ i : Fin 4, (U' i).card := by
          have h1 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin 4)))
            (f := fun i => (U'' i).card) (a := i0) (Finset.mem_univ i0)
          have h2 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin 4)))
            (f := fun i => (U' i).card) (a := i0) (Finset.mem_univ i0)
          have hrest :
              ∑ i ∈ Finset.univ.erase i0, (U'' i).card =
              ∑ i ∈ Finset.univ.erase i0, (U' i).card := by
            apply Finset.sum_congr rfl
            intro i hi
            have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
            simp [U'', hne]
          have hi0 : (U'' i0).card + 1 = (U' i0).card := by
            simp only [U'', ↓reduceIte]
            exact Finset.card_erase_add_one hp0
          omega
        omega
      have hrem_inc :
          ∑ i : Fin 4, (U i \ U'' i).card = (∑ i : Fin 4, (U i \ U' i).card) + 1 := by
        have h1 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin 4)))
          (f := fun i => (U i \ U'' i).card) (a := i0) (Finset.mem_univ i0)
        have h2 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin 4)))
          (f := fun i => (U i \ U' i).card) (a := i0) (Finset.mem_univ i0)
        have hrest :
            ∑ i ∈ Finset.univ.erase i0, (U i \ U'' i).card =
            ∑ i ∈ Finset.univ.erase i0, (U i \ U' i).card := by
          apply Finset.sum_congr rfl
          intro i hi
          have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
          simp [U'', hne]
        have hi0 : (U i0 \ U'' i0).card = (U i0 \ U' i0).card + 1 := by
          have hset : U i0 \ U'' i0 = insert p0 (U i0 \ U' i0) := by
            ext x
            simp only [U'', ↓reduceIte, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxU, hxnot⟩
              by_cases hxp : x = p0
              · exact Or.inl hxp
              · exact Or.inr ⟨hxU, fun hxU' => hxnot ⟨hxp, hxU'⟩⟩
            · rintro (rfl | ⟨hxU, hxnot⟩)
              · exact ⟨hU'sub i0 hp0, fun h => h.1 rfl⟩
              · exact ⟨hxU, fun h => hxnot h.2⟩
          rw [hset, Finset.card_insert_of_notMem]
          simp [hp0]
        omega
      have hGsplit :
          (G'.filter (fun L => p0 ∈ L)).card + G''.card = G'.card :=
        Finset.card_filter_add_card_filter_not (s := G') (p := fun L => p0 ∈ L)
      have hloss'' :
          (G_nv.card : ℝ) - (G''.card : ℝ) ≤
            thresh * ((∑ i : Fin 4, (U i \ U'' i).card : ℕ) : ℝ) := by
        rw [hrem_inc, Nat.cast_add, Nat.cast_one]
        have hGsplitR : ((G'.filter (fun L => p0 ∈ L)).card : ℝ) + (G''.card : ℝ) = (G'.card : ℝ) := by
          exact_mod_cast hGsplit
        linarith
      exact ih (∑ i : Fin 4, (U'' i).card) hcard_dec U'' G'' rfl hU''sub hG''sub hhit'' hloss''
    · push Not at hlow
      exact ⟨U', G', hU'sub, hG'sub, hhit, hloss, hlow⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R2.H1 := by
  intro ε hε
  refine ⟨Nat.ceil (4 / ε) + 1, ?_⟩
  intro V U hVN hUV hUdisj G hG hGcard
  have hVbig : 4 / ε < (V.card : ℝ) := by
    have h1 : (Nat.ceil (4 / ε) : ℝ) + 1 ≤ (V.card : ℝ) := by exact_mod_cast hVN
    have h2 : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil (4 / ε)
    linarith
  have hVpos : (0 : ℝ) < (V.card : ℝ) := lt_trans (by positivity) hVbig
  have hV_le_eps : (V.card : ℝ) ≤ (ε / 4) * (V.card : ℝ) ^ 2 := by
    have h4 : 4 < (V.card : ℝ) * ε := (div_lt_iff₀ hε).mp hVbig
    nlinarith
  have hG4 : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL => (hG L hL).1
  let Pvert : AffineSubspace ℝ ℝ² → Prop :=
    fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
  let G_v := G.filter Pvert
  let G_nv := G.filter (fun L => ¬ Pvert L)
  have hGsplit : G_v.card + G_nv.card = G.card :=
    Finset.card_filter_add_card_filter_not (s := G) (p := Pvert)
  have hGv_le : G_v.card ≤ V.card := card_vertical_le V G hG4
  have hGnv_card : (3 * ε / 4) * (V.card : ℝ) ^ 2 ≤ (G_nv.card : ℝ) := by
    have hsplitR : (G_v.card : ℝ) + (G_nv.card : ℝ) = (G.card : ℝ) := by exact_mod_cast hGsplit
    have hGvR : (G_v.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hGv_le
    linarith
  have hhit0 : ∀ L ∈ G_nv, ∀ i, ∃ p ∈ U i, p ∈ L := fun L hL =>
    (hG L (Finset.mem_filter.mp hL).1).2
  have hloss0 :
      (G_nv.card : ℝ) - (G_nv.card : ℝ) ≤
        ((ε / 4) * (V.card : ℝ)) * ((∑ i : Fin 4, (U i \ U i).card : ℕ) : ℝ) := by
    simp
  obtain ⟨U', G', hU'sub, hG'sub_nv, hG'hit, hG'loss, hdeg⟩ :=
    peel_step (U := U) (G_nv := G_nv) (thresh := (ε / 4) * (V.card : ℝ))
      (∑ i : Fin 4, (U i).card) U G_nv rfl (fun _ => Subset.rfl) Subset.rfl hhit0 hloss0
  have hG'sub : G' ⊆ G := hG'sub_nv.trans (Finset.filter_subset _ _)
  have hsum_le_V : ∑ i : Fin 4, (U i \ U' i).card ≤ V.card := by
    have h1 : ∑ i : Fin 4, (U i \ U' i).card ≤ ∑ i : Fin 4, (U i).card :=
      Finset.sum_le_sum (fun i _ => Finset.card_le_card Finset.sdiff_subset)
    have h2 : ∑ i : Fin 4, (U i).card = ((Finset.univ : Finset (Fin 4)).biUnion U).card := by
      symm
      apply Finset.card_biUnion
      intro i _ j _ hij
      exact hUdisj i j hij
    have h3 : ((Finset.univ : Finset (Fin 4)).biUnion U).card ≤ V.card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hp
      exact hUV i hpi
    omega
  have hG'card : (ε / 4) * (V.card : ℝ) ^ 2 ≤ (G'.card : ℝ) := by
    have hsumR : ((∑ i : Fin 4, (U i \ U' i).card : ℕ) : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast hsum_le_V
    have hthresh_nn : 0 ≤ (ε / 4) * (V.card : ℝ) := by positivity
    have hbound :
        ((ε / 4) * (V.card : ℝ)) * ((∑ i : Fin 4, (U i \ U' i).card : ℕ) : ℝ) ≤
          (ε / 4) * (V.card : ℝ) ^ 2 := by
      nlinarith
    linarith
  have hU'card : ∀ i, (ε / 4) * (V.card : ℝ) ≤ ((U' i).card : ℝ) := by
    intro i
    have hcover : G' ⊆ (U' i).biUnion (fun p => G'.filter (fun L => p ∈ L)) := by
      intro L hL
      obtain ⟨p, hpU', hpL⟩ := hG'hit L hL i
      exact Finset.mem_biUnion.mpr ⟨p, hpU', Finset.mem_filter.mpr ⟨hL, hpL⟩⟩
    have hcount : G'.card ≤ (U' i).card * V.card := by
      calc G'.card
          ≤ ((U' i).biUnion (fun p => G'.filter (fun L => p ∈ L))).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ p ∈ U' i, (G'.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ U' i, V.card := by
            apply Finset.sum_le_sum
            intro p _
            exact card_pencil_le V G' (fun L hL => hG4 L (hG'sub hL)) p
        _ = (U' i).card * V.card := by simp
    have hcountR : (G'.card : ℝ) ≤ ((U' i).card : ℝ) * (V.card : ℝ) := by
      exact_mod_cast hcount
    nlinarith
  have hnonv : ∀ L ∈ G', ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 := by
    intro L hL p hp q hq hpL hqL hpq h0
    exact (Finset.mem_filter.mp (hG'sub_nv hL)).2 ⟨p, hp, q, hq, hpL, hqL, hpq, h0⟩
  exact ⟨U', G', hU'sub, hG'sub, hG'card, hU'card, hG'hit, hnonv, hdeg⟩
