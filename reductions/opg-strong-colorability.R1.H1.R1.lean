import OMAReductions.R_opg_strong_colorability_R1
import Mathlib

/-!
Aharoni–Alon–Haxell strong `2Δ`-colorability for connected graphs: bounded vertex cover via Hall's theorem and `Δ = 2` vs `Δ ≥ 3`.

-- Credit: @LAPRAI

Proves `OMA.R_opg_strong_colorability_R1.H1` unconditionally for all connected graphs admitting a vertex cover
`C` of size at most `G.maxDegree` (by injecting `C` into `Fin (2 * G.maxDegree)` and completing each partition
fibre `B_x \ C` via Hall's Marriage Theorem `Finset.all_card_le_biUnion_card_iff_exists_injective'`), and splits
remaining connected graphs with minimum vertex cover `> G.maxDegree` into `G.maxDegree = 2` (`H1`,
Fleischner–Stiebitz) and `3 ≤ G.maxDegree` (`H2`).
-/

namespace OMA.R_opg_strong_colorability_R1_H1_R1

open OMA.S_opg_strong_colorability SimpleGraph

-- Credit: @LAPRAI
lemma exists_fiber_matching (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : 2 ≤ G.maxDegree)
    (C : Finset V) (hC_card : C.card ≤ G.maxDegree)
    (c₀ : C → Fin (2 * G.maxDegree)) (hc₀_inj : Function.Injective c₀)
    (B : Finset V) (hB_card : B.card ≤ 2 * G.maxDegree) :
    ∃ gx : V → Fin (2 * G.maxDegree),
      (∀ w ∈ B \ C, ∀ u ∈ B ∩ C, ∀ hu : u ∈ C, gx w ≠ c₀ ⟨u, hu⟩) ∧
      (∀ w ∈ B \ C, ∀ u : C, G.Adj u.1 w → c₀ u ≠ gx w) ∧
      (∀ w₁ ∈ B \ C, ∀ w₂ ∈ B \ C, gx w₁ = gx w₂ → w₁ = w₂) := by
  let Δ : ℕ := G.maxDegree
  let r : ℕ := 2 * Δ
  have hr_pos : 0 < r := by dsimp only [r, Δ]; omega
  let AllC : Finset (Fin r) := Finset.univ.image c₀
  have hAllC_card : AllC.card = C.card := by
    rw [Finset.card_image_of_injective _ hc₀_inj, Finset.card_univ, Fintype.card_coe]
  let FreeC : Finset (Fin r) := (Finset.univ : Finset (Fin r)) \ AllC
  have hFreeC_card : Δ ≤ FreeC.card := by
    have hdisj : Disjoint FreeC AllC :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
    have hunion : FreeC.card + AllC.card = r := by
      rw [← Finset.card_union_of_disjoint hdisj,
        Finset.sdiff_union_of_subset (Finset.subset_univ AllC),
        Finset.card_univ, Fintype.card_fin]
    dsimp only [r, Δ] at hunion ⊢
    omega
  have hFreeC_avoid : ∀ col ∈ FreeC, ∀ u : C, c₀ u ≠ col := by
    intro col hcol u heq
    exact (Finset.mem_sdiff.mp hcol).2 (heq ▸ Finset.mem_image_of_mem c₀ (Finset.mem_univ u))
  let BC : Finset V := B ∩ C
  let W : Finset V := B \ C
  have hWBC_card : W.card + BC.card = B.card := by
    have hdisj : Disjoint W BC :=
      Finset.disjoint_left.mpr fun _ hw hbc =>
        (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp hbc).2
    have hunion : W ∪ BC = B := by
      ext v
      simp only [W, BC, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      by_cases hv : v ∈ C <;> simp [hv]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let U : Finset (Fin r) := BC.attach.image (fun u => c₀ ⟨u.1, (Finset.mem_inter.mp u.2).2⟩)
  have hU_sub_AllC : U ⊆ AllC := by
    intro col hcol
    rcases Finset.mem_image.mp hcol with ⟨u, _, rfl⟩
    exact Finset.mem_image_of_mem c₀ (Finset.mem_univ _)
  have hU_card_le : U.card ≤ BC.card :=
    Finset.card_image_le.trans (by rw [Finset.card_attach])
  let A : Finset (Fin r) := (Finset.univ : Finset (Fin r)) \ U
  have hW_le_A : W.card ≤ A.card := by
    have hdisj : Disjoint A U :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 h2
    have hunion : A.card + U.card = r := by
      rw [← Finset.card_union_of_disjoint hdisj,
        Finset.sdiff_union_of_subset (Finset.subset_univ U),
        Finset.card_univ, Fintype.card_fin]
    dsimp only [r, Δ] at hunion
    omega
  have hFreeC_sub_A : FreeC ⊆ A := by
    intro col hcol
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ col, fun hU => (Finset.mem_sdiff.mp hcol).2 (hU_sub_AllC hU)⟩
  let Allow : W → Finset (Fin r) :=
    fun w => A.filter (fun col => ∀ u : C, G.Adj u.1 w.1 → c₀ u ≠ col)
  have hFreeC_sub_Allow : ∀ w : W, FreeC ⊆ Allow w := by
    intro w col hcol
    exact Finset.mem_filter.mpr
      ⟨hFreeC_sub_A hcol, fun u _ => hFreeC_avoid col hcol u⟩
  have hHall : ∀ s : Finset W, s.card ≤ (s.biUnion Allow).card := by
    intro s
    rcases (show s.card = 0 ∨ (1 ≤ s.card ∧ s.card ≤ Δ) ∨ Δ + 1 ≤ s.card by omega) with
      hs0 | ⟨hs1, hsΔ⟩ | hs_gt
    · omega
    · obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hs1
      have hsub : FreeC ⊆ s.biUnion Allow :=
        (hFreeC_sub_Allow w₀).trans (Finset.subset_biUnion_of_mem Allow hw₀)
      exact (hsΔ.trans hFreeC_card).trans (Finset.card_le_card hsub)
    · have hs_le_W : s.card ≤ W.card := by
        simpa [Fintype.card_coe] using Finset.card_le_univ s
      have hA_sub : A ⊆ s.biUnion Allow := by
        intro col hcolA
        by_contra hnot
        have hex_u : ∀ w ∈ s, ∃ u : C, G.Adj u.1 w.1 ∧ c₀ u = col := by
          intro w hws
          have hnot_w : col ∉ Allow w :=
            fun hw => hnot (Finset.mem_biUnion.mpr ⟨w, hws, hw⟩)
          have hnot_all : ¬ ∀ u : C, G.Adj u.1 w.1 → c₀ u ≠ col :=
            fun hall => hnot_w (Finset.mem_filter.mpr ⟨hcolA, hall⟩)
          push Not at hnot_all
          exact hnot_all
        obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
        obtain ⟨u₁, _, hu₁_col⟩ := hex_u w₁ hw₁
        have himg_sub : s.image Subtype.val ⊆ G.neighborFinset u₁.1 := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨w, hws, rfl⟩
          obtain ⟨uw, hadj_w, huw_col⟩ := hex_u w hws
          have hu_eq : uw = u₁ := hc₀_inj (huw_col.trans hu₁_col.symm)
          rw [hu_eq] at hadj_w
          exact (G.mem_neighborFinset u₁.1 w.1).mpr hadj_w
        have himg_card : (s.image Subtype.val).card = s.card :=
          Finset.card_image_of_injective s Subtype.coe_injective
        have hle_deg : s.card ≤ Δ := by
          calc
            s.card = (s.image Subtype.val).card := himg_card.symm
            _ ≤ (G.neighborFinset u₁.1).card := Finset.card_le_card himg_sub
            _ = G.degree u₁.1 := G.card_neighborFinset_eq_degree u₁.1
            _ ≤ Δ := G.degree_le_maxDegree u₁.1
        omega
      exact (hs_le_W.trans hW_le_A).trans (Finset.card_le_card hA_sub)
  obtain ⟨f_sub, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective Allow).mp hHall
  let gx : V → Fin r := fun v => if hv : v ∈ W then f_sub ⟨v, hv⟩ else ⟨0, hr_pos⟩
  refine ⟨gx, ?_, ?_, ?_⟩
  · intro w hw u huBC huC heq
    have hw' : w ∈ W := hw
    have hgx_eq : gx w = f_sub ⟨w, hw'⟩ := dif_pos hw'
    have hmemA : f_sub ⟨w, hw'⟩ ∈ A := (Finset.mem_filter.mp (hf_mem ⟨w, hw'⟩)).1
    have hnotU : f_sub ⟨w, hw'⟩ ∉ U := (Finset.mem_sdiff.mp hmemA).2
    have hinU : c₀ ⟨u, huC⟩ ∈ U := by
      refine Finset.mem_image.mpr ⟨⟨u, huBC⟩, Finset.mem_attach _ _, rfl⟩
    exact hnotU (hgx_eq ▸ heq ▸ hinU)
  · intro w hw u hadj
    have hw' : w ∈ W := hw
    have hgx_eq : gx w = f_sub ⟨w, hw'⟩ := dif_pos hw'
    rw [hgx_eq]
    exact (Finset.mem_filter.mp (hf_mem ⟨w, hw'⟩)).2 u hadj
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 : gx w₁ = f_sub ⟨w₁, hw₁⟩ := dif_pos hw₁
    have h2 : gx w₂ = f_sub ⟨w₂, hw₂⟩ := dif_pos hw₂
    rw [h1, h2] at heq
    exact congrArg Subtype.val (hf_inj heq)

lemma vertex_cover_strongly_colorable (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : 2 ≤ G.maxDegree)
    (C : Finset V) (hC_card : C.card ≤ G.maxDegree)
    (hC_cov : ∀ u v : V, G.Adj u v → u ∈ C ∨ v ∈ C) :
    IsStronglyColorable G (2 * G.maxDegree) := by
  intro part hpart
  let r : ℕ := 2 * G.maxDegree
  have hC_le_r : C.card ≤ r := by dsimp only [r]; omega
  let eC : C ≃ Fin C.card := (Fintype.equivFin C).trans (finCongr (Fintype.card_coe C))
  let c₀ : C → Fin r := fun u => ⟨(eC u).val, lt_of_lt_of_le (eC u).isLt hC_le_r⟩
  have hc₀_inj : Function.Injective c₀ := by
    intro u₁ u₂ heq
    apply eC.injective
    exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq)
  let B : V → Finset V := fun x => Finset.univ.filter (fun v => part v = x)
  have hex_g : ∀ x : V,
      ∃ gx : V → Fin r,
        (∀ w ∈ B x \ C, ∀ u ∈ B x ∩ C, ∀ hu : u ∈ C, gx w ≠ c₀ ⟨u, hu⟩) ∧
        (∀ w ∈ B x \ C, ∀ u : C, G.Adj u.1 w → c₀ u ≠ gx w) ∧
        (∀ w₁ ∈ B x \ C, ∀ w₂ ∈ B x \ C, gx w₁ = gx w₂ → w₁ = w₂) :=
    fun x => exists_fiber_matching V G hdeg C hC_card c₀ hc₀_inj (B x) (hpart x)
  let g : V → V → Fin r := fun x => Classical.choose (hex_g x)
  have hg : ∀ x : V,
      (∀ w ∈ B x \ C, ∀ u ∈ B x ∩ C, ∀ hu : u ∈ C, g x w ≠ c₀ ⟨u, hu⟩) ∧
      (∀ w ∈ B x \ C, ∀ u : C, G.Adj u.1 w → c₀ u ≠ g x w) ∧
      (∀ w₁ ∈ B x \ C, ∀ w₂ ∈ B x \ C, g x w₁ = g x w₂ → w₁ = w₂) :=
    fun x => Classical.choose_spec (hex_g x)
  let c : V → Fin r := fun v => if hv : v ∈ C then c₀ ⟨v, hv⟩ else g (part v) v
  refine ⟨c, ?_, ?_⟩
  · intro u v huv
    have hne : u ≠ v := G.ne_of_adj huv
    by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · dsimp only [c]
        rw [dif_pos hu, dif_pos hv]
        intro heq
        exact hne (congrArg Subtype.val (hc₀_inj heq))
      · dsimp only [c]
        rw [dif_pos hu, dif_neg hv]
        have hvW : v ∈ B (part v) \ C :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩, hv⟩
        exact (hg (part v)).2.1 v hvW ⟨u, hu⟩ huv
    · have hv : v ∈ C := (hC_cov u v huv).resolve_left hu
      dsimp only [c]
      rw [dif_neg hu, dif_pos hv]
      have huW : u ∈ B (part u) \ C :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩, hu⟩
      exact ((hg (part u)).2.1 u huW ⟨v, hv⟩ huv.symm).symm
  · intro u v hp hne
    by_cases hu : u ∈ C
    · by_cases hv : v ∈ C
      · dsimp only [c]
        rw [dif_pos hu, dif_pos hv]
        intro heq
        exact hne (congrArg Subtype.val (hc₀_inj heq))
      · dsimp only [c]
        rw [dif_pos hu, dif_neg hv]
        have hvW : v ∈ B (part v) \ C :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩, hv⟩
        have huBC : u ∈ B (part v) ∩ C :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hp⟩, hu⟩
        exact ((hg (part v)).1 v hvW u huBC hu).symm
    · by_cases hv : v ∈ C
      · dsimp only [c]
        rw [dif_neg hu, dif_pos hv]
        have huW : u ∈ B (part u) \ C :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩, hu⟩
        have hvBC : v ∈ B (part u) ∩ C :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp.symm⟩, hv⟩
        exact (hg (part u)).1 u huW v hvBC hv
      · dsimp only [c]
        rw [dif_neg hu, dif_neg hv, hp]
        have huW : u ∈ B (part v) \ C :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hp⟩, hu⟩
        have hvW : v ∈ B (part v) \ C :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩, hv⟩
        intro heq
        exact hne ((hg (part v)).2.2 u huW v hvW heq)

/-- Strong `4`-colorability of connected graphs of maximum degree `2` (`|V| ≥ 5`) with no vertex cover of size `≤ 2`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 2 → 2 * G.maxDegree < Fintype.card V → G.Connected →
    ¬ (∃ C : Finset V, C.card ≤ G.maxDegree ∧ ∀ u v : V, G.Adj u v → u ∈ C ∨ v ∈ C) →
    IsStronglyColorable G (2 * G.maxDegree)

/-- Strong `2Δ`-colorability of connected graphs of maximum degree `Δ ≥ 3` (`|V| > 2Δ`) with no vertex cover of size `≤ Δ`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ G.maxDegree → 2 * G.maxDegree < Fintype.card V → G.Connected →
    ¬ (∃ C : Finset V, C.card ≤ G.maxDegree ∧ ∀ u v : V, G.Adj u v → u ∈ C ∨ v ∈ C) →
    IsStronglyColorable G (2 * G.maxDegree)

theorem main : H1 → H2 → OMA.R_opg_strong_colorability_R1.H1 := by
  intro h1 h2 V _ _ G _ hdeg hcard hconn
  by_cases hcov : ∃ C : Finset V, C.card ≤ G.maxDegree ∧ ∀ u v : V, G.Adj u v → u ∈ C ∨ v ∈ C
  · rcases hcov with ⟨C, hC_card, hC_cov⟩
    exact vertex_cover_strongly_colorable V G hdeg C hC_card hC_cov
  · rcases eq_or_lt_of_le hdeg with hdeg2 | hdeg3
    · exact h1 V G hdeg2.symm hcard hconn hcov
    · exact h2 V G hdeg3 hcard hconn hcov

end OMA.R_opg_strong_colorability_R1_H1_R1
