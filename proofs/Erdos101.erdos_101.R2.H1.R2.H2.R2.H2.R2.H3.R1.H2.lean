import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1
import Mathlib

open EuclideanGeometry
open scoped Classical

private lemma eq_affineSpan_pair_of_mem_lines {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {u v : ℝ²} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) :
    L = affineSpan ℝ {u, v} := by
  obtain ⟨⟨p, _, q, _, _, rfl⟩, -⟩ := hL
  apply le_antisymm
  · rw [affineSpan_le]
    obtain ⟨a, ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hu
    obtain ⟨b, hb⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hv
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at ha hb
    have hab : a ≠ b := fun h => huv (by rw [← ha, ← hb, h])
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hp_mem : p ∈ affineSpan ℝ {u, v} := by
      refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-a * (b - a)⁻¹, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← ha, ← hb]
      have hmul : (-a * (b - a)⁻¹) * (b - a) = -a := inv_mul_cancel_right₀ hba (-a)
      calc
        (-a * (b - a)⁻¹) • ((b • (q - p) + p) - (a • (q - p) + p)) + (a • (q - p) + p)
            = ((-a * (b - a)⁻¹) * (b - a) + a) • (q - p) + p := by module
        _ = p := by rw [hmul, neg_add_cancel, zero_smul, zero_add]
    have hq_mem : q ∈ affineSpan ℝ {u, v} := by
      refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(1 - a) * (b - a)⁻¹, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← ha, ← hb]
      have hmul : ((1 - a) * (b - a)⁻¹) * (b - a) = 1 - a := inv_mul_cancel_right₀ hba (1 - a)
      calc
        ((1 - a) * (b - a)⁻¹) • ((b • (q - p) + p) - (a • (q - p) + p)) + (a • (q - p) + p)
            = (((1 - a) * (b - a)⁻¹) * (b - a) + a) • (q - p) + p := by module
        _ = q := by rw [hmul, sub_add_cancel, one_smul, sub_add_cancel]
    rintro w (rfl | rfl)
    · exact hp_mem
    · exact hq_mem
  · rw [affineSpan_le]
    rintro w (rfl | rfl)
    · exact hu
    · exact hv

private lemma line_eq_of_two_mem {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {u v : ℝ²} (hu1 : u ∈ L1) (hv1 : v ∈ L1) (hu2 : u ∈ L2) (hv2 : v ∈ L2) (huv : u ≠ v) :
    L1 = L2 :=
  (eq_affineSpan_pair_of_mem_lines h1 hu1 hv1 huv).trans
    (eq_affineSpan_pair_of_mem_lines h2 hu2 hv2 huv).symm

private lemma unique_on_line {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hcard : (W.filter (fun p => p ∈ L)).card = 1)
    {p q : ℝ²} (hpW : p ∈ W) (hpL : p ∈ L) (hqW : q ∈ W) (hqL : q ∈ L) : p = q :=
  Finset.card_le_one_iff.mp hcard.le (Finset.mem_filter.mpr ⟨hpW, hpL⟩) (Finset.mem_filter.mpr ⟨hqW, hqL⟩)


private lemma rainbow_card_le_mul {S W V : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hVS : V ⊆ S) (hdWV : Disjoint W V)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (W.filter (fun p => p ∈ L)).card = 1 ∧ (V.filter (fun p => p ∈ L)).card = 1) :
    B.card ≤ W.card * S.card := by
  have hBsum : B.card = ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card := by
    calc
      B.card = ∑ L ∈ B, 1 := by simp
      _ = ∑ L ∈ B, (W.filter (fun p => p ∈ L)).card :=
          Finset.sum_congr rfl fun L hL => ((hB L hL).2.1).symm
      _ = ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
  rw [hBsum]
  calc
    ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card ≤ ∑ _p ∈ W, S.card := by
      refine Finset.sum_le_sum fun p hpW => ?_
      let Bp := B.filter (fun L => p ∈ L)
      have hBpsum : Bp.card = ∑ q ∈ V, (Bp.filter (fun L => q ∈ L)).card := by
        calc
          Bp.card = ∑ L ∈ Bp, 1 := by simp
          _ = ∑ L ∈ Bp, (V.filter (fun q => q ∈ L)).card :=
              Finset.sum_congr rfl fun L hL => ((hB L (Finset.mem_filter.mp hL).1).2.2).symm
          _ = ∑ q ∈ V, (Bp.filter (fun L => q ∈ L)).card := by
              simp_rw [Finset.card_filter]
              exact Finset.sum_comm
      have hleV : Bp.card ≤ V.card := by
        rw [hBpsum]
        calc
          ∑ q ∈ V, (Bp.filter (fun L => q ∈ L)).card ≤ ∑ _q ∈ V, 1 := by
            refine Finset.sum_le_sum fun q hqV => ?_
            have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hdWV hpW (h ▸ hqV)
            refine Finset.card_le_one_iff.mpr fun {L1 L2} h1 h2 => ?_
            obtain ⟨h1Bp, hq1⟩ := Finset.mem_filter.mp h1
            obtain ⟨h1B, hp1⟩ := Finset.mem_filter.mp h1Bp
            obtain ⟨h2Bp, hq2⟩ := Finset.mem_filter.mp h2
            obtain ⟨h2B, hp2⟩ := Finset.mem_filter.mp h2Bp
            exact line_eq_of_two_mem (hB L1 h1B).1 (hB L2 h2B).1 hp1 hq1 hp2 hq2 hpq
          _ = V.card := by simp
      exact hleV.trans (Finset.card_le_card hVS)
    _ = W.card * S.card := by simp


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H2 := by
  intro ρ hρ S hS1 _ W0 W1 W2 W3 hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 _ _ A' hAdense hArb
  let P0 : AffineSubspace ℝ ℝ² → Prop := fun L =>
    ∃ x ∈ W0, ∃ y ∈ W1, ∃ z ∈ W2, x ∈ L ∧ y ∈ L ∧ z ∈ L ∧ ∃ t : ℝ, z = (1 - t) • x + t • y ∧ t < 0
  let P1 : AffineSubspace ℝ ℝ² → Prop := fun L =>
    ∃ x ∈ W0, ∃ y ∈ W1, ∃ z ∈ W2, x ∈ L ∧ y ∈ L ∧ z ∈ L ∧ ∃ t : ℝ, z = (1 - t) • x + t • y ∧ 0 < t ∧ t < 1
  let P2 : AffineSubspace ℝ ℝ² → Prop := fun L =>
    ∃ x ∈ W0, ∃ y ∈ W1, ∃ z ∈ W2, x ∈ L ∧ y ∈ L ∧ z ∈ L ∧ ∃ t : ℝ, z = (1 - t) • x + t • y ∧ 1 < t
  have hcover : A' ⊆ A'.filter P0 ∪ A'.filter P1 ∪ A'.filter P2 := by
    intro L hL
    obtain ⟨hL4, hc0, hc1, hc2, -⟩ := hArb L hL
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc0
    obtain ⟨hxW0, hxL⟩ := Finset.mem_filter.mp (hx ▸ Finset.mem_singleton_self x)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨hyW1, hyL⟩ := Finset.mem_filter.mp (hy ▸ Finset.mem_singleton_self y)
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc2
    obtain ⟨hzW2, hzL⟩ := Finset.mem_filter.mp (hz ▸ Finset.mem_singleton_self z)
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hd01 hxW0 (h ▸ hyW1)
    have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hd02 hxW0 (h ▸ hzW2)
    have hyz : y ≠ z := fun h => Finset.disjoint_left.mp hd12 hyW1 (h ▸ hzW2)
    have hspan : L = affineSpan ℝ {x, y} := eq_affineSpan_pair_of_mem_lines hL4 hxL hyL hxy
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hspan ▸ hzL)
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at ht
    have hzt : z = (1 - t) • x + t • y := by rw [← ht]; module
    have ht0 : t ≠ 0 := by intro h; apply hxz; symm; rw [hzt, h]; simp
    have ht1 : t ≠ 1 := by intro h; apply hyz; symm; rw [hzt, h]; simp
    rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hL, x, hxW0, y, hyW1, z, hzW2, hxL, hyL, hzL, t, hzt, hlt0⟩))
    · exact (ht0 rfl).elim
    · rcases lt_trichotomy t 1 with hlt1 | rfl | hgt1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hL, x, hxW0, y, hyW1, z, hzW2, hxL, hyL, hzL, t, hzt, hgt0, hlt1⟩))
      · exact (ht1 rfl).elim
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hL, x, hxW0, y, hyW1, z, hzW2, hxL, hyL, hzL, t, hzt, hgt1⟩)
  have hsum3 : A'.card ≤ (A'.filter P0).card + (A'.filter P1).card + (A'.filter P2).card := by
    calc
      A'.card ≤ (A'.filter P0 ∪ A'.filter P1 ∪ A'.filter P2).card := Finset.card_le_card hcover
      _ ≤ (A'.filter P0 ∪ A'.filter P1).card + (A'.filter P2).card := Finset.card_union_le _ _
      _ ≤ (A'.filter P0).card + (A'.filter P1).card + (A'.filter P2).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hex_s : ∃ (s : Fin 3) (A1 : Finset (AffineSubspace ℝ ℝ²)),
      A1 ⊆ A' ∧ A'.card ≤ 3 * A1.card ∧
      ∀ L ∈ A1, ∀ x ∈ W0, ∀ y ∈ W1, ∀ z ∈ W2, x ∈ L → y ∈ L → z ∈ L →
        ∀ t : ℝ, z = (1 - t) • x + t • y →
          (s = 0 ∧ t < 0) ∨ (s = 1 ∧ 0 < t ∧ t < 1) ∨ (s = 2 ∧ 1 < t) := by
    have ht_eq : ∀ {L : AffineSubspace ℝ ℝ²}, L ∈ A' →
        ∀ {x x' y y' z z' : ℝ²}, x ∈ W0 → x' ∈ W0 → y ∈ W1 → y' ∈ W1 → z ∈ W2 → z' ∈ W2 →
        x ∈ L → x' ∈ L → y ∈ L → y' ∈ L → z ∈ L → z' ∈ L →
        ∀ {t t' : ℝ}, z = (1 - t) • x + t • y → z' = (1 - t') • x' + t' • y' → t = t' := by
      intro L hL x x' y y' z z' hx hx' hy hy' hz hz' hxL hx'L hyL hy'L hzL hz'L t t' ht ht'
      obtain ⟨-, hc0, hc1, hc2, -⟩ := hArb L hL
      have hxx : x' = x := unique_on_line hc0 hx' hx'L hx hxL
      have hyy : y' = y := unique_on_line hc1 hy' hy'L hy hyL
      have hzz : z' = z := unique_on_line hc2 hz' hz'L hz hzL
      rw [hxx, hyy, hzz] at ht'
      have hxy : y - x ≠ 0 := sub_ne_zero.mpr fun h =>
        Finset.disjoint_left.mp hd01 hx (h.symm ▸ hy)
      have hdiff : (t - t') • (y - x) = 0 := by
        calc
          (t - t') • (y - x) = ((1 - t) • x + t • y) - ((1 - t') • x + t' • y) := by module
          _ = z - z := by rw [← ht, ← ht']
          _ = 0 := sub_self z
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hxy)
    rcases (show A'.card ≤ 3 * (A'.filter P0).card ∨
        A'.card ≤ 3 * (A'.filter P1).card ∨
        A'.card ≤ 3 * (A'.filter P2).card by omega) with h0 | h1 | h2
    · refine ⟨0, A'.filter P0, Finset.filter_subset _ _, h0, ?_⟩
      intro L hL x hx y hy z hz hxL hyL hzL t ht
      obtain ⟨hLA, x', hx', y', hy', z', hz', hx'L, hy'L, hz'L, t', ht', hlt⟩ := Finset.mem_filter.mp hL
      exact Or.inl ⟨rfl, ht_eq hLA hx hx' hy hy' hz hz' hxL hx'L hyL hy'L hzL hz'L ht ht' ▸ hlt⟩
    · refine ⟨1, A'.filter P1, Finset.filter_subset _ _, h1, ?_⟩
      intro L hL x hx y hy z hz hxL hyL hzL t ht
      obtain ⟨hLA, x', hx', y', hy', z', hz', hx'L, hy'L, hz'L, t', ht', hgt, hlt⟩ := Finset.mem_filter.mp hL
      have he := ht_eq hLA hx hx' hy hy' hz hz' hxL hx'L hyL hy'L hzL hz'L ht ht'
      exact Or.inr (Or.inl ⟨rfl, he ▸ hgt, he ▸ hlt⟩)
    · refine ⟨2, A'.filter P2, Finset.filter_subset _ _, h2, ?_⟩
      intro L hL x hx y hy z hz hxL hyL hzL t ht
      obtain ⟨hLA, x', hx', y', hy', z', hz', hx'L, hy'L, hz'L, t', ht', hgt⟩ := Finset.mem_filter.mp hL
      exact Or.inr (Or.inr ⟨rfl, ht_eq hLA hx hx' hy hy' hz hz' hxL hx'L hyL hy'L hzL hz'L ht ht' ▸ hgt⟩)
  obtain ⟨s, A1, hA1sub, hA1card, hA1ord⟩ := hex_s
  let U0 := W0 ∪ W1 ∪ W2 ∪ W3
  have hprune : ∀ (k : ℕ) (U : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      U.card = k → U ⊆ U0 → B ⊆ A1 →
      (∀ L ∈ B,
        ((W0 ∩ U).filter (fun p => p ∈ L)).card = 1 ∧
        ((W1 ∩ U).filter (fun p => p ∈ L)).card = 1 ∧
        ((W2 ∩ U).filter (fun p => p ∈ L)).card = 1 ∧
        ((W3 ∩ U).filter (fun p => p ∈ L)).card = 1) →
      ∃ U' ⊆ U, ∃ B' ⊆ B,
        (B.card : ℝ) - (k : ℝ) * ((ρ / 6) * (S.card : ℝ)) ≤ (B'.card : ℝ) ∧
        (∀ L ∈ B',
          ((W0 ∩ U').filter (fun p => p ∈ L)).card = 1 ∧
          ((W1 ∩ U').filter (fun p => p ∈ L)).card = 1 ∧
          ((W2 ∩ U').filter (fun p => p ∈ L)).card = 1 ∧
          ((W3 ∩ U').filter (fun p => p ∈ L)).card = 1) ∧
        (∀ p ∈ U', (ρ / 6) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro U B hk _ _ hBrb
      have hU0 : U = ∅ := Finset.card_eq_zero.mp hk
      refine ⟨U, Finset.Subset.refl _, B, Finset.Subset.refl _, by simp, hBrb, ?_⟩
      intro p hp
      simp [hU0] at hp
    | succ k ih =>
      intro U B hk hUsub hBsub hBrb
      by_cases hbad : ∃ p ∈ U, ((B.filter (fun L => p ∈ L)).card : ℝ) < (ρ / 6) * (S.card : ℝ)
      · obtain ⟨p, hpU, hplt⟩ := hbad
        let U1 := U.erase p
        let B1 := B.filter (fun L => p ∉ L)
        have hU1card : U1.card = k := by
          rw [Finset.card_erase_of_mem hpU, hk]
          omega
        have hfilt_eq : ∀ (W : Finset ℝ²) {L : AffineSubspace ℝ ℝ²}, p ∉ L →
            (W ∩ U1).filter (fun q => q ∈ L) = (W ∩ U).filter (fun q => q ∈ L) := by
          intro W L hpL
          ext q
          simp only [U1, Finset.mem_filter, Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hqW, -, hqU⟩, hqL⟩
            exact ⟨⟨hqW, hqU⟩, hqL⟩
          · rintro ⟨⟨hqW, hqU⟩, hqL⟩
            exact ⟨⟨hqW, fun hqp => hpL (hqp ▸ hqL), hqU⟩, hqL⟩
        have hB1rb : ∀ L ∈ B1,
            ((W0 ∩ U1).filter (fun q => q ∈ L)).card = 1 ∧
            ((W1 ∩ U1).filter (fun q => q ∈ L)).card = 1 ∧
            ((W2 ∩ U1).filter (fun q => q ∈ L)).card = 1 ∧
            ((W3 ∩ U1).filter (fun q => q ∈ L)).card = 1 := by
          intro L hLB1
          obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hLB1
          rw [hfilt_eq W0 hpL, hfilt_eq W1 hpL, hfilt_eq W2 hpL, hfilt_eq W3 hpL]
          exact hBrb L hLB
        obtain ⟨U', hU'U1, B', hB'B1, hB'card, hB'rb, hB'deg⟩ :=
          ih U1 B1 hU1card ((Finset.erase_subset p U).trans hUsub)
            ((Finset.filter_subset _ B).trans hBsub) hB1rb
        have hpart := Finset.card_filter_add_card_filter_not (s := B) (fun L => p ∈ L)
        have hpartR : ((B.filter (fun L => p ∈ L)).card : ℝ) + (B1.card : ℝ) = (B.card : ℝ) := by
          exact_mod_cast hpart
        refine ⟨U', hU'U1.trans (Finset.erase_subset p U), B', hB'B1.trans (Finset.filter_subset _ B),
          ?_, hB'rb, hB'deg⟩
        push_cast
        linarith
      · push Not at hbad
        refine ⟨U, Finset.Subset.refl _, B, Finset.Subset.refl _, ?_, hBrb, hbad⟩
        have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * ((ρ / 6) * (S.card : ℝ)) := by positivity
        linarith
  have hW0U0 : W0 ∩ U0 = W0 := Finset.inter_eq_left.mpr (by intro p hp; simp [U0, hp])
  have hW1U0 : W1 ∩ U0 = W1 := Finset.inter_eq_left.mpr (by intro p hp; simp [U0, hp])
  have hW2U0 : W2 ∩ U0 = W2 := Finset.inter_eq_left.mpr (by intro p hp; simp [U0, hp])
  have hW3U0 : W3 ∩ U0 = W3 := Finset.inter_eq_left.mpr (by intro p hp; simp [U0, hp])
  obtain ⟨U', hU'U0, A'', hA''A1, hA''card0, hA''rb0, hA''deg0⟩ :=
    hprune U0.card U0 A1 rfl (Finset.Subset.refl _) (Finset.Subset.refl _) fun L hL => by
      rw [hW0U0, hW1U0, hW2U0, hW3U0]
      exact (hArb L (hA1sub hL)).2
  let W0' := W0 ∩ U'
  let W1' := W1 ∩ U'
  let W2' := W2 ∩ U'
  let W3' := W3 ∩ U'
  have hU'eq : W0' ∪ W1' ∪ W2' ∪ W3' = U' := by
    ext p
    simp only [W0', W1', W2', W3', Finset.mem_union, Finset.mem_inter]
    constructor
    · tauto
    · intro hpU'
      have hpU0 := hU'U0 hpU'
      simp only [U0, Finset.mem_union] at hpU0
      tauto
  have hU0S : U0 ⊆ S := by
    intro p hp
    simp only [U0, Finset.mem_union] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · exact hW0 hp
    · exact hW1 hp
    · exact hW2 hp
    · exact hW3 hp
  have hU0cardR : (U0.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hU0S
  have hA1cardR : (A'.card : ℝ) ≤ 3 * (A1.card : ℝ) := by exact_mod_cast hA1card
  have hA''dense : (ρ / 6) * (S.card : ℝ) ^ 2 ≤ (A''.card : ℝ) := by
    have hloss : (U0.card : ℝ) * ((ρ / 6) * (S.card : ℝ)) ≤ (ρ / 6) * (S.card : ℝ) ^ 2 := by
      have hpos6 : 0 ≤ (ρ / 6) * (S.card : ℝ) := by positivity
      calc
        (U0.card : ℝ) * ((ρ / 6) * (S.card : ℝ))
            ≤ (S.card : ℝ) * ((ρ / 6) * (S.card : ℝ)) := mul_le_mul_of_nonneg_right hU0cardR hpos6
        _ = (ρ / 6) * (S.card : ℝ) ^ 2 := by ring
    linarith
  have hA''sub : A'' ⊆ A' := hA''A1.trans hA1sub
  have hA''rb : ∀ L ∈ A'', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (W0'.filter (fun p => p ∈ L)).card = 1 ∧
      (W1'.filter (fun p => p ∈ L)).card = 1 ∧
      (W2'.filter (fun p => p ∈ L)).card = 1 ∧
      (W3'.filter (fun p => p ∈ L)).card = 1 :=
    fun L hL => ⟨(hArb L (hA''sub hL)).1, hA''rb0 L hL⟩
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hd01' : Disjoint W0' W1' := hd01.mono Finset.inter_subset_left Finset.inter_subset_left
  have hd02' : Disjoint W0' W2' := hd02.mono Finset.inter_subset_left Finset.inter_subset_left
  have hd03' : Disjoint W0' W3' :=
    (by assumption : Disjoint W0 W3).mono Finset.inter_subset_left Finset.inter_subset_left
  have hW0'c : (ρ / 6) * (S.card : ℝ) ≤ (W0'.card : ℝ) := by
    have hmul : (A''.card : ℝ) ≤ (W0'.card : ℝ) * (S.card : ℝ) := by
      exact_mod_cast rainbow_card_le_mul (Finset.inter_subset_left.trans hW1) hd01'
        (fun L hL => ⟨(hA''rb L hL).1, (hA''rb L hL).2.1, (hA''rb L hL).2.2.1⟩)
    nlinarith
  have hW1'c : (ρ / 6) * (S.card : ℝ) ≤ (W1'.card : ℝ) := by
    have hmul : (A''.card : ℝ) ≤ (W1'.card : ℝ) * (S.card : ℝ) := by
      exact_mod_cast rainbow_card_le_mul (Finset.inter_subset_left.trans hW0) hd01'.symm
        (fun L hL => ⟨(hA''rb L hL).1, (hA''rb L hL).2.2.1, (hA''rb L hL).2.1⟩)
    nlinarith
  have hW2'c : (ρ / 6) * (S.card : ℝ) ≤ (W2'.card : ℝ) := by
    have hmul : (A''.card : ℝ) ≤ (W2'.card : ℝ) * (S.card : ℝ) := by
      exact_mod_cast rainbow_card_le_mul (Finset.inter_subset_left.trans hW0) hd02'.symm
        (fun L hL => ⟨(hA''rb L hL).1, (hA''rb L hL).2.2.2.1, (hA''rb L hL).2.1⟩)
    nlinarith
  have hW3'c : (ρ / 6) * (S.card : ℝ) ≤ (W3'.card : ℝ) := by
    have hmul : (A''.card : ℝ) ≤ (W3'.card : ℝ) * (S.card : ℝ) := by
      exact_mod_cast rainbow_card_le_mul (Finset.inter_subset_left.trans hW0) hd03'.symm
        (fun L hL => ⟨(hA''rb L hL).1, (hA''rb L hL).2.2.2.2, (hA''rb L hL).2.1⟩)
    nlinarith
  refine ⟨W0', W1', W2', W3',
    Finset.inter_subset_left, Finset.inter_subset_left, Finset.inter_subset_left, Finset.inter_subset_left,
    hW0'c, hW1'c, hW2'c, hW3'c,
    A'', hA''sub, hA''dense, hA''rb, ?_, s, ?_⟩
  · rw [hU'eq]
    exact hA''deg0
  · intro L hL x hx y hy z hz hxL hyL hzL t ht
    exact hA1ord L (hA''A1 hL) x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
      z (Finset.mem_inter.mp hz).1 hxL hyL hzL t ht
