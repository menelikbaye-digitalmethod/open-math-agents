import OMAReductions.R_Erdos101_erdos_101_R16
import Mathlib

namespace OMA.P_Erdos101_erdos_101_R16_H1


open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma line_eq_of_mem_of_ne {p q a b : ℝ²} (hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ line[ℝ, p, q]) (hb : b ∈ line[ℝ, p, q]) :
    line[ℝ, a, b] = line[ℝ, p, q] := by
  have hle : line[ℝ, a, b] ≤ line[ℝ, p, q] := by
    refine affineSpan_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  have hba_dir : b -ᵥ a ∈ (line[ℝ, a, b]).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
  have hba_in : b -ᵥ a ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.direction_le hle hba_dir
  have hdir_pq : (line[ℝ, p, q]).direction = Submodule.span ℝ {q -ᵥ p} := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
  rw [hdir_pq, Submodule.mem_span_singleton] at hba_in
  obtain ⟨t, ht⟩ := hba_in
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at ht
    exact hab (vsub_eq_zero_iff_eq.mp ht.symm).symm
  have hqp_in : q -ᵥ p ∈ (line[ℝ, a, b]).direction := by
    have heq : q -ᵥ p = t⁻¹ • (b -ᵥ a) := by
      rw [← ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ hba_dir
  have hdir_le : (line[ℝ, p, q]).direction ≤ (line[ℝ, a, b]).direction := by
    rw [hdir_pq, Submodule.span_singleton_le_iff_mem]
    exact hqp_in
  refine le_antisymm hle (affineSpan_le.mpr ?_)
  intro x hx
  have hxa : x -ᵥ a ∈ (line[ℝ, a, b]).direction :=
    hdir_le (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx) ha)
  have hmem := AffineSubspace.vadd_mem_of_mem_direction hxa (subset_affineSpan ℝ _ (by simp : a ∈ ({a, b} : Set ℝ²)))
  simpa using hmem

private lemma card_pts_on_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := hL.2
  have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, hset, hncard]

private lemma lines4_finset_card (S : Finset ℝ²) :
    let L4 := (((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).image (fun p => line[ℝ, p.1, p.2])).filter
      (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    L4.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
  intro L4
  have hset : (L4 : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (S : Set ℝ²) := by
    ext L
    simp only [L4, Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
    constructor
    · exact fun h => h.2
    · intro hL
      refine ⟨?_, hL⟩
      rcases hL.1 with ⟨p, hp, q, hq, hpq, rfl⟩
      exact ⟨(p, q), ⟨⟨hp, hq⟩, hpq⟩, rfl⟩
  rw [← Set.ncard_coe_finset, hset]

private lemma line_eq_of_mem_lines4 {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {a b : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hab : a ≠ b) (ha : a ∈ L) (hb : b ∈ L) :
    line[ℝ, a, b] = L := by
  rcases hL.1 with ⟨p, _, q, _, hpq, rfl⟩
  exact line_eq_of_mem_of_ne hpq hab ha hb

private lemma sum_cube_ge {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∑ x ∈ s, f x) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ x ∈ s, (f x) ^ 3 := by
  have hcs1 : (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcs2 : (∑ x ∈ s, (f x) ^ 2) ^ 2 ≤ (∑ x ∈ s, f x) * ∑ x ∈ s, (f x) ^ 3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun x => Real.sqrt (f x)) (fun x => Real.sqrt (f x) * f x)
    have hl : ∑ x ∈ s, Real.sqrt (f x) * (Real.sqrt (f x) * f x) = ∑ x ∈ s, (f x) ^ 2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hf x hx), sq]
    have hr1 : ∑ x ∈ s, (Real.sqrt (f x)) ^ 2 = ∑ x ∈ s, f x := by
      refine Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hf x hx)
    have hr2 : ∑ x ∈ s, (Real.sqrt (f x) * f x) ^ 2 = ∑ x ∈ s, (f x) ^ 3 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [mul_pow, Real.sq_sqrt (hf x hx)]; ring
    rw [hl, hr1, hr2] at h
    exact h
  have hS1 : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg hf
  have hS2 : 0 ≤ ∑ x ∈ s, (f x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hS3 : 0 ≤ ∑ x ∈ s, (f x) ^ 3 := Finset.sum_nonneg fun x hx => pow_nonneg (hf x hx) 3
  by_cases h0 : ∑ x ∈ s, f x = 0
  · rw [h0, zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg _) hS3
  have hpos : 0 < ∑ x ∈ s, f x := lt_of_le_of_ne hS1 (Ne.symm h0)
  have h4 : (∑ x ∈ s, f x) ^ 4 ≤ (s.card : ℝ) ^ 2 * ((∑ x ∈ s, f x) * ∑ x ∈ s, (f x) ^ 3) := by
    calc (∑ x ∈ s, f x) ^ 4 = ((∑ x ∈ s, f x) ^ 2) ^ 2 := by ring
      _ ≤ ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2) ^ 2 := by nlinarith
      _ = (s.card : ℝ) ^ 2 * (∑ x ∈ s, (f x) ^ 2) ^ 2 := by ring
      _ ≤ (s.card : ℝ) ^ 2 * ((∑ x ∈ s, f x) * ∑ x ∈ s, (f x) ^ 3) := by
            exact mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
  nlinarith

theorem test_r16_h1 :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
      δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
      c * (S.card : ℝ) ^ 4 ≤
        (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
          let (b, a1, a2, a3) := q
          a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
          line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
          line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
          line[ℝ, a2, b] ≠ line[ℝ, a3, b])).card : ℝ) := by
  intro δ hδ
  refine ⟨200 * δ ^ 3, by positivity, Nat.ceil (1 / δ) + 1, fun S hN hdense => ?_⟩
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hδS : 1 ≤ δ * (S.card : ℝ) := by
    have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / δ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / δ) ≤ S.card)
    have h3 : 1 / δ ≤ (S.card : ℝ) := h1.trans h2
    calc (1 : ℝ) = δ * (1 / δ) := by field_simp
      _ ≤ δ * (S.card : ℝ) := by nlinarith
  let L4 := (((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).image (fun p => line[ℝ, p.1, p.2])).filter
    (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hL4_card : L4.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard := lines4_finset_card S
  let Good := (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
    let (b, a1, a2, a3) := q
    a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
    line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
    line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
    line[ℝ, a2, b] ≠ line[ℝ, a3, b])
  let deg (b : ℝ²) : ℕ := (L4.filter (fun L => b ∈ L)).card
  have hsum_deg : 4 * L4.card = ∑ b ∈ S, deg b := by
    have hdc : ∑ L ∈ L4, (S.filter (fun b => b ∈ L)).card = ∑ b ∈ S, deg b := by
      simp only [deg, Finset.card_filter]
      exact Finset.sum_comm
    rw [← hdc]
    calc 4 * L4.card = ∑ _L ∈ L4, 4 := by simp [mul_comm]
      _ = ∑ L ∈ L4, (S.filter (fun b => b ∈ L)).card :=
        Finset.sum_congr rfl fun L hL => (card_pts_on_line (mem_filter.mp hL).2).symm
  have hper_b : ∀ b ∈ S,
      27 * deg b * (deg b - 1) * (deg b - 2) ≤ (Good.filter (fun q => q.1 = b)).card := by
    intro b hb
    let Lb := L4.filter (fun L => b ∈ L)
    let Tri := (Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    have hTricard : Tri.card = deg b * (deg b - 1) * (deg b - 2) := by
      have h1 : Tri.card = ∑ L1 ∈ Lb, ∑ L2 ∈ Lb.erase L1, ((Lb.erase L1).erase L2).card := by
        have hstep : Tri = Lb.biUnion (fun L1 => (Lb.erase L1).biUnion (fun L2 =>
            ((Lb.erase L1).erase L2).image (fun L3 => (L1, L2, L3)))) := by
          ext ⟨L1, L2, L3⟩
          simp only [Tri, mem_filter, mem_product, mem_biUnion, mem_erase, mem_image]
          constructor
          · rintro ⟨⟨h1, h2, h3⟩, h12, h13, h23⟩
            exact ⟨L1, h1, L2, ⟨h12.symm, h2⟩, L3, ⟨h23.symm, h13.symm, h3⟩, rfl⟩
          · rintro ⟨L1', h1', L2', ⟨h21, h2'⟩, L3', ⟨h32, h31, h3'⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
            rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
            exact ⟨⟨h1', h2', h3'⟩, h21.symm, h31.symm, h32.symm⟩
        rw [hstep, card_biUnion]
        · refine Finset.sum_congr rfl fun L1 _ => ?_
          rw [card_biUnion]
          · refine Finset.sum_congr rfl fun L2 _ => ?_
            rw [card_image_of_injective]
            intro x y h; exact congr_arg (fun z => z.2.2) h
          · intro x _ y _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            obtain ⟨_, _, rfl⟩ := mem_image.mp hz1
            obtain ⟨_, _, heq⟩ := mem_image.mp hz2
            exact hne (congr_arg (fun w => w.2.1) heq).symm
        · intro x _ y _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          rcases mem_biUnion.mp hz1 with ⟨_, _, h1⟩
          rcases mem_biUnion.mp hz2 with ⟨_, _, h2⟩
          obtain ⟨_, _, rfl⟩ := mem_image.mp h1
          obtain ⟨_, _, heq⟩ := mem_image.mp h2
          exact hne (congr_arg Prod.fst heq).symm
      rw [h1]
      have hinner : ∀ L1 ∈ Lb, ∑ L2 ∈ Lb.erase L1, ((Lb.erase L1).erase L2).card =
          (Lb.card - 1) * (Lb.card - 2) := by
        intro L1 hL1
        have hconst : ∀ L2 ∈ Lb.erase L1, ((Lb.erase L1).erase L2).card = Lb.card - 2 := by
          intro L2 hL2
          rw [card_erase_of_mem hL2, card_erase_of_mem hL1]
          omega
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_erase_of_mem hL1]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
      change deg b * ((deg b - 1) * (deg b - 2)) = _
      ring
    let B : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² →
        Finset (ℝ² × ℝ² × ℝ² × ℝ²) :=
      fun t => (((S.filter (fun a => a ∈ t.1)).erase b) ×ˢ
        ((S.filter (fun a => a ∈ t.2.1)).erase b) ×ˢ
        ((S.filter (fun a => a ∈ t.2.2)).erase b)).image (fun aaa => (b, aaa.1, aaa.2.1, aaa.2.2))
    have hBcard : ∀ t ∈ Tri, (B t).card = 27 := by
      intro t ht
      rw [mem_filter, mem_product, mem_product] at ht
      have hpts : ∀ L ∈ Lb, ((S.filter (fun a => a ∈ L)).erase b).card = 3 := by
        intro L hL
        have hL4 := (mem_filter.mp (mem_filter.mp hL).1).2
        have hbL : b ∈ S.filter (fun a => a ∈ L) := mem_filter.mpr ⟨hb, (mem_filter.mp hL).2⟩
        rw [card_erase_of_mem hbL, card_pts_on_line hL4]
      have hinj : Function.Injective (fun aaa : ℝ² × ℝ² × ℝ² => (b, aaa.1, aaa.2.1, aaa.2.2)) := by
        intro x y h
        exact Prod.ext (congr_arg (fun z => z.2.1) h)
          (Prod.ext (congr_arg (fun z => z.2.2.1) h) (congr_arg (fun z => z.2.2.2) h))
      rw [Finset.card_image_of_injective _ hinj, card_product, card_product,
        hpts t.1 ht.1.1, hpts t.2.1 ht.1.2.1, hpts t.2.2 ht.1.2.2]
    have hBdisj : Set.PairwiseDisjoint (Tri : Set _) B := by
      intro t1 ht1 t2 ht2 hne
      change Disjoint (B t1) (B t2)
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rw [Finset.mem_coe, mem_filter, mem_product, mem_product] at ht1 ht2
      obtain ⟨a1, ha1, rfl⟩ := mem_image.mp hq1
      obtain ⟨a2, ha2, heq⟩ := mem_image.mp hq2
      have h1e : a2.1 = a1.1 := congr_arg (fun z => z.2.1) heq
      have h2e : a2.2.1 = a1.2.1 := congr_arg (fun z => z.2.2.1) heq
      have h3e : a2.2.2 = a1.2.2 := congr_arg (fun z => z.2.2.2) heq
      simp only [mem_product, mem_erase, mem_filter] at ha1 ha2
      have eq1 : t1.1 = t2.1 :=
        (line_eq_of_mem_lines4 (mem_filter.mp (mem_filter.mp ht1.1.1).1).2 ha1.1.1 ha1.1.2.2 (mem_filter.mp ht1.1.1).2).symm.trans
        (line_eq_of_mem_lines4 (mem_filter.mp (mem_filter.mp ht2.1.1).1).2 ha1.1.1 (h1e ▸ ha2.1.2.2) (mem_filter.mp ht2.1.1).2)
      have eq2 : t1.2.1 = t2.2.1 :=
        (line_eq_of_mem_lines4 (mem_filter.mp (mem_filter.mp ht1.1.2.1).1).2 ha1.2.1.1 ha1.2.1.2.2 (mem_filter.mp ht1.1.2.1).2).symm.trans
        (line_eq_of_mem_lines4 (mem_filter.mp (mem_filter.mp ht2.1.2.1).1).2 ha1.2.1.1 (h2e ▸ ha2.2.1.2.2) (mem_filter.mp ht2.1.2.1).2)
      have eq3 : t1.2.2 = t2.2.2 :=
        (line_eq_of_mem_lines4 (mem_filter.mp (mem_filter.mp ht1.1.2.2).1).2 ha1.2.2.1 ha1.2.2.2.2 (mem_filter.mp ht1.1.2.2).2).symm.trans
        (line_eq_of_mem_lines4 (mem_filter.mp (mem_filter.mp ht2.1.2.2).1).2 ha1.2.2.1 (h3e ▸ ha2.2.2.2.2) (mem_filter.mp ht2.1.2.2).2)
      exact hne (Prod.ext eq1 (Prod.ext eq2 eq3))
    have hBsub : Tri.biUnion B ⊆ Good.filter (fun q => q.1 = b) := by
      intro q hq
      rcases mem_biUnion.mp hq with ⟨t, ht, hqt⟩
      rw [mem_filter, mem_product, mem_product] at ht
      obtain ⟨aaa, haaa, rfl⟩ := mem_image.mp hqt
      simp only [mem_product, mem_erase, mem_filter] at haaa
      have hL1 := (mem_filter.mp (mem_filter.mp ht.1.1).1).2
      have hL2 := (mem_filter.mp (mem_filter.mp ht.1.2.1).1).2
      have hL3 := (mem_filter.mp (mem_filter.mp ht.1.2.2).1).2
      have hl1 : line[ℝ, aaa.1, b] = t.1 :=
        line_eq_of_mem_lines4 hL1 haaa.1.1 haaa.1.2.2 (mem_filter.mp ht.1.1).2
      have hl2 : line[ℝ, aaa.2.1, b] = t.2.1 :=
        line_eq_of_mem_lines4 hL2 haaa.2.1.1 haaa.2.1.2.2 (mem_filter.mp ht.1.2.1).2
      have hl3 : line[ℝ, aaa.2.2, b] = t.2.2 :=
        line_eq_of_mem_lines4 hL3 haaa.2.2.1 haaa.2.2.2.2 (mem_filter.mp ht.1.2.2).2
      rw [mem_filter]
      refine ⟨?_, rfl⟩
      rw [mem_filter]
      refine ⟨mem_product.mpr ⟨hb, mem_product.mpr ⟨haaa.1.2.1, mem_product.mpr ⟨haaa.2.1.2.1, haaa.2.2.2.1⟩⟩⟩,
        haaa.1.1, haaa.2.1.1, haaa.2.2.1, hl1 ▸ hL1, hl2 ▸ hL2, hl3 ▸ hL3, ?_, ?_, ?_⟩
      · rw [hl1, hl2]; exact ht.2.1
      · rw [hl1, hl3]; exact ht.2.2.1
      · rw [hl2, hl3]; exact ht.2.2.2
    have hcard_eq : (Tri.biUnion B).card = 27 * deg b * (deg b - 1) * (deg b - 2) := by
      rw [card_biUnion hBdisj]
      calc ∑ t ∈ Tri, (B t).card
          = ∑ _t ∈ Tri, 27 := Finset.sum_congr rfl hBcard
        _ = Tri.card * 27 := by simp
        _ = 27 * deg b * (deg b - 1) * (deg b - 2) := by rw [hTricard]; ring
    exact hcard_eq ▸ card_le_card hBsub
  have hGood_sum : ∑ b ∈ S, (Good.filter (fun q => q.1 = b)).card = Good.card := by
    have hdisj : Set.PairwiseDisjoint (S : Set ℝ²) (fun b => Good.filter (fun q => q.1 = b)) := by
      intro b1 _ b2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact hne ((mem_filter.mp hq1).2.symm.trans (mem_filter.mp hq2).2)
    rw [← card_biUnion hdisj]
    congr 1; ext q
    simp only [mem_biUnion, mem_filter]
    constructor
    · rintro ⟨_, _, hq, _⟩; exact hq
    · intro hq
      have hb : q.1 ∈ S := (mem_product.mp (mem_filter.mp hq).1).1
      exact ⟨q.1, hb, hq, rfl⟩
  have hsum_ge_real : ∑ b ∈ S, ((27 * deg b * (deg b - 1) * (deg b - 2) : ℕ) : ℝ) ≤ (Good.card : ℝ) := by
    have hnat : ∑ b ∈ S, 27 * deg b * (deg b - 1) * (deg b - 2) ≤ Good.card := by
      rw [← hGood_sum]
      exact Finset.sum_le_sum hper_b
    exact_mod_cast hnat
  have hcub : ∀ b ∈ S,
      (27 / 4 : ℝ) * (deg b : ℝ) ^ 3 - 108 ≤ ((27 * deg b * (deg b - 1) * (deg b - 2) : ℕ) : ℝ) := by
    intro b _
    by_cases hlt : deg b < 4
    · rcases (show deg b = 0 ∨ deg b = 1 ∨ deg b = 2 ∨ deg b = 3 by omega) with hd | hd | hd | hd
      · simp [hd]
      · simp [hd]; norm_num
      · simp [hd]; norm_num
      · simp [hd]; norm_num
    · have hge4 : 4 ≤ deg b := by omega
      have h1 : 1 ≤ deg b := by omega
      have h2 : 2 ≤ deg b := by omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one, Nat.cast_ofNat]
      have hd4 : (4 : ℝ) ≤ (deg b : ℝ) := by exact_mod_cast hge4
      have hprod : (deg b : ℝ) ^ 3 / 4 ≤ (deg b : ℝ) * ((deg b : ℝ) - 1) * ((deg b : ℝ) - 2) := by
        have hstep : (deg b : ℝ) ^ 2 / 4 ≤ ((deg b : ℝ) - 1) * ((deg b : ℝ) - 2) := by nlinarith
        nlinarith
      linarith
  have hsum_deg_ge : 4 * δ * (S.card : ℝ) ^ 2 ≤ ∑ b ∈ S, (deg b : ℝ) := by
    have h4L : (4 * L4.card : ℝ) = ∑ b ∈ S, (deg b : ℝ) := by exact_mod_cast hsum_deg
    rw [← h4L, hL4_card]
    nlinarith
  have hsum_cub_ge : 64 * δ ^ 3 * (S.card : ℝ) ^ 4 ≤ ∑ b ∈ S, (deg b : ℝ) ^ 3 := by
    have hcube_ineq := sum_cube_ge S (fun b => (deg b : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    have h3 : (4 * δ * (S.card : ℝ) ^ 2) ^ 3 ≤ (∑ b ∈ S, (deg b : ℝ)) ^ 3 := by
      have hpos : 0 ≤ 4 * δ * (S.card : ℝ) ^ 2 := by positivity
      exact pow_le_pow_left₀ hpos hsum_deg_ge 3
    have h4 : 64 * δ ^ 3 * (S.card : ℝ) ^ 6 ≤ (S.card : ℝ) ^ 2 * ∑ b ∈ S, (deg b : ℝ) ^ 3 := by
      linarith [show (4 * δ * (S.card : ℝ) ^ 2) ^ 3 = 64 * δ ^ 3 * (S.card : ℝ) ^ 6 by ring]
    have hS2 : 0 < (S.card : ℝ) ^ 2 := by positivity
    nlinarith
  have hlow : (27 / 4 : ℝ) * (64 * δ ^ 3 * (S.card : ℝ) ^ 4) - 108 * (S.card : ℝ) ≤ (Good.card : ℝ) := by
    have h1 : ∑ b ∈ S, ((27 / 4 : ℝ) * (deg b : ℝ) ^ 3 - 108) ≤ (Good.card : ℝ) :=
      (Finset.sum_le_sum hcub).trans hsum_ge_real
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
    nlinarith
  have h108 : 108 * (S.card : ℝ) ≤ 232 * δ ^ 3 * (S.card : ℝ) ^ 4 := by
    have hδ3 : 1 ≤ δ ^ 3 * (S.card : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ^ 3 ≤ (δ * (S.card : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hδS 3
      linarith [show (δ * (S.card : ℝ)) ^ 3 = δ ^ 3 * (S.card : ℝ) ^ 3 by ring]
    nlinarith
  linarith


end OMA.P_Erdos101_erdos_101_R16_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16.H1 :=
  OMA.P_Erdos101_erdos_101_R16_H1.test_r16_h1
