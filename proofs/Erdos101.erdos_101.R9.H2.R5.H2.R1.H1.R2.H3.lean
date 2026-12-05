import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2

/-!
# Balanced block decomposition and four-cut pigeonhole for ordered linear hypergraphs

Partition `V` into `K = max 4 (⌈2 / δ⌉₊ + 1)` cumulative-rank blocks `bIdx p = ⌊|q ∈ V | x q < x p| * K / m⌋`
using `cum (x p) < m`. Within any block `k : Fin K`, consecutive integer bounds on `cum ∘ x` force
`K * (|blk k| * (|blk k| - 1)) ≤ |blk k| * m`, so at most `m^2 / K ≤ (δ / 2) * m^2` distinct pairs
in `V` share a block. By linearity of `I`, every edge in `W` whose incident vertices fail to hit `4`
distinct blocks can be mapped injectively to a repeated-block pair in `V`. Hence at least `(δ / 2) * m^2`
edges hit `4` distinct blocks; pigeonholing over strictly increasing block quadruples `σ : Fin 4 → Fin K`
and placing cuts `c : Fin 5 → ℝ` strictly around `[min_{blk (σ i)} x, max_{blk (σ i)} x]` yields `S ⊆ W`
of size `≥ η * m^2`.
-/

namespace OrderedHypergraphCuts

open Finset
open scoped Classical BigOperators

lemma pigeonhole_fin4 {β : Type*} [DecidableEq β] {K : ℕ}
    (G : Finset (Fin 4 → Fin K)) (c : (Fin 4 → Fin K) → Finset β)
    (Q : Finset β) (hsub : Q ⊆ G.biUnion c) (hGne : G.Nonempty)
    (hGcard : G.card ≤ K ^ 4) (t : ℝ) (ht : 0 ≤ t)
    (hQ : ((K : ℝ) ^ 4) * t ≤ (Q.card : ℝ)) :
    ∃ σ ∈ G, t ≤ ((c σ).card : ℝ) := by
  by_contra hno
  push Not at hno
  have hsum_lt : (∑ σ ∈ G, ((c σ).card : ℝ)) < (G.card : ℝ) * t := by
    calc ∑ σ ∈ G, ((c σ).card : ℝ)
        < ∑ _σ ∈ G, t := Finset.sum_lt_sum_of_nonempty hGne fun σ hσ => hno σ hσ
      _ = (G.card : ℝ) * t := by rw [Finset.sum_const, nsmul_eq_mul]
  have hG_R : (G.card : ℝ) ≤ (K : ℝ) ^ 4 := by exact_mod_cast hGcard
  have hmul_le : (G.card : ℝ) * t ≤ (K : ℝ) ^ 4 * t := mul_le_mul_of_nonneg_right hG_R ht
  have hQ_le : (Q.card : ℝ) ≤ ∑ σ ∈ G, ((c σ).card : ℝ) := by
    have hnat : Q.card ≤ ∑ σ ∈ G, (c σ).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  linarith

end OrderedHypergraphCuts

open Finset OrderedHypergraphCuts
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H3 := by
  intro δ hδ
  let K : ℕ := max 4 (Nat.ceil (2 / δ) + 1)
  have hK_ge4 : 4 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by omega
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK_δ : (2 : ℝ) ≤ (K : ℝ) * δ := by
    have h1 : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil (2 / δ)
    have h2 : (Nat.ceil (2 / δ) : ℝ) ≤ (K : ℝ) := by
      have : Nat.ceil (2 / δ) ≤ K := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact_mod_cast this
    exact (div_le_iff₀ hδ).mp (h1.trans h2)
  have hη_pos : 0 < δ / (2 * (K : ℝ) ^ 4) :=
    div_pos hδ (mul_pos (by norm_num) (pow_pos hK_real_pos 4))
  refine ⟨δ / (2 * (K : ℝ) ^ 4), hη_pos, 1, ?_⟩
  intro α β V W x I hV1 hx_inj hW4 hpair hW_dense
  set m : ℕ := V.card
  have hm_pos : 0 < m := by omega
  let cum : ℝ → ℕ := fun r => (V.filter (fun p => x p < r)).card
  have hcum_lt : ∀ p ∈ V, cum (x p) < m := by
    intro p hp
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hmem : p ∈ V.filter (fun q => x q < x p) := heq.symm ▸ hp
    exact lt_irrefl (x p) (Finset.mem_filter.mp hmem).2
  have hcum_mono : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → cum r₁ ≤ cum r₂ := by
    intro r₁ r₂ hr
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨hpV, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpV, lt_of_lt_of_le hpr hr⟩
  have hcum_strict : ∀ u ∈ V, ∀ v ∈ V, x u < x v → cum (x u) < cum (x v) := by
    intro u hu v hv huv
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro p hp
      obtain ⟨hpV, hpu⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpV, hpu.trans huv⟩
    · intro heq
      have hu2 : u ∈ V.filter (fun p => x p < x v) := Finset.mem_filter.mpr ⟨hu, huv⟩
      have hu1 : u ∈ V.filter (fun p => x p < x u) := heq ▸ hu2
      exact lt_irrefl (x u) (Finset.mem_filter.mp hu1).2
  have hcum_inj : Set.InjOn (fun p => cum (x p)) (V : Set α) := by
    intro u hu v hv heq
    by_contra hne
    rcases lt_trichotomy (x u) (x v) with hlt | heq_x | hgt
    · exact absurd heq (Nat.ne_of_lt (hcum_strict u hu v hv hlt))
    · exact hne (hx_inj hu hv heq_x)
    · exact absurd heq.symm (Nat.ne_of_lt (hcum_strict v hv u hu hgt))
  let bIdx : α → Fin K := fun p =>
    if h : p ∈ V then ⟨(cum (x p) * K) / m, Nat.div_lt_of_lt_mul (by
      have hlt := hcum_lt p h
      nlinarith)⟩
    else ⟨0, hK_pos⟩
  have hbIdx_val : ∀ p ∈ V, (bIdx p).val = (cum (x p) * K) / m := by
    intro p hp
    simp [bIdx, hp]
  have hbIdx_mono : ∀ u ∈ V, ∀ v ∈ V, x u ≤ x v → bIdx u ≤ bIdx v := by
    intro u hu v hv huv
    change (bIdx u).val ≤ (bIdx v).val
    rw [hbIdx_val u hu, hbIdx_val v hv]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right K (hcum_mono (x u) (x v) huv))
  have hx_lt_of_bIdx_lt : ∀ u ∈ V, ∀ v ∈ V, bIdx u < bIdx v → x u < x v := by
    intro u hu v hv hlt
    by_contra hle
    exact not_le.mpr hlt (hbIdx_mono v hv u hu (le_of_not_gt hle))
  let blk : Fin K → Finset α := fun k => V.filter (fun p => bIdx p = k)
  have hblk_sub : ∀ k : Fin K, blk k ⊆ V := fun k => Finset.filter_subset _ _
  have hblk_bound : ∀ k : Fin K, K * ((blk k).card * ((blk k).card - 1)) ≤ (blk k).card * m := by
    intro k
    by_cases hk0 : (blk k).card = 0
    · simp [hk0]
    · have hk_ne : (blk k).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hk0)
      let R : Finset ℕ := (blk k).image (fun p => cum (x p))
      have hR_card : R.card = (blk k).card :=
        Finset.card_image_of_injOn (hcum_inj.mono (Finset.coe_subset.mpr (hblk_sub k)))
      have hR_ne : R.Nonempty := hk_ne.image _
      let r_min := R.min' hR_ne
      let r_max := R.max' hR_ne
      have hr_min_le : r_min ≤ r_max := Finset.min'_le R r_max (Finset.max'_mem R hR_ne)
      have hR_sub_Icc : R ⊆ Finset.Icc r_min r_max := by
        intro r hr
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le R r hr, Finset.le_max' R r hr⟩
      have hR_le_span : R.card ≤ r_max + 1 - r_min := by
        have h := Finset.card_le_card hR_sub_Icc
        rw [Nat.card_Icc] at h
        exact h
      obtain ⟨p_min, hp_min, hr_min_eq⟩ := Finset.mem_image.mp (Finset.min'_mem R hR_ne)
      obtain ⟨p_max, hp_max, hr_max_eq⟩ := Finset.mem_image.mp (Finset.max'_mem R hR_ne)
      have hmin_div : (r_min * K) / m = k.val := by
        have h1 : p_min ∈ V := (Finset.mem_filter.mp hp_min).1
        have h2 : bIdx p_min = k := (Finset.mem_filter.mp hp_min).2
        dsimp only [r_min]
        rw [← hr_min_eq, ← hbIdx_val p_min h1, h2]
      have hmax_div : (r_max * K) / m = k.val := by
        have h1 : p_max ∈ V := (Finset.mem_filter.mp hp_max).1
        have h2 : bIdx p_max = k := (Finset.mem_filter.mp hp_max).2
        dsimp only [r_max]
        rw [← hr_max_eq, ← hbIdx_val p_max h1, h2]
      have hlo : k.val * m ≤ r_min * K := by
        have := Nat.div_mul_le_self (r_min * K) m
        rw [hmin_div] at this
        exact this
      have hhi : r_max * K < (k.val + 1) * m :=
        (Nat.div_lt_iff_lt_mul hm_pos).mp (by rw [hmax_div]; omega)
      have hdiff : K * ((blk k).card - 1) ≤ m := by
        have hsub1 : (blk k).card - 1 ≤ r_max - r_min := by omega
        have hmul1 : K * ((blk k).card - 1) ≤ K * (r_max - r_min) :=
          Nat.mul_le_mul_left K hsub1
        have hmul2 : K * (r_max - r_min) = r_max * K - r_min * K := by
          rw [mul_comm, Nat.sub_mul]
        have hmul3 : r_max * K - r_min * K < m := by
          have : k.val * m + m = (k.val + 1) * m := by ring
          omega
        omega
      calc K * ((blk k).card * ((blk k).card - 1))
          = (blk k).card * (K * ((blk k).card - 1)) := by ring
        _ ≤ (blk k).card * m := Nat.mul_le_mul_left _ hdiff
  let Within : Finset (α × α) := (V ×ˢ V).filter (fun p => p.1 ≠ p.2 ∧ bIdx p.1 = bIdx p.2)
  have hWithin_eq : Within = Finset.univ.biUnion (fun k : Fin K => (blk k).offDiag) := by
    ext ⟨u, v⟩
    simp only [Within, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_offDiag, blk]
    constructor
    · rintro ⟨⟨hu, hv⟩, hne, heq⟩
      exact ⟨bIdx u, ⟨hu, rfl⟩, ⟨hv, heq.symm⟩, hne⟩
    · rintro ⟨k, ⟨hu, hku⟩, ⟨hv, hkv⟩, hne⟩
      exact ⟨⟨hu, hv⟩, hne, hku.trans hkv.symm⟩
  have hWithin_disj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint
      (fun k => (blk k).offDiag) := by
    intro k1 _ k2 _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    obtain ⟨hp1V, _, _⟩ := Finset.mem_offDiag.mp hp1
    obtain ⟨hp2V, _, _⟩ := Finset.mem_offDiag.mp hp2
    exact hne ((Finset.mem_filter.mp hp1V).2.symm.trans (Finset.mem_filter.mp hp2V).2)
  have hWithin_card : Within.card = ∑ k : Fin K, (blk k).card * ((blk k).card - 1) := by
    rw [hWithin_eq, Finset.card_biUnion hWithin_disj]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.offDiag_card]
    cases h : (blk k).card with
    | zero => simp
    | succ c =>
      have : (c + 1) * (c + 1) - (c + 1) = (c + 1) * c := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      simpa using this
  have hblk_sum_V : ∑ k : Fin K, (blk k).card = m := by
    have hVeq : V = Finset.univ.biUnion blk := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blk, Finset.mem_filter]
      exact ⟨fun hp => ⟨bIdx p, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
    have hdisjV : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint blk := by
      intro k1 _ k2 _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    change ∑ k : Fin K, (blk k).card = V.card
    rw [hVeq, Finset.card_biUnion hdisjV]
  have hWithin_ub : K * Within.card ≤ m ^ 2 := by
    rw [hWithin_card, Finset.mul_sum]
    calc ∑ k : Fin K, K * ((blk k).card * ((blk k).card - 1))
        ≤ ∑ k : Fin K, (blk k).card * m := Finset.sum_le_sum fun k _ => hblk_bound k
      _ = (∑ k : Fin K, (blk k).card) * m := (Finset.sum_mul _ _ _).symm
      _ = m ^ 2 := by rw [hblk_sum_V, pow_two]
  let W_good : Finset β := W.filter (fun w => 4 ≤ ((V.filter (I w)).image bIdx).card)
  let W_bad : Finset β := W.filter (fun w => ¬ 4 ≤ ((V.filter (I w)).image bIdx).card)
  have hbad_pair : ∀ w ∈ W_bad, ∃ p : α × α, p ∈ Within ∧ I w p.1 ∧ I w p.2 := by
    intro w hw
    obtain ⟨_, hw_lt⟩ := Finset.mem_filter.mp hw
    have hw4 := hW4 w (Finset.mem_filter.mp hw).1
    have hlt : ((V.filter (I w)).image bIdx).card < (V.filter (I w)).card := by omega
    have hnot_inj : ¬ Set.InjOn bIdx ((V.filter (I w) : Finset α) : Set α) := by
      intro hinj
      exact absurd (Finset.card_image_of_injOn hinj) (Nat.ne_of_lt hlt)
    rw [Set.InjOn] at hnot_inj
    push Not at hnot_inj
    obtain ⟨u, hu, v, hv, heq_b, hne⟩ := hnot_inj
    obtain ⟨huV, hIu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvV, hIv⟩ := Finset.mem_filter.mp hv
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huV, hvV⟩, hne, heq_b⟩, hIu, hIv⟩
  have hbad_le_Within : W_bad.card ≤ Within.card := by
    obtain ⟨v0, _⟩ := Finset.card_pos.mp hm_pos
    let pick : β → α × α := fun w =>
      if h : w ∈ W_bad then Classical.choose (hbad_pair w h) else (v0, v0)
    have hpick_spec : ∀ w ∈ W_bad, (pick w ∈ Within ∧ I w (pick w).1 ∧ I w (pick w).2) := by
      intro w hw
      dsimp only [pick]
      rw [dif_pos hw]
      exact Classical.choose_spec (hbad_pair w hw)
    refine Finset.card_le_card_of_injOn pick (fun w hw => (hpick_spec w hw).1) ?_
    intro w1 hw1 w2 hw2 heq
    by_contra hne
    have hs1 := hpick_spec w1 hw1
    have hs2 := hpick_spec w2 hw2
    have hmemW := hs1.1
    rw [← heq] at hs2
    obtain ⟨huvV, huv_ne, _⟩ := Finset.mem_filter.mp hmemW
    obtain ⟨huV, hvV⟩ := Finset.mem_product.mp huvV
    exact hpair (pick w1).1 huV (pick w1).2 hvV huv_ne
      w1 (Finset.mem_filter.mp hw1).1 w2 (Finset.mem_filter.mp hw2).1 hne
      ⟨hs1.2.1, hs1.2.2, hs2.2.1, hs2.2.2⟩
  have hbad_ub_R : (W_bad.card : ℝ) ≤ (δ / 2) * (m : ℝ) ^ 2 := by
    have hKbad : K * W_bad.card ≤ m ^ 2 := (Nat.mul_le_mul_left K hbad_le_Within).trans hWithin_ub
    have hKbadR : (K : ℝ) * (W_bad.card : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hKbad
    have hm2_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
    have hmul : (K : ℝ) * (W_bad.card : ℝ) ≤ (K : ℝ) * ((δ / 2) * (m : ℝ) ^ 2) := by
      have : (m : ℝ) ^ 2 ≤ (K : ℝ) * ((δ / 2) * (m : ℝ) ^ 2) := by nlinarith
      exact hKbadR.trans this
    exact le_of_mul_le_mul_left hmul hK_real_pos
  have hW_split : W_good.card + W_bad.card = W.card := by
    simp only [W_good, W_bad, Finset.card_filter, ← Finset.sum_add_distrib]
    calc ∑ w ∈ W, ((if 4 ≤ ((V.filter (I w)).image bIdx).card then 1 else 0) +
          if ¬ 4 ≤ ((V.filter (I w)).image bIdx).card then 1 else 0)
        = ∑ _w ∈ W, 1 := Finset.sum_congr rfl fun _ _ => by split_ifs <;> omega
      _ = W.card := by simp
  have hgood_lb : (δ / 2) * (m : ℝ) ^ 2 ≤ (W_good.card : ℝ) := by
    have hsplitR : (W_good.card : ℝ) + (W_bad.card : ℝ) = (W.card : ℝ) := by
      exact_mod_cast hW_split
    linarith
  let G : Finset (Fin 4 → Fin K) := Finset.univ.filter (fun σ : Fin 4 → Fin K => StrictMono σ)
  have hG_ne : G.Nonempty := by
    refine ⟨fun i : Fin 4 => ⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro i j hij
    exact hij
  have hG_card : G.card ≤ K ^ 4 := by
    have hsub := Finset.card_le_card (Finset.filter_subset (fun σ : Fin 4 → Fin K => StrictMono σ) Finset.univ)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsub
    exact hsub
  let bucket : (Fin 4 → Fin K) → Finset β := fun σ =>
    W_good.filter (fun w => ∀ i : Fin 4, ∃ v ∈ V, I w v ∧ bIdx v = σ i)
  have hgood_sub : W_good ⊆ G.biUnion bucket := by
    intro w hw
    have hw4 : 4 ≤ ((V.filter (I w)).image bIdx).card := (Finset.mem_filter.mp hw).2
    set B := (V.filter (I w)).image bIdx
    have hB4 : 4 ≤ B.card := hw4
    let σ : Fin 4 → Fin K := fun i => B.orderEmbOfFin rfl ⟨i.val, by omega⟩
    have hσ_mono : StrictMono σ := by
      intro i j hij
      exact (B.orderEmbOfFin rfl).strictMono (show (⟨i.val, by omega⟩ : Fin B.card) < ⟨j.val, by omega⟩ from hij)
    refine Finset.mem_biUnion.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_mono⟩,
      Finset.mem_filter.mpr ⟨hw, fun i => ?_⟩⟩
    have hmemB : σ i ∈ B := B.orderEmbOfFin_mem rfl ⟨i.val, by omega⟩
    obtain ⟨v, hvF, hbv⟩ := Finset.mem_image.mp hmemB
    obtain ⟨hvV, hIwv⟩ := Finset.mem_filter.mp hvF
    exact ⟨v, hvV, hIwv, hbv⟩
  have hG_bound : ((K : ℝ) ^ 4) * ((δ / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2) ≤ (W_good.card : ℝ) := by
    have heq : ((K : ℝ) ^ 4) * ((δ / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2) = (δ / 2) * (m : ℝ) ^ 2 := by
      field_simp [hK_real_pos.ne']
    linarith
  obtain ⟨σ, hσG, hσ_card⟩ := pigeonhole_fin4 G bucket W_good hgood_sub hG_ne hG_card
    ((δ / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2)
    (mul_nonneg hη_pos.le (sq_nonneg _)) hG_bound
  have hσ_mono : StrictMono σ := (Finset.mem_filter.mp hσG).2
  have hbucket_ne : (bucket σ).Nonempty := by
    refine Finset.card_pos.mp ?_
    refine (Nat.cast_pos (α := ℝ)).mp ?_
    have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hpos : 0 < (δ / (2 * (K : ℝ) ^ 4)) * (m : ℝ) ^ 2 := mul_pos hη_pos (pow_pos hm_real 2)
    linarith
  obtain ⟨w0, hw0⟩ := hbucket_ne
  have hw0_spec := (Finset.mem_filter.mp hw0).2
  have hblk_ne : ∀ i : Fin 4, (blk (σ i)).Nonempty := by
    intro i
    obtain ⟨v, hvV, _, hbv⟩ := hw0_spec i
    exact ⟨v, Finset.mem_filter.mpr ⟨hvV, hbv⟩⟩
  let lo : Fin 4 → ℝ := fun i => ((blk (σ i)).image x).min' ((hblk_ne i).image x)
  let hi : Fin 4 → ℝ := fun i => ((blk (σ i)).image x).max' ((hblk_ne i).image x)
  have hlo_le_hi : ∀ i : Fin 4, lo i ≤ hi i := by
    intro i
    exact Finset.min'_le _ _ (Finset.max'_mem _ ((hblk_ne i).image x))
  have hhi_lt_lo : ∀ i j : Fin 4, i < j → hi i < lo j := by
    intro i j hij
    obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp (Finset.max'_mem ((blk (σ i)).image x) ((hblk_ne i).image x))
    obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ((blk (σ j)).image x) ((hblk_ne j).image x))
    have huV : u ∈ V := (Finset.mem_filter.mp hu).1
    have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
    have hbu : bIdx u = σ i := (Finset.mem_filter.mp hu).2
    have hbv : bIdx v = σ j := (Finset.mem_filter.mp hv).2
    have hlt_x : x u < x v := hx_lt_of_bIdx_lt u huV v hvV (by rw [hbu, hbv]; exact hσ_mono hij)
    dsimp only [hi, lo]
    linarith
  let c : Fin 5 → ℝ := fun k => match k with
    | 0 => lo 0 - 1
    | 1 => (hi 0 + lo 1) / 2
    | 2 => (hi 1 + lo 2) / 2
    | 3 => (hi 2 + lo 3) / 2
    | 4 => hi 3 + 1
  have hc_mono : StrictMono c := by
    have h00 : lo 0 ≤ hi 0 := hlo_le_hi 0
    have h11 : lo 1 ≤ hi 1 := hlo_le_hi 1
    have h22 : lo 2 ≤ hi 2 := hlo_le_hi 2
    have h33 : lo 3 ≤ hi 3 := hlo_le_hi 3
    have h01 : hi 0 < lo 1 := hhi_lt_lo 0 1 (by decide)
    have h12 : hi 1 < lo 2 := hhi_lt_lo 1 2 (by decide)
    have h23 : hi 2 < lo 3 := hhi_lt_lo 2 3 (by decide)
    have hc01 : c 0 < c 1 := by dsimp [c]; linarith
    have hc12 : c 1 < c 2 := by dsimp [c]; linarith
    have hc23 : c 2 < c 3 := by dsimp [c]; linarith
    have hc34 : c 3 < c 4 := by dsimp [c]; linarith
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact hc01
      | exact hc01.trans hc12
      | exact (hc01.trans hc12).trans hc23
      | exact ((hc01.trans hc12).trans hc23).trans hc34
      | exact hc12
      | exact hc12.trans hc23
      | exact (hc12.trans hc23).trans hc34
      | exact hc23
      | exact hc23.trans hc34
      | exact hc34
  have hS_sub : bucket σ ⊆ W := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hco : ∀ i : Fin 4, c i.castSucc < lo i ∧ hi i < c i.succ := by
    have h00 : lo 0 ≤ hi 0 := hlo_le_hi 0
    have h11 : lo 1 ≤ hi 1 := hlo_le_hi 1
    have h22 : lo 2 ≤ hi 2 := hlo_le_hi 2
    have h33 : lo 3 ≤ hi 3 := hlo_le_hi 3
    have h01 : hi 0 < lo 1 := hhi_lt_lo 0 1 (by decide)
    have h12 : hi 1 < lo 2 := hhi_lt_lo 1 2 (by decide)
    have h23 : hi 2 < lo 3 := hhi_lt_lo 2 3 (by decide)
    intro i
    fin_cases i
    · change c 0 < lo 0 ∧ hi 0 < c 1
      dsimp only [c]; constructor <;> linarith
    · change c 1 < lo 1 ∧ hi 1 < c 2
      dsimp only [c]; constructor <;> linarith
    · change c 2 < lo 2 ∧ hi 2 < c 3
      dsimp only [c]; constructor <;> linarith
    · change c 3 < lo 3 ∧ hi 3 < c 4
      dsimp only [c]; constructor <;> linarith
  refine ⟨bucket σ, hS_sub, c, hc_mono, hσ_card, fun w hw i => ?_⟩
  obtain ⟨v, hvV, hIwv, hbv⟩ := (Finset.mem_filter.mp hw).2 i
  have hv_blk : v ∈ blk (σ i) := Finset.mem_filter.mpr ⟨hvV, hbv⟩
  have hxv_mem : x v ∈ (blk (σ i)).image x := Finset.mem_image_of_mem x hv_blk
  have hlo_v : lo i ≤ x v := Finset.min'_le _ _ hxv_mem
  have hv_hi : x v ≤ hi i := Finset.le_max' _ _ hxv_mem
  exact ⟨v, hvV, hIwv, (hco i).1.trans_le hlo_v, hv_hi.trans_lt (hco i).2⟩
