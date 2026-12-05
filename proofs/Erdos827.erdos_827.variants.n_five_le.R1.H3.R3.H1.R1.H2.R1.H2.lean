import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1
import Mathlib

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H2: hypothesis H2 of reduction
-- Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1
-- Credit: @mht77
--
-- REUSE. The radius colouring (Erdos827RefinedGeo.radius_coloring, after @ivillar and @Genbox)
-- and OMA.DenseMany.exchange / card_filter_prod / vertex_fiber / fan_le / Gv_card (after
-- Marcus Buffett and @lettucrisp) come from the imported reduction n_five_le.R1.H3.R3;
-- OMA.DenseManyDefH1.adj_upper_def comes from n_five_le.R1.H3.R3.H1.R1 by @bnb9001, and the
-- block `step` in fan_bound follows the block of the same name in its rainbow_def.

/-! # Erdős 827: the fan bound

Fix a vertex `a` and a colour class `K` of `e` triangles at `a`. A point `b ≠ a` lies on `d_b`
triangles of `K`; `Σ_b d_b = 2 e`, and a triangle `T` of `K` has at least `Σ_{b ∈ T} (d_b - 1)`
partners in `K` on an edge through `a`. Since `2 d ≤ 2 + d (d - 1)` for every natural `d`,
`4 e ≤ 72 + (ordered adjacent pairs of K)`. With `e ≤ 36` this gives
`e (e - 1) ≤ 17 e + 9 (ordered adjacent pairs of K)`. Summing over the classes, the vertices and
using `adj_upper_def`: `E1 + 18 Def' ≤ 17 * 23310 + 18 * 22644 = 803862`. -/

namespace OMA.FanBound827
open Finset OMA.DenseMany
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- One radius class `K` at a vertex `a`, with `e` triangles: `4 e ≤ 72 + (ordered adjacent pairs in K)`.
Every other point lies on `d` triangles of `K`, and `2 d ≤ 2 + d (d - 1)`. -/
lemma class_bound (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37) {a : α} (ha : a ∈ X) (r : ℝ) :
    4 * (((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => c T = r)).card ≤
      72 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => c T = r),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card := by
  set G := (X.powersetCard 3).filter (a ∈ ·) with hG
  set K := G.filter (fun T => c T = r) with hK
  have link : ∀ T ∈ K, (X.erase a).filter (fun b => b ∈ T) = T.erase a := by
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp (mem_filter.mp hT).1
    obtain ⟨tx, -⟩ := mem_powersetCard.mp hT3
    ext z
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, tx h.2⟩, h.2⟩⟩
  have flags : ∑ b ∈ X.erase a, (K.filter (b ∈ ·)).card = 2 * K.card := by
    rw [exchange (X.erase a) K (fun b T => b ∈ T), mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, aT⟩ := mem_filter.mp (mem_filter.mp hT).1
    rw [link T hT, card_erase_of_mem aT, (mem_powersetCard.mp hT3).2]
  have adjlow : ∀ T ∈ K, ∑ b ∈ T.erase a, ((K.filter (b ∈ ·)).card - 1) ≤
      (G.filter (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card := by
    intro T hT
    obtain ⟨hTG, cT⟩ := mem_filter.mp hT
    obtain ⟨hT3, aT⟩ := mem_filter.mp hTG
    obtain ⟨-, t3⟩ := mem_powersetCard.mp hT3
    have e1 : ∀ b ∈ T.erase a,
        (K.filter (b ∈ ·)).card - 1 = ((K.filter (b ∈ ·)).erase T).card := by
      intro b hb
      rw [card_erase_of_mem (mem_filter.mpr ⟨hT, (mem_erase.mp hb).2⟩)]
    rw [sum_congr rfl e1, ← card_biUnion]
    · apply card_le_card
      intro w hw
      obtain ⟨b, hb, hw⟩ := mem_biUnion.mp hw
      obtain ⟨wT, hw⟩ := mem_erase.mp hw
      obtain ⟨hwK, bw⟩ := mem_filter.mp hw
      obtain ⟨hwG, cw⟩ := mem_filter.mp hwK
      obtain ⟨hw3, aw⟩ := mem_filter.mp hwG
      obtain ⟨ba, bT⟩ := mem_erase.mp hb
      have w3 := (mem_powersetCard.mp hw3).2
      refine mem_filter.mpr ⟨hwG, aT, aw, Ne.symm wT, cT.trans cw.symm, ?_⟩
      have ge : 2 ≤ (T ∩ w).card := by
        have sub : ({a, b} : Finset α) ⊆ T ∩ w := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨aT, aw⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨bT, bw⟩
        have := card_le_card sub
        rwa [card_pair (Ne.symm ba)] at this
      have le : (T ∩ w).card ≤ 2 := by
        by_contra h
        have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := T) (s₂ := w)) (by omega)
        have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := T) (s₂ := w)) (by omega)
        exact wT (e2.symm.trans e1)
      omega
    · intro b hb b' hb' ne
      have hb2 : b ∈ T.erase a := hb
      have hb2' : b' ∈ T.erase a := hb'
      obtain ⟨ba, bT⟩ := mem_erase.mp hb2
      obtain ⟨ba', bT'⟩ := mem_erase.mp hb2'
      refine disjoint_left.mpr ?_
      intro w h1 h2
      obtain ⟨wT, h1⟩ := mem_erase.mp h1
      obtain ⟨hwK, bw⟩ := mem_filter.mp h1
      obtain ⟨-, bw'⟩ := mem_filter.mp (mem_erase.mp h2).2
      obtain ⟨hw3, aw⟩ := mem_filter.mp (mem_filter.mp hwK).1
      have w3 := (mem_powersetCard.mp hw3).2
      have c3 : ({a, b, b'} : Finset α).card = 3 :=
        card_eq_three.mpr ⟨a, b, b', Ne.symm ba, Ne.symm ba', ne, rfl⟩
      have subT : ({a, b, b'} : Finset α) ⊆ T := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact aT
        · exact bT
        · exact bT'
      have subw : ({a, b, b'} : Finset α) ⊆ w := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact aw
        · exact bw
        · exact bw'
      have eT := eq_of_subset_of_card_le subT (by omega)
      have ew := eq_of_subset_of_card_le subw (by omega)
      exact wT (ew.symm.trans eT)
  have swap : ∑ T ∈ K, ∑ b ∈ T.erase a, ((K.filter (b ∈ ·)).card - 1) =
      ∑ b ∈ X.erase a, (K.filter (b ∈ ·)).card * ((K.filter (b ∈ ·)).card - 1) := by
    have h1 : ∀ T ∈ K, ∑ b ∈ T.erase a, ((K.filter (b ∈ ·)).card - 1) =
        ∑ b ∈ X.erase a, if b ∈ T then ((K.filter (b ∈ ·)).card - 1) else 0 := by
      intro T hT
      rw [← sum_filter, link T hT]
    rw [sum_congr rfl h1, sum_comm]
    apply sum_congr rfl
    intro b _
    rw [← sum_filter, sum_const, smul_eq_mul]
  have perb : ∀ b ∈ X.erase a, 2 * (K.filter (b ∈ ·)).card ≤
      2 + (K.filter (b ∈ ·)).card * ((K.filter (b ∈ ·)).card - 1) := by
    intro b _
    generalize (K.filter (b ∈ ·)).card = d
    rcases d with _ | _ | d
    · omega
    · omega
    · have h : d + 1 + 1 - 1 = d + 1 := by omega
      rw [h]
      nlinarith
  have s1 := sum_le_sum perb
  rw [← mul_sum, flags, sum_add_distrib, sum_const, card_erase_of_mem ha, hX, smul_eq_mul,
    ← swap] at s1
  have s2 := sum_le_sum adjlow
  omega

/-- All triangles at one vertex: `Σ (class size - 1) ≤ 17 * 630 + 9 * (ordered adjacent pairs)`. -/
lemma vertex_fan (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) :
    ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1) ≤
      10710 + 9 * ∑ g ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card := by
  set G := (X.powersetCard 3).filter (a ∈ ·) with hG
  have per : ∀ r ∈ G.image c,
      ∑ T ∈ G.filter (fun T => c T = r), ((G.filter (fun U => c U = c T)).card - 1) ≤
      ∑ T ∈ G.filter (fun T => c T = r), (17 + 9 * (G.filter
        (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) := by
    intro r _
    have cb := class_bound X c hX ha r
    rw [← hG] at cb
    have e36 : (G.filter (fun T => c T = r)).card ≤ 36 := by
      have conv : G.filter (fun T => c T = r) =
          ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T = r) := by
        congr 1
        exact filter_congr (fun T _ => singleton_subset_iff.symm)
      rw [conv]
      exact vertex_fiber X c a r 36 (fan_le X c hX edges ha r)
    have lhs : ∑ T ∈ G.filter (fun T => c T = r), ((G.filter (fun U => c U = c T)).card - 1) =
        (G.filter (fun T => c T = r)).card * ((G.filter (fun T => c T = r)).card - 1) := by
      rw [← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro T hT
      rw [(mem_filter.mp hT).2]
    rw [lhs, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
    generalize (∑ g ∈ G.filter (fun T => c T = r), (G.filter
      (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card) = S at cb ⊢
    generalize (G.filter (fun T => c T = r)).card = e at cb e36 ⊢
    by_cases small : e ≤ 18
    · exact (Nat.mul_le_mul_left e (by omega : e - 1 ≤ 17)).trans (Nat.le_add_right _ _)
    · obtain ⟨j, rfl⟩ : ∃ j, e = 18 + j := ⟨e - 18, by omega⟩
      have h1 : (18 + j) * j ≤ 36 * j := Nat.mul_le_mul_right j (by omega)
      have h2 : 18 + j - 1 = 17 + j := by omega
      rw [h2]
      nlinarith
  have key : ∑ T ∈ G, ((G.filter (fun U => c U = c T)).card - 1) ≤
      ∑ T ∈ G, (17 + 9 * (G.filter
        (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) := by
    calc ∑ T ∈ G, ((G.filter (fun U => c U = c T)).card - 1)
        = ∑ r ∈ G.image c, ∑ T ∈ G.filter (fun T => c T = r),
            ((G.filter (fun U => c U = c T)).card - 1) :=
          (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem c hp) _).symm
      _ ≤ ∑ r ∈ G.image c, ∑ T ∈ G.filter (fun T => c T = r), (17 + 9 * (G.filter
            (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) :=
          sum_le_sum per
      _ = ∑ T ∈ G, (17 + 9 * (G.filter
            (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) :=
          sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem c hp) _
  rw [sum_add_distrib, sum_const, hG, Gv_card X hX ha, smul_eq_mul, ← mul_sum] at key
  rw [hG]
  omega

/-- Fan bound: `Σ_a Σ_T (class size - 1) + 18 * (doubled pair deficit) ≤ 803862`. -/
theorem fan_bound (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1)
      + 18 * ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
      ≤ 803862 := by
  have sumA : ∑ a ∈ X, ∑ g ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card ≤
      2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).card := by
    have step (a : α) : ∑ g ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card =
        ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x =>
          a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card := by
      rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3)
        (fun u v => a ∈ u ∧ a ∈ v ∧ u ≠ v ∧ c u = c v ∧ (u ∩ v).card = 2)]
      rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
      have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
          ((X.powersetCard 3).filter
            (fun v => a ∈ g ∧ a ∈ v ∧ g ≠ v ∧ c g = c v ∧ (g ∩ v).card = 2)).card = 0 := by
        apply sum_eq_zero
        intro g hg
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro x _ h
        exact (mem_filter.mp hg).2 h.1
      rw [z, add_zero]
      apply sum_congr rfl
      intro g hg
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
    simp only [step]
    rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3)
      (fun a x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)]
    calc ∑ x ∈ X.powersetCard 3 ×ˢ X.powersetCard 3, (X.filter (fun a =>
            a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card
        ≤ ∑ x ∈ X.powersetCard 3 ×ˢ X.powersetCard 3,
            (if x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2 then 2 else 0) := by
          apply sum_le_sum
          intro x _
          split_ifs with h
          · rw [← h.2.2]
            apply card_le_card
            intro z hz
            obtain ⟨-, z1, z2, -⟩ := mem_filter.mp hz
            exact mem_inter.mpr ⟨z1, z2⟩
          · apply le_of_eq
            apply card_eq_zero.mpr
            apply filter_eq_empty_iff.mpr
            intro z _ hz
            exact h ⟨Ne.symm hz.2.2.1, hz.2.2.2.1.symm, hz.2.2.2.2⟩
      _ = 2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
            (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).card := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have up := OMA.DenseManyDefH1.adj_upper_def X c hX edges
  have tot := sum_le_sum (fun a ha => vertex_fan X c hX edges ha)
  rw [sum_add_distrib, sum_const, hX, smul_eq_mul, ← mul_sum] at tot
  omega

end OMA.FanBound827

open Finset EuclideanGeometry Erdos827 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1.H2 := by
  intro X size gp
  obtain ⟨c, track, cap⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have e1 : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) =
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1) := by
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp hT
    congr 2
    ext U
    simp only [mem_filter]
    constructor
    · rintro ⟨hU, bU, h⟩
      exact ⟨⟨hU, bU⟩, (same T hT3 U hU).mp h⟩
    · rintro ⟨⟨hU, bU⟩, h⟩
      exact ⟨hU, bU, (same T hT3 U hU).mpr h⟩
  have defeq : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) =
      ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
        ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) := by
    apply sum_congr rfl
    intro B _
    congr 2
    apply filter_congr
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    rw [same x.1 (mem_filter.mp h1).1 x.2 (mem_filter.mp h2).1]
  rw [e1, defeq]
  exact OMA.FanBound827.fan_bound X c size cap
