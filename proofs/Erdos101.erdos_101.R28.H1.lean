import OMAReductions.R_Erdos101_erdos_101_R28

namespace OMA.P_Erdos101_erdos_101_R28_H1


open EuclideanGeometry
open scoped Classical Finset BigOperators

private lemma mem_line_iff_exists_lineMap (p q r : ℝ²) :
    r ∈ line[ℝ, p, q] ↔ ∃ s : ℝ, AffineMap.lineMap p q s = r := by
  constructor
  · intro hr
    let L0 : AffineSubspace ℝ ℝ² :=
      { carrier := Set.range (AffineMap.lineMap p q)
        smul_vsub_vadd_mem' := by
          rintro c _ _ _ ⟨s1, rfl⟩ ⟨s2, rfl⟩ ⟨s3, rfl⟩
          refine ⟨c * (s1 - s2) + s3, ?_⟩
          ext i; simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
            PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring }
    have hle : line[ℝ, p, q] ≤ L0 := affineSpan_le.mpr (by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩)
    exact hle hr
  · rintro ⟨s, rfl⟩
    exact AffineMap.lineMap_mem s (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q)

private lemma line_eq_of_mem_of_ne {a b p q : ℝ²} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_le.mpr (by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption)
  obtain ⟨sp, hsp⟩ := (mem_line_iff_exists_lineMap a b p).mp hp
  obtain ⟨sq, hsq⟩ := (mem_line_iff_exists_lineMap a b q).mp hq
  have hsne : sq - sp ≠ 0 := fun h => hpq (by
    have h' : sp = sq := by linarith
    rw [← hsp, ← hsq, h'])
  have ha : a ∈ line[ℝ, p, q] := (mem_line_iff_exists_lineMap p q a).mpr ⟨-sp / (sq - sp), by
    rw [← hsp, ← hsq, AffineMap.lineMap_apply, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
    ext i; simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    field_simp [hsne]; ring⟩
  have hb : b ∈ line[ℝ, p, q] := (mem_line_iff_exists_lineMap p q b).mpr ⟨(1 - sp) / (sq - sp), by
    rw [← hsp, ← hsq, AffineMap.lineMap_apply, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
    ext i; simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    field_simp [hsne]; ring⟩
  exact le_antisymm hle (affineSpan_le.mpr (by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption))

private lemma card_filter_eq_four_of_mem_lines4 {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hnc := hL.2
  have heq : (↑L ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [heq, Set.ncard_coe_finset] at hnc
  exact hnc

theorem h1_94392 :
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ (c : ℝ) (q0 q1 q2 q3 : AffineSubspace ℝ ℝ² → ℝ²),
        Set.InjOn (fun p : ℝ² => p 0 + c * p 1) (S : Set ℝ²) ∧
        ∀ L ∈ B,
          S.filter (fun p => p ∈ L) = {q0 L, q1 L, q2 L, q3 L} ∧
          (q0 L) 0 + c * (q0 L) 1 < (q1 L) 0 + c * (q1 L) 1 ∧
          (q1 L) 0 + c * (q1 L) 1 < (q2 L) 0 + c * (q2 L) 1 ∧
          (q2 L) 0 + c * (q2 L) 1 < (q3 L) 0 + c * (q3 L) 1 ∧
          ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧
            AffineMap.lineMap (q0 L) (q3 L) t₁ = q1 L ∧
            AffineMap.lineMap (q0 L) (q3 L) t₂ = q2 L := by
  intro S B hB4
  let Bad : Finset ℝ := (S ×ˢ S).image (fun pq : ℝ² × ℝ² => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  obtain ⟨c, _, hcNotBad⟩ := (Set.infinite_univ : (Set.univ : Set ℝ).Infinite).exists_notMem_finset Bad
  let ell : ℝ² → ℝ := fun p => p 0 + c * p 1
  have hell_inj : Set.InjOn ell (S : Set ℝ²) := by
    intro p hp q hq heq
    by_contra hpq
    have h1ne : p 1 - q 1 ≠ 0 := by
      intro h10
      have hp1 : p 1 = q 1 := by linarith
      have hp0 : p 0 = q 0 := by dsimp only [ell] at heq; rw [hp1] at heq; linarith
      apply hpq; ext i; fin_cases i
      · exact hp0
      · exact hp1
    have hceq : -(p 0 - q 0) / (p 1 - q 1) = c := by
      dsimp only [ell] at heq
      rw [div_eq_iff h1ne]; linarith
    apply hcNotBad
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨Finset.mem_coe.mp hp, Finset.mem_coe.mp hq⟩, hceq⟩
  -- For each L ∈ B, sort the 4 points of S ∩ L by ell!
  have hex_quad : ∀ L ∈ B, ∃ q : Fin 4 → ℝ²,
      S.filter (fun p => p ∈ L) = {q 0, q 1, q 2, q 3} ∧
      ell (q 0) < ell (q 1) ∧ ell (q 1) < ell (q 2) ∧ ell (q 2) < ell (q 3) ∧
      ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧
        AffineMap.lineMap (q 0) (q 3) t₁ = q 1 ∧
        AffineMap.lineMap (q 0) (q 3) t₂ = q 2 := by
    intro L hL
    have hLS4 : (S.filter (fun p => p ∈ L)).card = 4 := card_filter_eq_four_of_mem_lines4 (hB4 L hL)
    let SL := S.filter (fun p => p ∈ L)
    have hSL_sub : (SL : Set ℝ²) ⊆ (S : Set ℝ²) := Finset.coe_subset.mpr (Finset.filter_subset _ _)
    let V : Finset ℝ := SL.image ell
    have hV4 : V.card = 4 := by
      rw [Finset.card_image_of_injOn (hell_inj.mono hSL_sub), hLS4]
    let emb := V.orderEmbOfFin hV4
    have hpre : ∀ i : Fin 4, ∃ p ∈ SL, ell p = emb i := fun i =>
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem V hV4 i)
    let q : Fin 4 → ℝ² := fun i => Classical.choose (hpre i)
    have hq_mem : ∀ i : Fin 4, q i ∈ SL := fun i => (Classical.choose_spec (hpre i)).1
    have hq_ell : ∀ i : Fin 4, ell (q i) = emb i := fun i => (Classical.choose_spec (hpre i)).2
    have hlt01 : ell (q 0) < ell (q 1) := by rw [hq_ell, hq_ell]; exact emb.strictMono (by decide)
    have hlt12 : ell (q 1) < ell (q 2) := by rw [hq_ell, hq_ell]; exact emb.strictMono (by decide)
    have hlt23 : ell (q 2) < ell (q 3) := by rw [hq_ell, hq_ell]; exact emb.strictMono (by decide)
    have hset_eq : SL = {q 0, q 1, q 2, q 3} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact hq_mem _
      · have hne01 : q 0 ≠ q 1 := fun h => by rw [h] at hlt01; exact lt_irrefl _ hlt01
        have hne02 : q 0 ≠ q 2 := fun h => by rw [h] at hlt01; linarith
        have hne03 : q 0 ≠ q 3 := fun h => by rw [h] at hlt01; linarith
        have hne12 : q 1 ≠ q 2 := fun h => by rw [h] at hlt12; exact lt_irrefl _ hlt12
        have hne13 : q 1 ≠ q 3 := fun h => by rw [h] at hlt12; linarith
        have hne23 : q 2 ≠ q 3 := fun h => by rw [h] at hlt23; exact lt_irrefl _ hlt23
        rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
            Finset.card_insert_of_notMem (by simp [hne12, hne13]),
            Finset.card_pair hne23, hLS4]
    have hne03 : q 0 ≠ q 3 := fun h => by rw [h] at hlt01; linarith
    have hLeq : line[ℝ, q 0, q 3] = L := by
      obtain ⟨u, _, v, _, _, rfl⟩ := (hB4 L hL).1
      exact line_eq_of_mem_of_ne hne03 (Finset.mem_filter.mp (hq_mem 0)).2 (Finset.mem_filter.mp (hq_mem 3)).2
    obtain ⟨t₁, ht₁⟩ := (mem_line_iff_exists_lineMap (q 0) (q 3) (q 1)).mp (hLeq.symm ▸ (Finset.mem_filter.mp (hq_mem 1)).2)
    obtain ⟨t₂, ht₂⟩ := (mem_line_iff_exists_lineMap (q 0) (q 3) (q 2)).mp (hLeq.symm ▸ (Finset.mem_filter.mp (hq_mem 2)).2)
    have hell_lm : ∀ t : ℝ, ell (AffineMap.lineMap (q 0) (q 3) t) =
        ell (q 0) + t * (ell (q 3) - ell (q 0)) := by
      intro t
      simp only [ell, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have he1 : ell (q 1) = ell (q 0) + t₁ * (ell (q 3) - ell (q 0)) := by rw [← ht₁, hell_lm]
    have he2 : ell (q 2) = ell (q 0) + t₂ * (ell (q 3) - ell (q 0)) := by rw [← ht₂, hell_lm]
    have h0t1 : 0 < t₁ := by nlinarith
    have ht12 : t₁ < t₂ := by nlinarith
    have ht21 : t₂ < 1 := by nlinarith
    exact ⟨q, hset_eq, hlt01, hlt12, hlt23, t₁, t₂, h0t1, ht12, ht21, ht₁, ht₂⟩
  let Q : AffineSubspace ℝ ℝ² → Fin 4 → ℝ² := fun L =>
    if h : L ∈ B then Classical.choose (hex_quad L h) else fun _ => 0
  refine ⟨c, fun L => Q L 0, fun L => Q L 1, fun L => Q L 2, fun L => Q L 3, hell_inj, ?_⟩
  intro L hL
  dsimp only [Q]
  rw [dif_pos hL]
  exact Classical.choose_spec (hex_quad L hL)


end OMA.P_Erdos101_erdos_101_R28_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R28.H1 :=
  OMA.P_Erdos101_erdos_101_R28_H1.h1_94392
