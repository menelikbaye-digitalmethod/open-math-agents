import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1

-- Reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1 of step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2
-- Credit: @scott-cmd11
-- Uses: #340705

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (A : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (A.filter p).card + (A.filter (fun x => ¬ p x)).card = A.card := by
  have hunion : A.filter p ∪ A.filter (fun x => ¬ p x) = A := by
    ext x; by_cases h : p x <;> simp [h]
  have hdisj : Disjoint (A.filter p) (A.filter (fun x => ¬ p x)) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma color_sum_card {α : Type*} [DecidableEq α] (A : Finset α) (c : α → Fin 3) :
    (A.filter (fun x => c x = 0)).card + (A.filter (fun x => c x = 1)).card +
      (A.filter (fun x => c x = 2)).card = A.card := by
  let A0 := A.filter (fun x => c x = 0)
  let A1 := A.filter (fun x => c x = 1)
  let A2 := A.filter (fun x => c x = 2)
  have hcov : A = A0 ∪ A1 ∪ A2 := by
    ext x
    simp only [Finset.mem_union, A0, A1, A2, Finset.mem_filter]
    constructor
    · intro hx
      match hcx : c x with
      | 0 => left; left; exact ⟨hx, rfl⟩
      | 1 => left; right; exact ⟨hx, rfl⟩
      | 2 => right; exact ⟨hx, rfl⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hd01 : Disjoint A0 A1 := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hd012 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_left.mpr fun x h01 h2 => by
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  change A0.card + A1.card + A2.card = A.card
  rw [hcov, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]

private lemma same_color_pairs_card {α : Type*} [DecidableEq α] (A : Finset α) (c : α → Fin 3) :
    ((A ×ˢ A).filter (fun xy => c xy.1 = c xy.2)).card =
      (A.filter (fun x => c x = 0)).card ^ 2 +
      (A.filter (fun x => c x = 1)).card ^ 2 +
      (A.filter (fun x => c x = 2)).card ^ 2 := by
  let A0 := A.filter (fun x => c x = 0)
  let A1 := A.filter (fun x => c x = 1)
  let A2 := A.filter (fun x => c x = 2)
  have heq : (A ×ˢ A).filter (fun xy => c xy.1 = c xy.2) = (A0 ×ˢ A0) ∪ (A1 ×ˢ A1) ∪ (A2 ×ˢ A2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, A0, A1, A2]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      match hcx : c x with
      | 0 => left; left; exact ⟨⟨hx, rfl⟩, ⟨hy, hxy.symm.trans hcx⟩⟩
      | 1 => left; right; exact ⟨⟨hx, rfl⟩, ⟨hy, hxy.symm.trans hcx⟩⟩
      | 2 => right; exact ⟨⟨hx, rfl⟩, ⟨hy, hxy.symm.trans hcx⟩⟩
    · rintro ((⟨⟨hx, h0x⟩, ⟨hy, h0y⟩⟩ | ⟨⟨hx, h1x⟩, ⟨hy, h1y⟩⟩) | ⟨⟨hx, h2x⟩, ⟨hy, h2y⟩⟩)
      · exact ⟨⟨hx, hy⟩, h0x.trans h0y.symm⟩
      · exact ⟨⟨hx, hy⟩, h1x.trans h1y.symm⟩
      · exact ⟨⟨hx, hy⟩, h2x.trans h2y.symm⟩
  have hd01 : Disjoint (A0 ×ˢ A0) (A1 ×ˢ A1) := Finset.disjoint_left.mpr fun xy h0 h1 => by
    have := (Finset.mem_filter.mp (Finset.mem_product.mp h0).1).2
    have := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    omega
  have hd012 : Disjoint ((A0 ×ˢ A0) ∪ (A1 ×ˢ A1)) (A2 ×ˢ A2) := Finset.disjoint_left.mpr fun xy h01 h2 => by
    have h2' := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp (Finset.mem_product.mp h0).1).2; omega
    · have := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2; omega
  rw [heq, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
    Finset.card_product, Finset.card_product, Finset.card_product, sq, sq, sq]

private lemma line_eq_of_mem_pair {p₁ p₂ x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ line[ℝ, p₁, p₂]) (hy : y ∈ line[ℝ, p₁, p₂]) :
    line[ℝ, x, y] = line[ℝ, p₁, p₂] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  have htxy : tx ≠ ty := fun h => hxy (by rw [h])
  have hsub : ty - tx ≠ 0 := sub_ne_zero.mpr (Ne.symm htxy)
  apply le_antisymm
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tx, rfl⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨ty, rfl⟩
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-tx / (ty - tx), ?_⟩
      ext i; simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]; ring
    · rw [Set.mem_singleton_iff.mp hz, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - tx) / (ty - tx), ?_⟩
      ext i; simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]; ring

private lemma fifteen_mul_card_le_sq {S : Finset ℝ²} {T : Finset (S × S × S)}
    {g : S × S → ℝˣ} {b : (S × S × S) → ℝˣ} {c : ℝ² → Fin 3}
    (hinj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (h4 : ∀ e ∈ T, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hcol : ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2)
    (haff : ∀ e ∈ T, (g (e.1, e.2.2) : ℝ) + (b e : ℝ) = 1 ∧
      (e.2.2 : ℝ²) = (g (e.1, e.2.2) : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²)) :
    15 * T.card ≤ S.card ^ 2 := by
  let P : (S × S × S) → Finset ℝ² := fun e => S.filter (fun x => x ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])
  let X : (S × S × S) → Finset (ℝ² × ℝ²) := fun e => (P e ×ˢ P e).filter (fun xy => c xy.1 ≠ c xy.2)
  have hX_card : ∀ e ∈ T, (X e).card = 10 := by
    intro e he
    have hP4 : (P e).card = 4 := by
      have heset : ((P e : Finset ℝ²) : Set ℝ²) = (line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] : Set ℝ²) ∩ S := by
        ext x; simp [P, and_comm]
      rw [← Set.ncard_coe_finset, heset]
      exact (h4 e he).2
    have he1 : (e.1 : ℝ²) ∈ P e := Finset.mem_filter.mpr ⟨e.1.2, left_mem_affineSpan_pair ℝ _ _⟩
    have he2 : (e.2.1 : ℝ²) ∈ P e := Finset.mem_filter.mpr ⟨e.2.1.2, right_mem_affineSpan_pair ℝ _ _⟩
    have he3 : (e.2.2 : ℝ²) ∈ P e := by
      refine Finset.mem_filter.mpr ⟨e.2.2.2, ?_⟩
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      obtain ⟨hab, heq⟩ := haff e he
      refine ⟨(b e : ℝ), ?_⟩
      rw [AffineMap.lineMap_apply_module, show (1 : ℝ) - (b e : ℝ) = (g (e.1, e.2.2) : ℝ) by linarith]
      exact heq.symm
    obtain ⟨hc0, hc1, hc2⟩ := hcol e he
    have hk0 : 1 ≤ ((P e).filter (fun x => c x = 0)).card :=
      Finset.card_pos.mpr ⟨e.1, Finset.mem_filter.mpr ⟨he1, hc0⟩⟩
    have hk1 : 1 ≤ ((P e).filter (fun x => c x = 1)).card :=
      Finset.card_pos.mpr ⟨e.2.1, Finset.mem_filter.mpr ⟨he2, hc1⟩⟩
    have hk2 : 1 ≤ ((P e).filter (fun x => c x = 2)).card :=
      Finset.card_pos.mpr ⟨e.2.2, Finset.mem_filter.mpr ⟨he3, hc2⟩⟩
    have hsum := color_sum_card (P e) c
    have hsame := same_color_pairs_card (P e) c
    have hsame6 : ((P e ×ˢ P e).filter (fun xy => c xy.1 = c xy.2)).card = 6 := by
      set k0 := ((P e).filter (fun x => c x = 0)).card
      set k1 := ((P e).filter (fun x => c x = 1)).card
      set k2 := ((P e).filter (fun x => c x = 2)).card
      have hk0_le : k0 ≤ 2 := by omega
      have hk1_le : k1 ≤ 2 := by omega
      have hk2_le : k2 ≤ 2 := by omega
      rw [hsame]
      interval_cases k0 <;> interval_cases k1 <;> interval_cases k2 <;> omega
    have htot := card_filter_add_not (P e ×ˢ P e) (fun xy => c xy.1 = c xy.2)
    rw [Finset.card_product, hP4, hsame6] at htot
    dsimp [X]
    omega
  have hdisj : (T : Set (S × S × S)).PairwiseDisjoint X := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro xy hxy1 hxy2
    obtain ⟨hmem1, hcolne⟩ := Finset.mem_filter.mp hxy1
    obtain ⟨hmem2, _⟩ := Finset.mem_filter.mp hxy2
    have hxy_ne : xy.1 ≠ xy.2 := fun h => hcolne (by rw [h])
    have hx1 : xy.1 ∈ line[ℝ, (e₁.1 : ℝ²), (e₁.2.1 : ℝ²)] := (Finset.mem_filter.mp (Finset.mem_product.mp hmem1).1).2
    have hy1 : xy.2 ∈ line[ℝ, (e₁.1 : ℝ²), (e₁.2.1 : ℝ²)] := (Finset.mem_filter.mp (Finset.mem_product.mp hmem1).2).2
    have hx2 : xy.1 ∈ line[ℝ, (e₂.1 : ℝ²), (e₂.2.1 : ℝ²)] := (Finset.mem_filter.mp (Finset.mem_product.mp hmem2).1).2
    have hy2 : xy.2 ∈ line[ℝ, (e₂.1 : ℝ²), (e₂.2.1 : ℝ²)] := (Finset.mem_filter.mp (Finset.mem_product.mp hmem2).2).2
    have hl1 := line_eq_of_mem_pair hxy_ne hx1 hy1
    have hl2 := line_eq_of_mem_pair hxy_ne hx2 hy2
    exact hne (hinj he₁ he₂ (hl1.symm.trans hl2))
  have hsub : T.biUnion X ⊆ (S ×ˢ S).filter (fun xy => c xy.1 ≠ c xy.2) := by
    refine Finset.biUnion_subset.mpr (fun e _ xy hxy => ?_)
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).1,
       (Finset.mem_filter.mp (Finset.mem_product.mp hmem).2).1⟩, hne⟩
  have h10T : 10 * T.card ≤ ((S ×ˢ S).filter (fun xy => c xy.1 ≠ c xy.2)).card := by
    calc 10 * T.card = ∑ _e ∈ T, 10 := by simp [mul_comm]
      _ = ∑ e ∈ T, (X e).card := Finset.sum_congr rfl (fun e he => (hX_card e he).symm)
      _ = (T.biUnion X).card := (Finset.card_biUnion hdisj).symm
      _ ≤ ((S ×ˢ S).filter (fun xy => c xy.1 ≠ c xy.2)).card := Finset.card_le_card hsub
  have htotS := card_filter_add_not (S ×ˢ S) (fun xy => c xy.1 = c xy.2)
  rw [Finset.card_product, ← sq, same_color_pairs_card S c] at htotS
  have hsumS := color_sum_card S c
  set n0 := (S.filter (fun x => c x = 0)).card
  set n1 := (S.filter (fun x => c x = 1)).card
  set n2 := (S.filter (fun x => c x = 2)).card
  have hcs : S.card ^ 2 ≤ 3 * (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) := by
    zify
    have hsumZ : (n0 : ℤ) + n1 + n2 = S.card := by exact_mod_cast hsumS
    nlinarith [sq_nonneg ((n0 : ℤ) - n1), sq_nonneg ((n1 : ℤ) - n2), sq_nonneg ((n2 : ℤ) - n0)]
  change n0 ^ 2 + n1 ^ 2 + n2 ^ 2 + ((S ×ˢ S).filter (fun xy => c xy.1 ≠ c xy.2)).card = S.card ^ 2 at htotS
  omega

private def GainSignStep (σ : ℝ) : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ 1 / 15 → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ (T : Finset (S × S × S)) (g : S × S → ℝˣ) (b : (S × S × S) → ℝˣ),
    ExplicitDisjoint T →
    (T : Set (S × S × S)).InjOn (fun e ↦ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
    (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
    (∀ e ∈ T, (g (e.1, e.2.2) : ℝ) + (b e : ℝ) = 1 ∧
      (e.2.2 : ℝ²) = (g (e.1, e.2.2) : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²)) →
    μ * (S.card : ℝ) ^ 2 ≤ T.card →
    15 * T.card ≤ S.card ^ 2 →
    let E := T.image (fun e ↦ (e.1, e.2.2))
    let B := (E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      (p.1.1, p.2.2) ∈ E ∧ (p.2.1, p.1.2) ∈ E)
    let d := fun p : (S × S) × (S × S) ↦ g p.1 * g p.2 / (g (p.1.1, p.2.2) * g (p.2.1, p.1.2))
    let Bdir := B.filter (fun p ↦ 0 < σ * (d p : ℝ))
    B.Nonempty → B.card ≤ 2 * Bdir.card →
    η * (Bdir.card : ℝ) ^ 2 ≤ (((Bdir ×ˢ Bdir).filter (fun p ↦ d p.1 = d p.2)).card : ℝ)

/-- Positive-gain majority branch (`0 < d p`, `B.card ≤ 2 * Bpos.card`) with `0 < μ ≤ 1 / 15` and `15 * T.card ≤ S.card ^ 2`. -/
def H1 : Prop := GainSignStep 1

/-- Negative-gain majority branch (`d p < 0`, `B.card ≤ 2 * Bneg.card`) with `0 < μ ≤ 1 / 15` and `15 * T.card ≤ S.card ^ 2`. -/
def H2 : Prop := GainSignStep (-1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 μ hμ
  by_cases hμ_le : μ ≤ 1 / 15
  · obtain ⟨η₁, hη₁, N₁, hN₁⟩ := h1 μ hμ hμ_le
    obtain ⟨η₂, hη₂, N₂, hN₂⟩ := h2 μ hμ hμ_le
    refine ⟨min η₁ η₂ / 4, by positivity, max N₁ N₂, ?_⟩
    intro S hS h5 hSG T g b hdisj hinj hdist hcol haff hT
    rcases hcol with ⟨c, hc⟩
    have h15T : 15 * T.card ≤ S.card ^ 2 :=
      fifteen_mul_card_le_sq hinj (fun e he => (hdist e he).2.2.2) hc haff
    dsimp only
    let E := T.image (fun e ↦ (e.1, e.2.2))
    let B := (E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      (p.1.1, p.2.2) ∈ E ∧ (p.2.1, p.1.2) ∈ E)
    let d := fun p : (S × S) × (S × S) ↦ g p.1 * g p.2 / (g (p.1.1, p.2.2) * g (p.2.1, p.1.2))
    by_cases hBne : B.Nonempty
    · let Bpos := B.filter (fun p ↦ 0 < (1 : ℝ) * (d p : ℝ))
      let Bneg := B.filter (fun p ↦ 0 < (-1 : ℝ) * (d p : ℝ))
      have hBcov : B ⊆ Bpos ∪ Bneg := by
        intro p hp
        simp only [Finset.mem_union, Bpos, Bneg, Finset.mem_filter]
        rcases lt_or_gt_of_ne (Units.ne_zero (d p)) with hn | hp'
        · right; exact ⟨hp, by linarith⟩
        · left; exact ⟨hp, by linarith⟩
      have hBsum : B.card ≤ Bpos.card + Bneg.card :=
        le_trans (Finset.card_le_card hBcov) (Finset.card_union_le Bpos Bneg)
      have hN1S : N₁ ≤ S.card := le_trans (le_max_left N₁ N₂) hS
      have hN2S : N₂ ≤ S.card := le_trans (le_max_right N₁ N₂) hS
      by_cases hpos_maj : B.card ≤ 2 * Bpos.card
      · have hE := hN₁ S hN1S h5 hSG T g b hdisj hinj hdist ⟨c, hc⟩ haff hT h15T hBne hpos_maj
        have hsub : (Bpos ×ˢ Bpos).filter (fun p ↦ d p.1 = d p.2) ⊆
            (B ×ˢ B).filter (fun p ↦ d p.1 = d p.2) :=
          Finset.filter_subset_filter _ (Finset.product_subset_product
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hle_cnt : (((Bpos ×ˢ Bpos).filter (fun p ↦ d p.1 = d p.2)).card : ℝ) ≤
            (((B ×ˢ B).filter (fun p ↦ d p.1 = d p.2)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        have hBposR : (B.card : ℝ) ≤ 2 * (Bpos.card : ℝ) := by exact_mod_cast hpos_maj
        have hmin : min η₁ η₂ ≤ η₁ := min_le_left η₁ η₂
        have hBpos0 : (0 : ℝ) ≤ (Bpos.card : ℝ) := Nat.cast_nonneg _
        have hB0 : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
        have hsq : (B.card : ℝ) ^ 2 ≤ 4 * (Bpos.card : ℝ) ^ 2 := by nlinarith
        have hmin_pos : (0 : ℝ) ≤ min η₁ η₂ := le_of_lt (lt_min hη₁ hη₂)
        change (min η₁ η₂ / 4) * (B.card : ℝ) ^ 2 ≤ (((B ×ˢ B).filter (fun p ↦ d p.1 = d p.2)).card : ℝ)
        nlinarith
      · have hneg_maj : B.card ≤ 2 * Bneg.card := by omega
        have hE := hN₂ S hN2S h5 hSG T g b hdisj hinj hdist ⟨c, hc⟩ haff hT h15T hBne hneg_maj
        have hsub : (Bneg ×ˢ Bneg).filter (fun p ↦ d p.1 = d p.2) ⊆
            (B ×ˢ B).filter (fun p ↦ d p.1 = d p.2) :=
          Finset.filter_subset_filter _ (Finset.product_subset_product
            (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hle_cnt : (((Bneg ×ˢ Bneg).filter (fun p ↦ d p.1 = d p.2)).card : ℝ) ≤
            (((B ×ˢ B).filter (fun p ↦ d p.1 = d p.2)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
        have hBnegR : (B.card : ℝ) ≤ 2 * (Bneg.card : ℝ) := by exact_mod_cast hneg_maj
        have hmin : min η₁ η₂ ≤ η₂ := min_le_right η₁ η₂
        have hBneg0 : (0 : ℝ) ≤ (Bneg.card : ℝ) := Nat.cast_nonneg _
        have hB0 : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
        have hsq : (B.card : ℝ) ^ 2 ≤ 4 * (Bneg.card : ℝ) ^ 2 := by nlinarith
        have hmin_pos : (0 : ℝ) ≤ min η₁ η₂ := le_of_lt (lt_min hη₁ hη₂)
        change (min η₁ η₂ / 4) * (B.card : ℝ) ^ 2 ≤ (((B ×ˢ B).filter (fun p ↦ d p.1 = d p.2)).card : ℝ)
        nlinarith
    · change (min η₁ η₂ / 4) * (B.card : ℝ) ^ 2 ≤ (((B ×ˢ B).filter (fun p ↦ d p.1 = d p.2)).card : ℝ)
      rw [Finset.not_nonempty_iff_eq_empty.mp hBne]
      simp
  · refine ⟨1, by norm_num, 1, ?_⟩
    intro S hS _ _ T g b _ hinj hdist hcol haff hT
    rcases hcol with ⟨c, hc⟩
    have h15T : 15 * T.card ≤ S.card ^ 2 :=
      fifteen_mul_card_le_sq hinj (fun e he => (hdist e he).2.2.2) hc haff
    have h15R : (15 : ℝ) * (T.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast h15T
    have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
    have hS2 : (0 : ℝ) < (S.card : ℝ) ^ 2 := by positivity
    have hμ_gt : 1 / 15 < μ := lt_of_not_ge hμ_le
    exfalso
    nlinarith

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
