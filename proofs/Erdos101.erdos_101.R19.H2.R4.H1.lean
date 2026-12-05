import OMAReductions.R_Erdos101_erdos_101_R19_H2_R4

open EuclideanGeometry Finset
open scoped Classical

private theorem common_pair {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    {d : ℝ} (hd : 0 < d) (ha : 2 ≤ d ^ 2 * A.card) (hb : 0 < B.card)
    (dense : d * A.card * B.card ≤ ∑ b ∈ B, ((A.filter (R · b)).card : ℝ)) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ d ^ 2 / 2 * B.card ≤ ((B.filter fun b => R x b ∧ R y b).card : ℝ) := by
  let G b := A.filter (R · b)
  let f (b : β) : ℝ := (G b).card
  let C (p : α × α) := B.filter fun b => R p.1 b ∧ R p.2 b
  have hb' : (0 : ℝ) < B.card := by exact_mod_cast hb
  have ha' : (0 : ℝ) < A.card := by by_contra! h; norm_num [le_antisymm h (Nat.cast_nonneg _)] at ha
  change d * A.card * B.card ≤ ∑ b ∈ B, f b at dense
  have hsq : d ^ 2 * A.card ^ 2 * B.card ≤ ∑ b ∈ B, f b ^ 2 :=
    le_of_mul_le_mul_left (a := (B.card : ℝ))
      (by nlinarith [(pow_le_pow_left₀ (by positivity) dense 2).trans sq_sum_le_card_mul_sum_sq]) hb'
  have hdeg : ∑ b ∈ B, f b ≤ A.card * B.card :=
    (sum_le_sum (g := fun _ => (A.card : ℝ)) fun b _ => by dsimp [f, G]; exact_mod_cast card_filter_le A _).trans_eq
      (by simp [mul_comm])
  have exchange : ∑ p ∈ A.offDiag, ((C p).card : ℝ) = ∑ b ∈ B, f b ^ 2 - ∑ b ∈ B, f b := by
    rw [← sum_sub_distrib]
    let RR (p : α × α) (b : β) := R p.1 b ∧ R p.2 b
    have decomp (b : β) : (((G b).offDiag.card : ℕ) : ℝ) = f b ^ 2 - f b := by
      rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; simp [f, sq]
    have natEq : ∑ p ∈ A.offDiag, (C p).card = ∑ b ∈ B, (G b).offDiag.card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A.offDiag) (t := B) RR).trans
        (sum_congr rfl fun b _ => congrArg card (by ext; simp only [bipartiteBelow, mem_filter, mem_offDiag, G, RR]; tauto))
    have realEq := congrArg (Nat.cast (R := ℝ)) natEq
    push_cast at realEq; simpa only [decomp] using realEq
  have hA2 : 2 ≤ A.card := by
    by_contra! hh
    have hd1 : d ≤ 1 := by nlinarith [mul_pos ha' hb']
    nlinarith [sq_nonneg (1 - d), mul_nonneg (by nlinarith : 0 ≤ 1 - d ^ 2) ha'.le,
      (by exact_mod_cast (by omega : A.card ≤ 1) : (A.card : ℝ) ≤ 1)]
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hA2
  by_contra! no
  have small := sum_lt_sum_of_nonempty ⟨(x, y), mem_offDiag.2 ⟨hx, hy, hxy⟩⟩ fun p hp =>
    no p.1 (mem_offDiag.1 hp).1 p.2 (mem_offDiag.1 hp).2.1 (mem_offDiag.1 hp).2.2
  have hcard : (A.offDiag.card : ℝ) ≤ A.card ^ 2 := by
    rw [offDiag_card, sq]; exact_mod_cast Nat.sub_le _ _
  simp only [sum_const, nsmul_eq_mul] at small
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (mul_nonneg ha'.le hb'.le),
    mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ d ^ 2 / 2 * B.card)]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R4.H1 := fun c hc => by
  let e := c ^ 2 / 2
  have he : 0 < e := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / c ^ 2) (2 / e ^ 2))
  refine ⟨e ^ 2 / 2, by positivity, N, fun S T hsize hT hdense => ?_⟩
  have hm : max (2 / c ^ 2) (2 / e ^ 2) < (S.card : ℝ) := hN.trans_le (by exact_mod_cast hsize)
  have h1 := (div_lt_iff₀ (sq_pos_of_pos hc)).1 ((le_max_left _ _).trans_lt hm)
  have h2 := (div_lt_iff₀ (sq_pos_of_pos he)).1 ((le_max_right _ _).trans_lt hm)
  have hpos : 0 < S.card := by
    exact_mod_cast lt_trans (by positivity : (0 : ℝ) < 2 / c ^ 2) ((le_max_left _ _).trans_lt hm)
  let R (x : ℝ²) (v : ℝ² × ℝ²) := ({x, v.1, v.2} : Finset ℝ²) ∈ T
  have ht : T.card ≤ ∑ v ∈ S ×ˢ S, (S.filter (R · v)).card :=
    ((card_le_card (t := ((S ×ˢ S ×ˢ S).filter fun v => R v.1 v.2).image fun v => ({v.1, v.2.1, v.2.2} : Finset ℝ²))
      fun F hF => by
        obtain ⟨hs, h3⟩ := mem_powersetCard.1 (hT hF)
        obtain ⟨x, y, z, -, -, -, rfl⟩ := card_eq_three.1 h3
        exact mem_image.2 ⟨(x, y, z), mem_filter.2 ⟨mem_product.2 ⟨hs (by simp), mem_product.2 ⟨hs (by simp), hs (by simp)⟩⟩, hF⟩, rfl⟩
      ).trans card_image_le).trans_eq (by simp only [card_filter, sum_product_right])
  have hd1 : c * S.card * (S ×ˢ S).card ≤ ∑ v ∈ S ×ˢ S, ((S.filter (R · v)).card : ℝ) := by
    simpa [card_product, pow_succ, mul_assoc] using hdense.trans (by exact_mod_cast ht)
  obtain ⟨x0, hx0, x1, hx1, hxx, hpair⟩ := common_pair S (S ×ˢ S) R hc (by linarith)
    (by simp [card_product, hpos]) (by convert! hd1 using 1; congr!)
  let Q (y z : ℝ²) := R x0 (y, z) ∧ R x1 (y, z)
  have hd2 : e * S.card * S.card ≤ ∑ z ∈ S, ((S.filter (Q · z)).card : ℝ) := by
    have hh : e * (S ×ˢ S).card ≤ (((S ×ˢ S).filter fun yz => Q yz.1 yz.2).card : ℝ) := by convert! hpair using 1; congr!
    rw [show ((S ×ˢ S).filter fun yz => Q yz.1 yz.2).card = ∑ z ∈ S, (S.filter (Q · z)).card by
      simp only [card_filter, sum_product_right], card_product] at hh
    push_cast at hh; simpa [mul_assoc] using hh
  obtain ⟨y0, hy0, y1, hy1, hyy, hW⟩ := common_pair S S Q he (by linarith) hpos (by convert! hd2 using 1; congr!)
  let W := S.filter fun z => Q y0 z ∧ Q y1 z
  have hwSize : e ^ 2 / 2 * S.card ≤ W.card := by convert! hW using 1; congr!
  have distinct {x y z : ℝ²} (hr : R x (y, z)) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    have sz := (mem_powersetCard.1 (hT hr)).2
    exact ⟨by rintro rfl; simp at sz; have := card_le_two (a := x) (b := z); omega,
      by rintro rfl; rw [show ({x, y, x} : Finset ℝ²) = {x, y} by ext; simp; tauto] at sz; have := card_le_two (a := x) (b := y); omega,
      by rintro rfl; simp at sz; have := card_le_two (a := x) (b := y); omega⟩
  have members {z} (hz : z ∈ W) := (mem_filter.1 hz).2
  obtain ⟨z, hz⟩ : W.Nonempty := card_pos.1 (by exact_mod_cast (show (0 : ℝ) < e ^ 2 / 2 * S.card by positivity).trans_le hwSize)
  have wz := members hz
  exact ⟨x0, x1, y0, y1, W, hx0, hx1, hy0, hy1, hxx, (distinct wz.1.1).1, (distinct wz.2.1).1,
    (distinct wz.1.2).1, (distinct wz.2.2).1, hyy, filter_subset ..,
    fun h => (distinct (members h).1.1).2.1 rfl, fun h => (distinct (members h).1.2).2.1 rfl,
    fun h => (distinct (members h).1.1).2.2 rfl, fun h => (distinct (members h).2.1).2.2 rfl,
    hwSize, fun z hz => ⟨(members hz).1.1, (members hz).2.1, (members hz).1.2, (members hz).2.2⟩⟩
