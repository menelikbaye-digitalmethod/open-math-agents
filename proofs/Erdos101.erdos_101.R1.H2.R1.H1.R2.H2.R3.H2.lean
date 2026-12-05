import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3

open EuclideanGeometry
open scoped Classical BigOperators

open OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2 (quadruple_degree_le line_card_le_four)
private abbrev Pair := ℝ² × ℝ²
private abbrev incident (T : Finset ℝ²) (u v : Pair) : Prop :=
  ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
    line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
    z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]

private theorem incident_symm {S u v} (h : incident S u v) : incident S v u := by
  obtain ⟨z, hz, a, b, c, d, e, f, g, h1, h2⟩ := h
  refine ⟨z, hz, a.symm, b.symm, d, c, f, e, ?_, ?_, ?_⟩
  · rwa [AffineSubspace.affineSpan_pair_comm (p₁ := v.1), AffineSubspace.affineSpan_pair_comm (p₁ := v.2)]
  · rwa [AffineSubspace.affineSpan_pair_comm]
  · rwa [AffineSubspace.affineSpan_pair_comm]


private noncomputable def marked (G : Finset Pair) (A C Z : Finset ℝ²) :=
  (G ×ˢ (A ×ˢ C)).filter (fun e => incident Z e.2 e.1)

private theorem mark_card (G A C Z) : (marked G A C Z).card =
    ∑ v ∈ G, ((A ×ˢ C).filter (fun u => incident Z u v)).card := by
  simp only [marked, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

private theorem mark_mem {G A C Z v u} : (v,u) ∈ marked G A C Z ↔
    v ∈ G ∧ u ∈ A ×ˢ C ∧ incident Z u v := by
  simp only [marked,Finset.mem_filter,Finset.mem_product,and_assoc]

private noncomputable def linePairs (S : Finset ℝ²) (z : ℝ²) (v : Pair) :=
  (S.filter (fun p => p ∈ line[ℝ, v.1, z])) ×ˢ (S.filter (fun p => p ∈ line[ℝ, v.2, z]))

private noncomputable def through (S B : Finset ℝ²) :=
  B.biUnion (fun z => (S ×ˢ S).biUnion (fun v => (linePairs S z v).image (fun u => (v,u))))

private theorem through_bound {S B : Finset ℝ²} (hc : NonCollinearFor 5 (S : Set ℝ²)) :
    (through S B).card ≤ B.card * S.card^2 * 16 := by
  have localBound (z : ℝ²) (v : Pair) :
      ((linePairs S z v).image (fun u => (v,u))).card ≤ 16 := by
    apply Finset.card_image_le.trans
    rw [linePairs, Finset.card_product]
    exact Nat.mul_le_mul (line_card_le_four hc v.1 z) (line_card_le_four hc v.2 z)
  have fiber (z : ℝ²) :
      ((S ×ˢ S).biUnion (fun v => (linePairs S z v).image (fun u => (v,u)))).card ≤
        (S.card * S.card) * 16 := by
    apply Finset.card_biUnion_le.trans
    simpa using Finset.sum_le_sum (s := S ×ˢ S) (fun v _ => localBound z v)
  apply Finset.card_biUnion_le.trans
  convert Finset.sum_le_sum (s := B) (fun z _ => fiber z) using 1
  simp [pow_two, mul_assoc]

private theorem on_line {x y z : ℝ²} (hz : z ∈ line[ℝ,x,y]) (hne : z ≠ y) :
    x ∈ line[ℝ,y,z] := by
  have h : line[ℝ,y,z] = line[ℝ,x,y] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ x y) hz hne.symm
  rw [h]
  exact left_mem_affineSpan_pair ℝ x y

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3.H2 := by
  intro n c hc S A B C D Z hS hcap hA hB hC hD hZ G hG htotal
  let E := marked G A C Z
  have total : c*(n:ℝ)^3 ≤ E.card := by simpa only [E,mark_card,incident] using htotal
  have ssub {X Y : Finset ℝ²} (hx : X ⊆ S) (hy : Y ⊆ S) : X ×ˢ Y ⊆ S ×ˢ S :=
    fun p hp => Finset.mem_product.mpr ⟨hx (Finset.mem_product.mp hp).1,hy (Finset.mem_product.mp hp).2⟩
  have mono {u v} (h : incident Z u v) : incident S u v := by
    obtain ⟨z,hz,rest⟩ := h
    exact ⟨z,hZ hz,rest⟩
  have side (X Y : Finset ℝ²) (hx : X ⊆ S) (hy : Y ⊆ S) :
      (marked (X ×ˢ Y) S S S).card ≤ X.card * Y.card * (4*S.card) := by
    rw [mark_card]
    simpa using Finset.sum_le_sum (s:=X ×ˢ Y) (fun v hv => quadruple_degree_le hcap (ssub hx hy hv))
  have right : E.card ≤ B.card*D.card*(4*S.card) := by
    apply (Finset.card_le_card (t:=marked (B ×ˢ D) S S S) ?_).trans (side B D hB hD)
    rintro ⟨v,u⟩ he
    obtain ⟨hv,hu,h⟩ := mark_mem.mp he
    exact mark_mem.mpr ⟨hG hv,ssub hA hC hu,mono h⟩
  have left : E.card ≤ A.card*C.card*(4*S.card) := by
    apply (Finset.card_le_card_of_injOn (t:=marked (A ×ˢ C) S S S) Prod.swap ?_ Prod.swap_injective.injOn).trans
      (side A C hA hC)
    rintro ⟨v,u⟩ he
    obtain ⟨hv,hu,h⟩ := mark_mem.mp he
    exact mark_mem.mpr ⟨hu,ssub hB hD (hG hv),incident_symm (mono h)⟩
  have center : E.card ≤ Z.card * S.card^2 * 16 := by
    apply (Finset.card_le_card (t:=through S Z) ?_).trans (through_bound hcap)
    rintro ⟨v,u⟩ he
    obtain ⟨hv,hu,z,hz,_,_,_,hzv1,_,hzv2,_,hz1,hz2⟩ := mark_mem.mp he
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hu
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_biUnion.mpr ⟨v,ssub hB hD (hG hv),
      Finset.mem_image.mpr ⟨u,Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hA h1,on_line hz1 hzv1⟩,Finset.mem_filter.mpr ⟨hC h2,on_line hz2 hzv2⟩⟩,rfl⟩⟩⟩
  have get (x : ℕ) (h : E.card ≤ x * n^2 * 16) : c/16*n ≤ (x:ℝ) := by
    by_cases hn : n=0
    · simp [hn]
    have hn' : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have he : (E.card:ℝ) ≤ x*(n:ℝ)^2*16 := by exact_mod_cast h
    by_contra! ht
    nlinarith [mul_lt_mul_of_pos_right ht (sq_pos_of_pos hn')]
  have endpoint (x y : ℕ) (h : E.card ≤ x*y*(4*S.card)) (hy : y ≤ n) : c/16*n ≤ (x:ℝ) := by
    apply get
    calc _ ≤ x*y*(4*S.card) := h
         _ ≤ x*n*(16*n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hy) (Nat.mul_le_mul (by decide) hS)
         _ = _ := by ring
  exact ⟨endpoint _ _ left ((Finset.card_le_card hC).trans hS),
    endpoint _ _ right ((Finset.card_le_card hD).trans hS),
    endpoint _ _ (by simpa [Nat.mul_comm C.card A.card] using left) ((Finset.card_le_card hA).trans hS),
    endpoint _ _ (by simpa [Nat.mul_comm D.card B.card] using right) ((Finset.card_le_card hB).trans hS),
    get _ (center.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS 2))))⟩
