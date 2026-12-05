import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1_H1_R1

/-! Bound the axis-aligned lines by projecting their coordinate values.
The coordinate-fiber argument is adapted from the merged vertical elimination
proof of Erdos101.erdos_101.R2.H1.R2.H2.R1.H1. -/

open EuclideanGeometry Finset
open scoped Classical

private lemma axis_line_eq {p q : ℝ²} (i : Fin 2) (hpq : p ≠ q) (he : p i = q i) :
    (line[ℝ,p,q] : Set ℝ²) = {u : ℝ² | u i = p i} := by
  let j := i.rev
  have cases' (k : Fin 2) : k = i ∨ k = j := by
    fin_cases i <;> fin_cases k <;> decide
  have hj : q j - p j ≠ 0 := by
    intro h
    apply hpq
    ext k
    rcases cases' k with rfl | rfl
    · exact he
    · exact (sub_eq_zero.mp h).symm
  ext u
  rw [SetLike.mem_coe,mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,rfl⟩
    change (AffineMap.lineMap p q t) i = p i
    simp [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,he]
  · intro hu
    change u i = p i at hu
    refine ⟨(u j-p j)/(q j-p j),?_⟩
    rw [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add]
    ext k
    change (u j-p j)/(q j-p j)*(q k-p k)+p k=u k
    rcases cases' k with rfl | rfl
    · rw [← he, sub_self,mul_zero,zero_add,hu]
    · rw [div_mul_cancel₀ _ hj]; ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R1_H1_R1.H3 := by
  classical
  intro C η hη
  obtain ⟨N,hN⟩ := exists_nat_gt (2/η)
  refine ⟨1,by norm_num,N,?_⟩
  intro W B A hn _ _ _ hd hgeom haxis
  exfalso
  let fibers (i : Fin 2) := W.image (fun p => {u : ℝ² | u i = p i})
  have incl : A.image (fun L : AffineSubspace ℝ ℝ² => (L : Set ℝ²)) ⊆ fibers 0 ∪ fibers 1 := by
    intro X hX
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hX
    obtain ⟨p,hp,q,_,hpL,hqL,hpq,halign⟩ := haxis L hL
    have hline : line[ℝ,p,q] = L := by
      obtain ⟨⟨r,_,s,_,_,heq⟩,_⟩ := (hgeom L hL).1
      rw [← heq] at hpL hqL ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq
    rcases halign with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨p,hp,by rw [← hline,axis_line_eq 0 hpq h]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p,hp,by rw [← hline,axis_line_eq 1 hpq h]⟩)
  have h := (card_le_card incl).trans (card_union_le (fibers 0) (fibers 1))
  rw [card_image_of_injective _ (SetLike.coe_injective)] at h
  have hh : A.card ≤ W.card + W.card := h.trans (Nat.add_le_add card_image_le card_image_le)
  have hsize := hN.trans_le (show (N:ℝ) ≤ W.card by exact_mod_cast hn)
  have hbig := (div_lt_iff₀ hη).mp hsize
  have hp : (0:ℝ) < W.card := (div_pos (by norm_num) hη).trans hsize
  have hh' : (A.card:ℝ) ≤ W.card + (W.card:ℝ) := by exact_mod_cast hh
  nlinarith only [hd,hh',mul_lt_mul_of_pos_right hbig hp]
