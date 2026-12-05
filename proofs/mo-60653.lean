import OMAStatements.S_mo_60653
import Mathlib
open OMA.S_mo_60653 Set
private noncomputable def row (a j : ℕ) := (pos (0,j), pos (a-1,j))
private noncomputable def spine (c : ℕ) := (pos (0,0), pos (0,c-1))
private theorem betweenPts (i j t : ℕ) (h : i ≤ t) : pos (i,j) ∈ segment ℝ (pos (0,j)) (pos (t,j)) := by
  by_cases ht : t = 0
  · subst t; simp_all
  · have hp : (0:ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
    refine ⟨1-(i:ℝ)/t, (i:ℝ)/t, sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast h)), by positivity, by ring, ?_⟩
    ext q; fin_cases q <;> simp [pos] <;> field_simp <;> ring
private theorem onSpine (j t : ℕ) (h : j ≤ t) : pos (0,j) ∈ segment ℝ (pos (0,0)) (pos (0,t)) := by
  by_cases ht : t = 0
  · subst t; simp_all
  · have hp : (0:ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht
    refine ⟨1-(j:ℝ)/t, (j:ℝ)/t, sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast h)), by positivity, by ring, ?_⟩
    ext q; fin_cases q <;> simp [pos] <;> field_simp <;> ring
private theorem lenR (a j : ℕ) : dist (row a j).1 (row a j).2 = (a-1 : ℕ) := by
  simp [row,pos, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
private theorem lenS (c : ℕ) : dist (spine c).1 (spine c).2 = (c-1 : ℕ) := by
  simp [spine,pos, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
private theorem segConn (x y : Plane) : IsConnected (segment ℝ x y) := by
  apply Convex.isConnected (convex_segment x y)
  exact ⟨x, left_mem_segment ..⟩
theorem OMA.solution : type_of% @OMA.S_mo_60653.main := by
  classical
  intro l b k a c n hk hkl ha hal hc hcb hn
  let r := (Finset.range c).image (row a)
  let e := insert (spine c) r
  have hr : (∑ p ∈ r, dist p.1 p.2) ≤ ((a-1 : ℕ) : ℝ)*c := calc
    _ ≤ ∑ j ∈ Finset.range c, dist (row a j).1 (row a j).2 := Finset.sum_image_le_of_nonneg (by intros; positivity)
    _ = _ := by simp [lenR, mul_comm]
  have cost : (∑ p ∈ e, dist p.1 p.2) ≤ n := by
    dsimp only [e]
    by_cases he : spine c ∈ r
    · rw [Finset.insert_eq_of_mem he]; linarith [Nat.cast_nonneg (α := ℝ) (c-1)]
    · rw [Finset.sum_insert he,lenS]; linarith
  let seg := fun p : Plane × Plane => segment ℝ p.1 p.2
  have conn : ∀ u : Finset (Plane × Plane), u ⊆ r → IsConnected (⋃ p ∈ ((insert (spine c) u : Finset _) : Set _), seg p) := by
    intro u; induction u using Finset.induction_on with
    | empty => intro _; simpa [seg] using segConn (spine c).1 (spine c).2
    | @insert p u hp ih =>
      intro hs
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hs (Finset.mem_insert_self p u))
      rw [Finset.insert_comm, Finset.coe_insert, Set.biUnion_insert]
      apply IsConnected.union
      · refine ⟨pos (0,j), left_mem_segment .., ?_⟩
        apply Set.mem_iUnion₂.mpr
        exact ⟨spine c, Finset.mem_insert_self .., onSpine j (c-1) (by have := Finset.mem_range.mp hj; omega)⟩
      · exact segConn _ _
      · exact ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
  have sub : (box a c).powersetCard k ⊆ ((box l b).powersetCard k).filter (fun s => feasible s n) := by
    intro s hs
    obtain ⟨hsub,hsize⟩ := Finset.mem_powersetCard.mp hs
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨hsub.trans (Finset.product_subset_product (Finset.range_mono hal) (Finset.range_mono hcb)),hsize⟩, e,cost,conn r (by rfl), ?_⟩
    intro x hx
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp (hsub hx)
    apply Set.mem_iUnion₂.mpr
    exact ⟨row a x.2, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj), betweenPts x.1 x.2 (a-1) (by have := Finset.mem_range.mp hi; omega)⟩
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := Finset.card_le_card sub
  rw [Finset.card_powersetCard,show (box a c).card = a*c by simp [box]] at hh
  exact_mod_cast hh
