import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R1

/-!
# Popular marked points on four-point lines

Through a fixed marked point, each line is determined by one more point of the
configuration. Summing the resulting fiber bound over the exterior points
of large and small multiplicity gives the quantitative alternative.
-/

-- Credit: @dotneet

open Finset EuclideanGeometry
open scoped Affine

private theorem marked_fiber_bound (V : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
    (lines : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (m : AffineSubspace ℝ ℝ² → ℝ²) (mark : ∀ L ∈ B, m L ∈ V ∧ m L ∈ L) (p : ℝ²) :
    (B.filter (fun L => m L=p)).card ≤ V.card := by
  classical
  apply (Finset.card_le_card (t:=V.image (fun q => line[ℝ,p,q])) ?_).trans Finset.card_image_le
  intro L hL
  obtain ⟨mem,hm⟩ := Finset.mem_filter.mp hL
  have hp : p∈L := hm ▸ (mark L mem).2
  obtain ⟨⟨u,hu,v,hv,ne,eq⟩,_⟩ := lines L mem
  rw [← eq] at hp ⊢
  by_cases h : p=u
  · exact Finset.mem_image.mpr ⟨v,hv,by rw [h]⟩
  · exact Finset.mem_image.mpr ⟨u,hu,affineSpan_pair_eq_of_mem_of_mem_of_ne hp (left_mem_affineSpan_pair _ _ _) h⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R1.H1 := by
  intro δ hδ
  classical
  let a := δ/3
  refine ⟨a,by dsimp [a]; positivity,?_⟩
  intro V S B dense lines m marked
  let N : ℝ := V.card
  let d (p : ℝ²) := (B.filter (fun L => m L=p)).card
  let T := V.filter (fun p => p∉S ∧ a*N≤(d p:ℝ))
  have sub : T⊆V := Finset.filter_subset _ _
  by_cases hi : a*N^2 ≤ (B.filter (fun L => m L∈S)).card
  · exact Or.inl hi
  right
  refine ⟨T,sub,Finset.disjoint_left.mpr (fun p h => (Finset.mem_filter.mp h).2.1),?_,
    fun p h => (Finset.mem_filter.mp h).2.2⟩
  change a*N≤(T.card:ℝ)
  have hN0 : 0≤N := by dsimp [N]; positivity
  have hN : 0<N := by
    by_contra! hn
    have hz : N=0 := by linarith
    simp [hz] at hi
  by_contra! ht
  have mass : (B.card:ℝ) = ∑ p∈V, (d p:ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s:=B) (t:=V) (f:=m)
      (fun L h => (marked L h).1))
  have small : (∑ p∈V, if p∈S then (d p:ℝ) else 0)=
      (B.filter (fun L => m L∈S)).card := by
    rw [← Finset.sum_filter]
    have eq : B.filter (fun L => m L ∈ V.filter (fun p => p∈S))=B.filter (fun L => m L∈S) := by
      ext L
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h,_,hS⟩; exact ⟨h,hS⟩
      · rintro ⟨h,hS⟩; exact ⟨h,(marked L h).1,hS⟩
    have h := Finset.sum_card_fiberwise_eq_card_filter B (V.filter (fun p => p∈S)) m
    rw [eq] at h
    exact_mod_cast h
  have big : (∑ p∈V, if p∈T then N else 0)=(T.card:ℝ)*N := by
    rw [← Finset.sum_filter]
    have h : V.filter (fun p => p∈T)=T := by ext p; simp [and_iff_right_of_imp (fun h => sub h)]
    rw [h]; simp
  have each (p) (hp : p∈V) :
      (d p:ℝ) ≤ (if p∈S then (d p:ℝ) else 0)+a*N+(if p∈T then N else 0) := by
    have ha : 0≤a*N := mul_nonneg (by dsimp [a]; positivity) hN0
    by_cases ps : p∈S
    · simp only [if_pos ps]; split <;> linarith
    · simp only [if_neg ps, zero_add]
      by_cases pt : p∈T
      · rw [if_pos pt]
        have lim : (d p:ℝ)≤N := by
          dsimp [d,N]
          exact_mod_cast marked_fiber_bound V B lines m marked p
        linarith
      · rw [if_neg pt,add_zero]
        have hn : ¬a*N≤(d p:ℝ) := fun hx => pt (Finset.mem_filter.mpr ⟨hp,ps,hx⟩)
        linarith
  have count := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, small, big, ← mass] at count
  simp only [Finset.sum_const, nsmul_eq_mul] at count
  change (B.card:ℝ) ≤ ((B.filter (fun L => m L∈S)).card:ℝ)+N*(a*N)+(T.card:ℝ)*N at count
  change δ*N^2≤(B.card:ℝ) at dense
  have less := mul_lt_mul_of_pos_right ht hN
  dsimp [a] at hi count less
  nlinarith
