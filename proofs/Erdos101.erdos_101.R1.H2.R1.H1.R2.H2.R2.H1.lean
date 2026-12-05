import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2

/-! Bound the vertical neighbors of each pair by the two possible vertical fibers. -/
open EuclideanGeometry
open scoped Classical

namespace VerticalElimination

-- The coordinate description is from the merged Erdos101.R1.H2.R1.H1.R1 reduction.
lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 0 = p 0} := by
  have h1 : p 1 ≠ q 1 := by
    intro h1eq
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1eq
  ext z
  constructor
  · intro hz
    have hmem : z -ᵥ p ∈ vectorSpan ℝ ({p, q} : Set ℝ²) := by
      rw [← direction_affineSpan ℝ ({p, q} : Set ℝ²)]
      exact AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    rw [hzp]
    change (t • (p -ᵥ q) +ᵥ p) 0 = p 0
    simp [h0]
  · intro hz
    change z 0 = p 0 at hz
    let t : ℝ := (z 1 - p 1) / (q 1 - p 1)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      ext i
      fin_cases i
      · simp [h0, hz]
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]
        have hsub : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr h1.symm
        dsimp [t]
        field_simp
        ring
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)


end VerticalElimination
open scoped BigOperators
open OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2 (line_card_le_four)
private abbrev Pair := ℝ² × ℝ²
private abbrev incident (T : Finset ℝ²) (u v : Pair) : Prop :=
  ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
    line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
    z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]

private theorem on_line {x y z : ℝ²} (hz : z ∈ line[ℝ,x,y]) (hne : z ≠ y) :
    x ∈ line[ℝ,y,z] := by
  have h : line[ℝ,y,z] = line[ℝ,x,y] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ x y) hz hne.symm
  rw [h]
  exact left_mem_affineSpan_pair ℝ x y


private lemma fiber_cap {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (r : ℝ) :
    (S.filter (fun x => x 0 = r)).card ≤ 4 := by
  let V := S.filter (fun x => x 0 = r)
  by_cases h : ∃ a ∈ V, ∃ b ∈ V, a ≠ b
  · obtain ⟨a,ha,b,hb,hab⟩ := h
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    have heq := VerticalElimination.vertical_line_eq hab (h1.trans h2.symm)
    apply (Finset.card_le_card (t:=S.filter (fun x => x ∈ line[ℝ,a,b])) ?_).trans (line_card_le_four hcap a b)
    intro x hx
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,?_⟩
    change x ∈ (line[ℝ,a,b] : Set ℝ²)
    rw [heq]
    exact (Finset.mem_filter.mp hx).2.trans h1.symm
  · have small : V.card ≤ 1 := Finset.card_le_one_iff.mpr (fun ha hb => by
      by_contra hne
      exact h ⟨_,ha,_,hb,hne⟩)
    exact small.trans (by decide)
private lemma zcoord {x y z : ℝ²} (hxy : x ≠ y) (h : x 0 = y 0) (hz : z ∈ line[ℝ,x,y]) :
    z 0 = y 0 := by
  change z ∈ (line[ℝ,x,y] : Set ℝ²) at hz
  rw [VerticalElimination.vertical_line_eq hxy h] at hz
  exact (show z 0 = x 0 from hz).trans h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2.H1 := by
  intro S hc G hG
  let D (v : Pair) := S.filter (fun x => x 0 = v.1 0) ∪ S.filter (fun x => x 0 = v.2 0)
  let pairs (v : Pair) (z : ℝ²) :=
    (S.filter (fun p => p ∈ line[ℝ,v.1,z])) ×ˢ (S.filter (fun p => p ∈ line[ℝ,v.2,z]))
  let nv (v : Pair) := (S ×ˢ S).filter (fun u => incident S u v ∧ u.1 0 ≠ v.1 0 ∧ u.2 0 ≠ v.2 0)
  have Dbound (v) : (D v).card ≤ 8 :=
    (Finset.card_union_le ..).trans (Nat.add_le_add (fiber_cap hc _) (fiber_cap hc _))
  have size (v z) : (pairs v z).card ≤ 16 := by
    dsimp only [pairs]
    rw [Finset.card_product]
    exact Nat.mul_le_mul (line_card_le_four hc _ _) (line_card_le_four hc _ _)
  have cap (v : Pair) : ((S ×ˢ S).filter (fun u => incident S u v)).card ≤ (nv v).card + 128 := by
    have cover : (S ×ˢ S).filter (fun u => incident S u v) ⊆ nv v ∪ (D v).biUnion (pairs v) := by
      intro u hu
      obtain ⟨hus,hi⟩ := Finset.mem_filter.mp hu
      by_cases both : u.1 0 ≠ v.1 0 ∧ u.2 0 ≠ v.2 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hus,hi,both⟩)
      obtain ⟨z,hz,h1,h2,_,hv1,_,hv2,_,hz1,hz2⟩ := hi
      have hzD : z ∈ D v := by
        by_cases h : u.1 0 = v.1 0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,zcoord h1 h hz1⟩)
        have he : u.2 0 = v.2 0 := by by_contra hh; exact both ⟨h,hh⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,zcoord h2 he hz2⟩)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,hzD,Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hus).1,on_line hz1 hv1⟩,
         Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hus).2,on_line hz2 hv2⟩⟩⟩)
    have b : ((D v).biUnion (pairs v)).card ≤ 128 := by
      apply Finset.card_biUnion_le.trans (le_trans (Finset.sum_le_sum (fun z _ => size v z)) ?_)
      simpa using Nat.mul_le_mul_right 16 (Dbound v)
    exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left b _))
  have cg : G.card ≤ S.card^2 := by simpa [pow_two] using Finset.card_le_card hG
  calc _ ≤ ∑ v ∈ G, ((nv v).card + 128) := Finset.sum_le_sum (fun v _ => cap v)
       _ = (∑ v ∈ G, (nv v).card) + G.card * 128 := by simp [Finset.sum_add_distrib]
       _ ≤ _ := Nat.add_le_add_left (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 128 cg) _
