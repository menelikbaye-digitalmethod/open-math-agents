import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1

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
-- Line cap from the merged Erdos101 R1.H2.R1.H1.R2 reduction.
theorem collinear_finset_of_subset_line {T : Finset ℝ²} {a b : ℝ²}
    (hT : ∀ p ∈ T, p ∈ line[ℝ, a, b]) : Collinear ℝ (T : Set ℝ²) := by
  have hgen : ∀ U : Finset ℝ², (∀ p ∈ U, p ∈ line[ℝ, a, b]) →
      Collinear ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      simpa using collinear_pair ℝ a b
    | @insert p U hp ih =>
      intro hU
      have hU' := ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))
      have hpL : p ∈ line[ℝ, a, b] := hU p (Finset.mem_insert_self p U)
      have hsub : ({a, b} : Set ℝ²) ⊆ (U : Set ℝ²) ∪ ({a, b} : Set ℝ²) := Set.subset_union_right
      have hmem : p ∈ affineSpan ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) :=
        affineSpan_mono ℝ hsub hpL
      rw [Finset.coe_insert, Set.insert_union]
      exact (collinear_insert_iff_of_mem_affineSpan hmem).mpr hU'
  exact (hgen T hT).subset Set.subset_union_left

/-- Under `NonCollinearFor 5 S`, any line `line[R, a, b]` contains at most four points of `S`. -/
theorem line_card_le_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hcap (T : Set ℝ²) (Finset.coe_subset.mpr (hTsub.trans (Finset.filter_subset ..)))
    T.finite_toSet (by simpa using hTcard)
  exact collinear_finset_of_subset_line fun p hp => (Finset.mem_filter.mp (hTsub hp)).2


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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro n U V W hU hV hW hUV hc
  let S := U ∪ V ∪ W
  let fiber (a : Pair) := S.filter (fun p => p 0 = a.1 0) ∪ S.filter (fun p => p 0 = a.2 0)
  let opts (a : Pair) (z : ℝ²) :=
    S.filter (fun x => x ∈ line[ℝ,a.1,z]) ×ˢ S.filter (fun x => x ∈ line[ℝ,a.2,z])
  let nb (a : Pair) := (fiber a).biUnion (opts a)
  have fcap (a) : (fiber a).card ≤ 8 := (Finset.card_union_le ..).trans
    (Nat.add_le_add (fiber_cap hc _) (fiber_cap hc _))
  have ocap (a z) : (opts a z).card ≤ 16 := by
    dsimp only [opts]
    rw [Finset.card_product]
    exact Nat.mul_le_mul (line_card_le_four hc _ _) (line_card_le_four hc _ _)
  have ncap (a) : (nb a).card ≤ 128 :=
    (Finset.card_biUnion_le_card_mul (fiber a) (opts a) 16 (fun z _ => ocap a z)).trans
      (Nat.mul_le_mul_right 16 (fcap a))
  let all := (U ×ˢ U).biUnion (fun a => (nb a).image (fun b => (a,b)))
  apply le_trans (Finset.card_le_card (t:=all) ?_)
  · apply (Finset.card_biUnion_le_card_mul (U ×ˢ U) _ 128 (fun a _ => Finset.card_image_le.trans (ncap a))).trans
    rw [Finset.card_product]
    simpa [pow_two,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_right 128 (Nat.mul_le_mul hU hU)
  · rintro ⟨a,b⟩ he
    obtain ⟨hab,hvert,_,_,_,z,hz,ha1,hb1,ha2,hb2,hz1,hz2⟩ := Finset.mem_filter.mp he
    obtain ⟨hA,hB⟩ := Finset.mem_product.mp hab
    obtain ⟨x1,x2⟩ := Finset.mem_product.mp hA
    obtain ⟨y1,y2⟩ := Finset.mem_product.mp hB
    have e1 : b.1 ≠ a.1 := fun he => Finset.disjoint_left.mp hUV x1 (he ▸ y1)
    have e2 : b.2 ≠ a.2 := fun he => Finset.disjoint_left.mp hUV x2 (he ▸ y2)
    rw [AffineSubspace.affineSpan_pair_comm] at hz1 hz2
    have zS : z ∈ S := Finset.mem_union_right _ hz
    have zf : z ∈ fiber a := by
      rcases hvert with h|h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨zS,zcoord e1 h.symm hz1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨zS,zcoord e2 h.symm hz2⟩)
    refine Finset.mem_biUnion.mpr ⟨a,hA,Finset.mem_image.mpr ⟨b, Finset.mem_biUnion.mpr ⟨z,zf,
      Finset.mem_product.mpr ⟨?_,?_⟩⟩,rfl⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ y1),on_line hz1 ha1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ y2),on_line hz2 ha2⟩
