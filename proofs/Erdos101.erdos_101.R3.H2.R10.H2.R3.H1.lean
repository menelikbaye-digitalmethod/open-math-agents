import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R3

/-! Support selection and secant counting following @bennybuoy, #81097. -/
open EuclideanGeometry
open scoped Classical Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3.H1 := by
  classical
  intro B U cap gen
  choose a ha b hb c hc d hd h using gen
  let S (p : ℝ²) := if hp : p ∈ U then {a p hp,b p hp,c p hp,d p hp} else (∅ : Finset ℝ²)
  refine ⟨S,?_,?_⟩
  · intro p hp
    simp only [S,dif_pos hp]
    refine ⟨?_,?_,_,by simp,_,by simp,_,by simp,_,by simp,h p hp⟩
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact ha _ _
      · exact hb _ _
      · exact hc _ _
      · exact hd _ _
    · exact (Finset.card_insert_le ..).trans (by
        have h1 := Finset.card_insert_le (b p hp) ({c p hp,d p hp} : Finset ℝ²)
        have h2 := Finset.card_insert_le (c p hp) ({d p hp} : Finset ℝ²)
        simp only [Finset.card_singleton] at h2
        omega)
  · intro x
    let K (y : ℝ²) := if y = x then ∅ else U.filter fun p => p ∈ line[ℝ,x,y]
    by_cases hx : x ∈ B
    · have sub : (U.filter fun p => x ∈ S p) ⊆ B.biUnion K := by
        intro p hmem
        obtain ⟨hp,hxS⟩ := Finset.mem_filter.mp hmem
        simp only [S,dif_pos hp,Finset.mem_insert,Finset.mem_singleton] at hxS
        obtain ⟨hab,hcd,_,hp1,hp2⟩ := h p hp
        rcases hxS with rfl|rfl|rfl|rfl
        · exact Finset.mem_biUnion.mpr ⟨_,hb p hp,by simpa [K,Ne.symm hab,hp] using hp1⟩
        · exact Finset.mem_biUnion.mpr ⟨_,ha p hp,by simpa [K,hab,hp,Set.pair_comm (b p hp) (a p hp)] using hp1⟩
        · exact Finset.mem_biUnion.mpr ⟨_,hd p hp,by simpa [K,Ne.symm hcd,hp] using hp2⟩
        · exact Finset.mem_biUnion.mpr ⟨_,hc p hp,by simpa [K,hcd,hp,Set.pair_comm (d p hp) (c p hp)] using hp2⟩
      rw [mul_comm]
      apply (Finset.card_le_card sub).trans
      apply Finset.card_biUnion_le_card_mul
      intro y hy
      by_cases he : y = x
      · simp [K,he]
      · simpa [K,he] using cap x hx y hy (Ne.symm he)
    · have he : (U.filter fun p => x ∈ S p) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hmem
        obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hmem
        simp only [S,dif_pos hp,Finset.mem_insert,Finset.mem_singleton] at hs
        rcases hs with rfl|rfl|rfl|rfl
        · exact hx (ha p hp)
        · exact hx (hb p hp)
        · exact hx (hc p hp)
        · exact hx (hd p hp)
      simp [he]
