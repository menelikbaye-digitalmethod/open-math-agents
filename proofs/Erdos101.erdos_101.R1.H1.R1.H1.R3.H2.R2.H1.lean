import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2

/-! Three-color averaging, adapting the four-color count in the merged proof of Erdos101 R2.H1.R2.H1. -/
open EuclideanGeometry
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2.H1 := by
  intro S A hA
  let pa (f : ↥S → Fin 3) (i : Fin 3) : Finset ℝ² :=
    S.filter (fun p => ∃ h : p ∈ S, f ⟨p, h⟩ = i)
  let go (f : ↥S → Fin 3) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ((pa f 0).filter (fun p => p ∈ L)).Nonempty ∧
    ((pa f 1).filter (fun p => p ∈ L)).Nonempty ∧
    ((pa f 2).filter (fun p => p ∈ L)).Nonempty
  let GF (L : AffineSubspace ℝ ℝ²) := Finset.univ.filter (fun f : ↥S → Fin 3 => go f L)
  let HF (f : ↥S → Fin 3) := A.filter (fun L => go f L)
  have hlc : ∀ L ∈ A,
      Fintype.card (↥S → Fin 3) ≤
        27 * (GF L).card := by
    intro L hL
    obtain ⟨x,hx,y,hy,z,hz,a1,a2,a3,rfl,a4⟩ := hA L hL
    let P : Finset ℝ² := {x,y,z}
    have hps : P ⊆ S := by
      intro t ht
      simp only [P,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    have hpl : ∀ q ∈ P, q ∈ line[ℝ,x,y] := by
      simpa [P] using And.intro (left_mem_affineSpan_pair ℝ x y)
        (And.intro (right_mem_affineSpan_pair ℝ x y) a4)
    have hpc : P.card = 3 := by simp [P,a1,a2,a3]
    have hpc' : Fintype.card ↥P = Fintype.card (Fin 3) := by
      rw [Fintype.card_coe, hpc, Fintype.card_fin]
    let e : Fin 3 ≃ ↥P := (Fintype.equivOfCardEq hpc').symm
    let ι : (↥(S \ P) → Fin 3) → (↥S → Fin 3) := fun g x =>
      if hx : (x : ℝ²) ∈ P then e.symm ⟨x, hx⟩
      else g ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hi : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hx := congr_fun h ⟨y.1, hy.1⟩
      simp only [ι, dif_neg hy.2] at hx
      exact hx
    have hg : ∀ g : ↥(S \ P) → Fin 3, go (ι g) (line[ℝ,x,y]) := by
      intro g
      have ht (i : Fin 3) : ((pa (ι g) i).filter (fun t => t ∈ line[ℝ,x,y])).Nonempty := by
        have a6 := (e i).property
        refine ⟨(e i).val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hps a6,hps a6,?_⟩,hpl _ a6⟩⟩
        simp [ι,a6]
      exact ⟨ht 0,ht 1,ht 2⟩
    have hs : Finset.univ.image ι ⊆ GF (line[ℝ,x,y]) := by
      intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg g⟩
    have hle : Fintype.card (↥(S \ P) → Fin 3) ≤
        (GF (line[ℝ,x,y])).card := by
      calc Fintype.card (↥(S \ P) → Fin 3)
          = (Finset.univ : Finset (↥(S \ P) → Fin 3)).card := (Finset.card_univ).symm
        _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hi).symm
        _ ≤ (GF (line[ℝ,x,y])).card := Finset.card_le_card hs
    have had : (S \ P).card + 3 = S.card := by
      rw [← hpc]
      exact Finset.card_sdiff_add_card_eq_card hps
    have hc : Fintype.card (↥S → Fin 3) = 27 * Fintype.card (↥(S \ P) → Fin 3) := by
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← had, pow_add]
      norm_num
      ring
    omega
  have hz :
      A.card * Fintype.card (↥S → Fin 3) ≤
        ∑ f : ↥S → Fin 3, 27 * (HF f).card := by
    calc A.card * Fintype.card (↥S → Fin 3)
        = ∑ _L ∈ A, Fintype.card (↥S → Fin 3) := by simp
      _ ≤ ∑ L ∈ A, 27 * (GF L).card :=
          Finset.sum_le_sum fun L hL => hlc L hL
      _ = 27 * ∑ L ∈ A, (GF L).card := by
          rw [Finset.mul_sum]
      _ = 27 * ∑ f ∈ (Finset.univ : Finset (↥S → Fin 3)), (HF f).card := by
          congr 1
          exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L f => go f L)
      _ = ∑ f : ↥S → Fin 3, 27 * (HF f).card := by
          rw [Finset.mul_sum]
  have he : ∃ f : ↥S → Fin 3, A.card ≤ 27 * (HF f).card := by
    by_contra h
    push Not at h
    have a7 : ∑ f : ↥S → Fin 3, 27 * (HF f).card <
        ∑ _f : ↥S → Fin 3, A.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => h f)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at a7
    rw [mul_comm (Fintype.card _)] at a7
    omega
  obtain ⟨f, hf⟩ := he
  have hd : ∀ i j : Fin 3, i ≠ j → Disjoint (pa f i) (pa f j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p a8 a9 => ?_
    obtain ⟨_, _, b1⟩ := Finset.mem_filter.mp a8
    obtain ⟨_, _, b2⟩ := Finset.mem_filter.mp a9
    exact hij (b1.symm.trans b2)
  refine ⟨pa f 0,pa f 1,pa f 2,Finset.filter_subset ..,Finset.filter_subset ..,Finset.filter_subset ..,
    hd 0 1 (by decide),hd 0 2 (by decide),hd 1 2 (by decide),
    HF f, Finset.filter_subset _ A, hf, ?_⟩
  intro L hL
  exact (Finset.mem_filter.mp hL).2
