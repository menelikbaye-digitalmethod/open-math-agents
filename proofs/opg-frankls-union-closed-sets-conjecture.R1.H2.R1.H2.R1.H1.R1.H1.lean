import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H2.R1.H1.R1.H1`

Constructs an explicit transposition `σ : Equiv.Perm (Fin 3)` sending `J` to `{0}` (if `J.card = 1`)
or `{0, 1}` (if `J.card = 2`), re-indexes `x' = x ∘ σ⁻¹`, verifies the transformed trace image is
`insert univ (J.map σ).powerset`, and decodes the traces `∅`, `{0}`, and `{2}` to obtain `Y ∈ F`,
`3 ≤ Y.card`, `Disjoint Y (univ.map x')`, `insert (x' 0) Y ∈ F`, and `insert (x' 2) Y ∉ F`.
-/

theorem OMA.solution :
    OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro α _ F hcard x Y J hJ hfib
  have hperm : ∃ σ : Equiv.Perm (Fin 3),
      J.map σ.toEmbedding = {0} ∨ J.map σ.toEmbedding = {0, 1} := by
    rcases hJ with hJ1 | hJ2
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hJ1
      refine ⟨Equiv.swap a 0, Or.inl ?_⟩
      rw [Finset.map_singleton, Equiv.coe_toEmbedding, Equiv.swap_apply_left]
    · have hJc : Jᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, hJ2]
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hJc
      refine ⟨Equiv.swap c 2, Or.inr ?_⟩
      ext i
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      have hmem : ∀ k : Fin 3, k ∈ J ↔ k ≠ c := by
        intro k
        have h1 : k ∈ Jᶜ ↔ k = c := by rw [hc, Finset.mem_singleton]
        rw [Finset.mem_compl] at h1
        exact not_iff_not.mp (by simpa using h1)
      have hmem01 : ∀ y : Fin 3, y ≠ 2 → y ∈ ({0, 1} : Finset (Fin 3)) := by decide
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hkc : k ≠ c := (hmem k).mp hk
        have hne2 : Equiv.swap c 2 k ≠ 2 := by
          intro h2
          apply hkc
          exact (Equiv.swap c 2).injective (h2.trans (Equiv.swap_apply_left c 2).symm)
        exact hmem01 _ hne2
      · intro hi
        refine ⟨Equiv.swap c 2 i, ?_, Equiv.swap_apply_self c 2 i⟩
        rw [hmem]
        intro hEq
        have hi2 : i = 2 := by
          have := congrArg (Equiv.swap c 2) hEq
          simpa using this
        rw [hi2] at hi
        exact absurd hi (by decide)
  obtain ⟨σ, hσ⟩ := hperm
  let x' : Fin 3 ↪ α := σ.symm.toEmbedding.trans x
  have hmap : Finset.univ.map x' = Finset.univ.map x := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and, x', Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ.symm i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, by simp⟩
  have htr_map : ∀ S : Finset α,
      Finset.univ.filter (fun i : Fin 3 => x' i ∈ S) =
        (Finset.univ.filter (fun i : Fin 3 => x i ∈ S)).map σ.toEmbedding := by
    intro S
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, x', Function.Embedding.trans_apply]
    constructor
    · intro hi
      exact ⟨σ.symm i, hi, σ.apply_symm_apply i⟩
    · rintro ⟨j, hj, rfl⟩
      simpa using hj
  have himg_eq :
      ((F.filter (fun S => S \ Finset.univ.map x' = Y)).image
        (fun S => Finset.univ.filter (fun i => x' i ∈ S))) =
      insert Finset.univ (J.map σ.toEmbedding).powerset := by
    have hcomp :
        ((F.filter (fun S => S \ Finset.univ.map x' = Y)).image
          (fun S => Finset.univ.filter (fun i => x' i ∈ S))) =
        (((F.filter (fun S => S \ Finset.univ.map x = Y)).image
          (fun S => Finset.univ.filter (fun i => x i ∈ S))).image (Finset.map σ.toEmbedding)) := by
      rw [hmap, Finset.image_image]
      refine Finset.image_congr fun S _ => ?_
      exact htr_map S
    rw [hcomp, hfib, Finset.image_insert]
    have huniv : (Finset.univ : Finset (Fin 3)).map σ.toEmbedding = Finset.univ := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true, Equiv.coe_toEmbedding]
      exact ⟨σ.symm i, σ.apply_symm_apply i⟩
    have hpow : J.powerset.image (Finset.map σ.toEmbedding) = (J.map σ.toEmbedding).powerset := by
      ext K
      simp only [Finset.mem_image, Finset.mem_powerset]
      constructor
      · rintro ⟨A, hA, rfl⟩
        exact Finset.map_subset_map.mpr hA
      · intro hK
        refine ⟨K.map σ.symm.toEmbedding, ?_, ?_⟩
        · intro j hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
          obtain ⟨j', hj', heq⟩ := Finset.mem_map.mp (hK hi)
          have hjj' : σ.symm i = j' := by
            have h1 : σ j' = i := heq
            rw [← h1, σ.symm_apply_apply]
          simpa [Equiv.coe_toEmbedding, hjj'] using hj'
        · ext i
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨j, ⟨k, hk, rfl⟩, rfl⟩
            simpa using hk
          · intro hi
            exact ⟨σ.symm i, ⟨i, hi, rfl⟩, σ.apply_symm_apply i⟩
    rw [huniv, hpow]
  have hcanon :
      ((F.filter (fun S => S \ Finset.univ.map x' = Y)).image
        (fun S => Finset.univ.filter (fun i => x' i ∈ S))) =
          insert Finset.univ ({0} : Finset (Fin 3)).powerset ∨
      ((F.filter (fun S => S \ Finset.univ.map x' = Y)).image
        (fun S => Finset.univ.filter (fun i => x' i ∈ S))) =
          insert Finset.univ ({0, 1} : Finset (Fin 3)).powerset := by
    rcases hσ with h0 | h01
    · left; rw [himg_eq, h0]
    · right; rw [himg_eq, h01]
  have hempty_mem : (∅ : Finset (Fin 3)) ∈
      (F.filter (fun S => S \ Finset.univ.map x' = Y)).image
        (fun S => Finset.univ.filter (fun i => x' i ∈ S)) := by
    rw [himg_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _))
  obtain ⟨S₀, hS₀f, hS₀tr⟩ := Finset.mem_image.mp hempty_mem
  obtain ⟨hS₀F, hS₀diff⟩ := Finset.mem_filter.mp hS₀f
  have hdisj : Disjoint Y (Finset.univ.map x') := hS₀diff ▸ Finset.sdiff_disjoint
  have hS₀eq : S₀ = Y := by
    rw [← hS₀diff]
    ext a
    simp only [Finset.mem_sdiff, iff_self_and]
    intro ha haT
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp haT
    have hi : i ∈ Finset.univ.filter (fun i : Fin 3 => x' i ∈ S₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha⟩
    rw [hS₀tr] at hi
    exact Finset.notMem_empty i hi
  have hY : Y ∈ F := hS₀eq ▸ hS₀F
  have hzero_mem : ({0} : Finset (Fin 3)) ∈
      (F.filter (fun S => S \ Finset.univ.map x' = Y)).image
        (fun S => Finset.univ.filter (fun i => x' i ∈ S)) := by
    rcases hcanon with h0 | h01
    · rw [h0]; decide
    · rw [h01]; decide
  obtain ⟨S₁, hS₁f, hS₁tr⟩ := Finset.mem_image.mp hzero_mem
  obtain ⟨hS₁F, hS₁diff⟩ := Finset.mem_filter.mp hS₁f
  have hS₁eq : S₁ = insert (x' 0) Y := by
    ext a
    by_cases haT : a ∈ Finset.univ.map x'
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp haT
      have h1 : x' i ∈ S₁ ↔ i = 0 := by
        have hm := Finset.ext_iff.mp hS₁tr i
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using hm
      have hnotY : x' i ∉ Y :=
        Finset.disjoint_right.mp hdisj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      simp only [h1, Finset.mem_insert, hnotY, or_false]
      exact ⟨fun h => h ▸ rfl, fun h => x'.injective h⟩
    · have hne0 : a ≠ x' 0 := fun h =>
        haT (h ▸ Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩)
      have h1 : a ∈ Y ↔ a ∈ S₁ := by
        rw [← hS₁diff, Finset.mem_sdiff]
        exact ⟨fun h => h.1, fun h => ⟨h, haT⟩⟩
      simp only [Finset.mem_insert, hne0, false_or, h1]
  have hin0 : insert (x' 0) Y ∈ F := hS₁eq ▸ hS₁F
  have hY3 : 3 ≤ Y.card := by
    have hYne12 := hcard Y hY
    have hYne0 : Y.card ≠ 0 := by
      intro h0
      have hYe : Y = ∅ := Finset.card_eq_zero.mp h0
      have h1 : (insert (x' 0) Y).card = 1 := by simp [hYe]
      exact (hcard _ hin0).1 h1
    omega
  have hnot2 : insert (x' 2) Y ∉ F := by
    intro h2F
    have hdiff2 : insert (x' 2) Y \ Finset.univ.map x' = Y := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | haY, haT⟩
        · exact absurd (Finset.mem_map.mpr ⟨2, Finset.mem_univ 2, rfl⟩) haT
        · exact haY
      · intro haY
        exact ⟨Or.inr haY, Finset.disjoint_left.mp hdisj haY⟩
    have htr2 : Finset.univ.filter (fun i : Fin 3 => x' i ∈ insert (x' 2) Y) = {2} := by
      ext i
      have hnotY : x' i ∉ Y :=
        Finset.disjoint_right.mp hdisj (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hnotY, or_false,
        Finset.mem_singleton]
      exact ⟨fun h => x'.injective h, fun h => h ▸ rfl⟩
    have hmem2 : ({2} : Finset (Fin 3)) ∈
        (F.filter (fun S => S \ Finset.univ.map x' = Y)).image
          (fun S => Finset.univ.filter (fun i => x' i ∈ S)) :=
      Finset.mem_image.mpr ⟨insert (x' 2) Y, Finset.mem_filter.mpr ⟨h2F, hdiff2⟩, htr2⟩
    rcases hcanon with h0 | h01
    · rw [h0] at hmem2; exact absurd hmem2 (by decide)
    · rw [h01] at hmem2; exact absurd hmem2 (by decide)
  exact ⟨x', hmap, hY, hY3, hdisj, hin0, hnot2, hcanon⟩
