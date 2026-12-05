import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1_H2_R1_H1_R1
-- Credit: @Oceanswave
/-! Order three distinct points on each positive-slope line by `x`-coordinate (hence strictly in both coordinates) and average over all 3-colorings of `U` to obtain disjoint `W1, W2, W3 ⊆ U` retaining at least `|A| / 27` lines. -/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1_H2_R1_H1_R1.H1 := by
  classical
  intro U A hA
  have hchoose : ∀ L ∈ A,
      ∃ t : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧
        t.1 0 < t.2.1 0 ∧ t.2.1 0 < t.2.2 0 ∧
        t.1 1 < t.2.1 1 ∧ t.2.1 1 < t.2.2 1 ∧
        t.2.2 ∈ line[ℝ, t.1, t.2.1] ∧ line[ℝ, t.1, t.2.1] = L := by
    intro L hL
    obtain ⟨hslope, p₁, hp₁U, p₂, hp₂U, p₃, hp₃U, h12, h13, h23, hLeq, hp₃L⟩ := hA L hL
    have hp₁L : p₁ ∈ L := by rw [hLeq]; exact left_mem_affineSpan_pair ℝ p₁ p₂
    have hp₂L : p₂ ∈ L := by rw [hLeq]; exact right_mem_affineSpan_pair ℝ p₁ p₂
    have hpair : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
        (x 0 < y 0 ∧ x 1 < y 1) ∨ (y 0 < x 0 ∧ y 1 < x 1) := by
      intro x hx y hy hne
      have hpos := hslope x hx y hy hne
      have hxne : x 0 ≠ y 0 := fun h0 => by
        rw [h0, sub_self, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · exact Or.inl ⟨hlt, by nlinarith⟩
      · exact Or.inr ⟨hgt, by nlinarith⟩
    have hfinish : ∀ a b c : EuclideanSpace ℝ (Fin 2),
        a ∈ U → b ∈ U → c ∈ U → a ∈ L → b ∈ L → c ∈ L →
        a 0 < b 0 → b 0 < c 0 → a 1 < b 1 → b 1 < c 1 →
        ∃ t : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          t.1 ∈ U ∧ t.2.1 ∈ U ∧ t.2.2 ∈ U ∧
          t.1 0 < t.2.1 0 ∧ t.2.1 0 < t.2.2 0 ∧
          t.1 1 < t.2.1 1 ∧ t.2.1 1 < t.2.2 1 ∧
          t.2.2 ∈ line[ℝ, t.1, t.2.1] ∧ line[ℝ, t.1, t.2.1] = L := by
      intro a b c haU hbU hcU haL hbL hcL hx1 hx2 hy1 hy2
      have hab : a ≠ b := fun h => by rw [h] at hx1; exact lt_irrefl _ hx1
      have hline : line[ℝ, a, b] = L := by
        rw [hLeq] at haL hbL ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne haL hbL hab
      exact ⟨(a, b, c), haU, hbU, hcU, hx1, hx2, hy1, hy2, by rwa [hline], hline⟩
    rcases hpair p₁ hp₁L p₂ hp₂L h12 with ⟨hx12, hy12⟩ | ⟨hx21, hy21⟩
    · rcases hpair p₂ hp₂L p₃ hp₃L h23 with ⟨hx23, hy23⟩ | ⟨hx32, hy32⟩
      · exact hfinish p₁ p₂ p₃ hp₁U hp₂U hp₃U hp₁L hp₂L hp₃L hx12 hx23 hy12 hy23
      · rcases hpair p₁ hp₁L p₃ hp₃L h13 with ⟨hx13, hy13⟩ | ⟨hx31, hy31⟩
        · exact hfinish p₁ p₃ p₂ hp₁U hp₃U hp₂U hp₁L hp₃L hp₂L hx13 hx32 hy13 hy32
        · exact hfinish p₃ p₁ p₂ hp₃U hp₁U hp₂U hp₃L hp₁L hp₂L hx31 hx12 hy31 hy12
    · rcases hpair p₁ hp₁L p₃ hp₃L h13 with ⟨hx13, hy13⟩ | ⟨hx31, hy31⟩
      · exact hfinish p₂ p₁ p₃ hp₂U hp₁U hp₃U hp₂L hp₁L hp₃L hx21 hx13 hy21 hy13
      · rcases hpair p₂ hp₂L p₃ hp₃L h23 with ⟨hx23, hy23⟩ | ⟨hx32, hy32⟩
        · exact hfinish p₂ p₃ p₁ hp₂U hp₃U hp₁U hp₂L hp₃L hp₁L hx23 hx31 hy23 hy31
        · exact hfinish p₃ p₂ p₁ hp₃U hp₂U hp₁U hp₃L hp₂L hp₁L hx32 hx21 hy32 hy21
  let tr : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun L => if h : L ∈ A then (hchoose L h).choose else (0, 0, 0)
  have htr : ∀ L ∈ A,
      (tr L).1 ∈ U ∧ (tr L).2.1 ∈ U ∧ (tr L).2.2 ∈ U ∧
      (tr L).1 0 < (tr L).2.1 0 ∧ (tr L).2.1 0 < (tr L).2.2 0 ∧
      (tr L).1 1 < (tr L).2.1 1 ∧ (tr L).2.1 1 < (tr L).2.2 1 ∧
      (tr L).2.2 ∈ line[ℝ, (tr L).1, (tr L).2.1] ∧ line[ℝ, (tr L).1, (tr L).2.1] = L := by
    intro L hL
    dsimp only [tr]
    rw [dif_pos hL]
    exact (hchoose L hL).choose_spec
  let ext : (↥U → Fin 3) → EuclideanSpace ℝ (Fin 2) → Fin 3 :=
    fun c p => if h : p ∈ U then c ⟨p, h⟩ else 0
  let good : (↥U → Fin 3) → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Prop :=
    fun c L => ext c (tr L).1 = 0 ∧ ext c (tr L).2.1 = 1 ∧ ext c (tr L).2.2 = 2
  let Ω : Finset (↥U → Fin 3) := Finset.univ
  have hΩcard : Ω.card = 3 ^ U.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hper : ∀ L ∈ A, Ω.card ≤ 27 * (Ω.filter (fun c => good c L)).card := by
    intro L hL
    have hp := htr L hL
    let a := (tr L).1
    let b := (tr L).2.1
    let c := (tr L).2.2
    have haU : a ∈ U := hp.1
    have hbU : b ∈ U := hp.2.1
    have hcU : c ∈ U := hp.2.2.1
    have hab : a ≠ b := fun h => by
      have hlt : a 0 < b 0 := hp.2.2.2.1
      rw [h] at hlt
      exact lt_irrefl _ hlt
    have hbc : b ≠ c := fun h => by
      have hlt : b 0 < c 0 := hp.2.2.2.2.1
      rw [h] at hlt
      exact lt_irrefl _ hlt
    have hac : a ≠ c := fun h => by
      have hlt : a 0 < c 0 := lt_trans hp.2.2.2.1 hp.2.2.2.2.1
      rw [h] at hlt
      exact lt_irrefl _ hlt
    let SL : Finset (EuclideanSpace ℝ (Fin 2)) := {a, b, c}
    have hSLsub : SL ⊆ U :=
      Finset.insert_subset_iff.mpr ⟨haU, Finset.insert_subset_iff.mpr ⟨hbU,
        Finset.singleton_subset_iff.mpr hcU⟩⟩
    have hSLcard : SL.card = 3 := by
      have ha_not : a ∉ ({b, c} : Finset (EuclideanSpace ℝ (Fin 2))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hab h
        · exact hac h
      have hb_not : b ∉ ({c} : Finset (EuclideanSpace ℝ (Fin 2))) := by
        simp only [Finset.mem_singleton]
        exact hbc
      dsimp only [SL]
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
        Finset.card_singleton]
    let φ : (↥(U \ SL) → Fin 3) → (↥U → Fin 3) := fun f x =>
      if hx1 : x.1 = a then 0
      else if hx2 : x.1 = b then 1
      else if hx3 : x.1 = c then 2
      else f ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, by
        simp only [SL, Finset.mem_insert, Finset.mem_singleton]
        rintro (h1 | h2 | h3)
        · exact hx1 h1
        · exact hx2 h2
        · exact hx3 h3⟩⟩
    have hmaps : Set.MapsTo φ (Finset.univ : Finset (↥(U \ SL) → Fin 3))
        (Ω.filter (fun χ => good χ L)) := by
      intro f _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · dsimp only [ext, φ]
        rw [dif_pos haU, dif_pos rfl]
      · dsimp only [ext, φ]
        rw [dif_pos hbU, dif_neg hab.symm, dif_pos rfl]
      · dsimp only [ext, φ]
        rw [dif_pos hcU, dif_neg hac.symm, dif_neg hbc.symm, dif_pos rfl]
    have hinj : Set.InjOn φ (Finset.univ : Finset (↥(U \ SL) → Fin 3)) := by
      intro f₁ _ f₂ _ hEq
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hya : y.1 ≠ a := fun h => hy.2 (by rw [h]; exact Finset.mem_insert_self a {b, c})
      have hyb : y.1 ≠ b := fun h =>
        hy.2 (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self b {c}))
      have hyc : y.1 ≠ c := fun h =>
        hy.2 (by
          rw [h]
          exact Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
      have hfy := congrFun hEq ⟨y.1, hy.1⟩
      dsimp only [φ] at hfy
      rw [dif_neg hya, dif_neg hyb, dif_neg hyc, dif_neg hya, dif_neg hyb, dif_neg hyc] at hfy
      exact hfy
    have hle := Finset.card_le_card_of_injOn φ hmaps hinj
    have hdom : (Finset.univ : Finset (↥(U \ SL) → Fin 3)).card = 3 ^ (U \ SL).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have hsplit : (U \ SL).card + 3 = U.card := by
      rw [← hSLcard]
      exact Finset.card_sdiff_add_card_eq_card hSLsub
    calc Ω.card = 3 ^ U.card := hΩcard
      _ = 3 ^ ((U \ SL).card + 3) := by rw [hsplit]
      _ = 27 * 3 ^ (U \ SL).card := by rw [pow_add]; ring
      _ ≤ 27 * (Ω.filter (fun χ => good χ L)).card := Nat.mul_le_mul_left 27 (hdom ▸ hle)
  have hsum : A.card * Ω.card ≤ 27 * ∑ c ∈ Ω, (A.filter (fun L => good c L)).card := by
    calc A.card * Ω.card
        = ∑ _L ∈ A, Ω.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ L ∈ A, 27 * (Ω.filter (fun c => good c L)).card := Finset.sum_le_sum hper
      _ = 27 * ∑ L ∈ A, (Ω.filter (fun c => good c L)).card := by rw [Finset.mul_sum]
      _ = 27 * ∑ L ∈ A, ∑ c ∈ Ω, if good c L then 1 else 0 := by
          simp_rw [Finset.card_filter]
      _ = 27 * ∑ c ∈ Ω, ∑ L ∈ A, if good c L then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = 27 * ∑ c ∈ Ω, (A.filter (fun L => good c L)).card := by
          simp_rw [Finset.card_filter]
  have hΩne : Ω.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hmax⟩ :=
    Finset.exists_max_image Ω (fun c => (A.filter (fun L => good c L)).card) hΩne
  have htop : ∑ c ∈ Ω, (A.filter (fun L => good c L)).card ≤
      Ω.card * (A.filter (fun L => good c₀ L)).card := by
    calc ∑ c ∈ Ω, (A.filter (fun L => good c L)).card
        ≤ ∑ _c ∈ Ω, (A.filter (fun L => good c₀ L)).card := Finset.sum_le_sum hmax
      _ = Ω.card * (A.filter (fun L => good c₀ L)).card := by rw [Finset.sum_const, smul_eq_mul]
  have hmul : A.card * Ω.card ≤ (27 * (A.filter (fun L => good c₀ L)).card) * Ω.card := by
    calc A.card * Ω.card
        ≤ 27 * ∑ c ∈ Ω, (A.filter (fun L => good c L)).card := hsum
      _ ≤ 27 * (Ω.card * (A.filter (fun L => good c₀ L)).card) := Nat.mul_le_mul_left 27 htop
      _ = (27 * (A.filter (fun L => good c₀ L)).card) * Ω.card := by ring
  have hAgood_bound : A.card ≤ 27 * (A.filter (fun L => good c₀ L)).card :=
    le_of_mul_le_mul_right hmul (Finset.card_pos.mpr hΩne)
  let W1 := U.filter (fun p => ext c₀ p = 0)
  let W2 := U.filter (fun p => ext c₀ p = 1)
  let W3 := U.filter (fun p => ext c₀ p = 2)
  let Agood := A.filter (fun L => good c₀ L)
  let T := Agood.image tr
  have htr_inj : Set.InjOn tr Agood := by
    intro L₁ hL₁ L₂ hL₂ hEq
    have h1 := (htr L₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hL₁)).1).2.2.2.2.2.2.2.2
    have h2 := (htr L₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hL₂)).1).2.2.2.2.2.2.2.2
    rw [← h1, ← h2, hEq]
  have hTcard : T.card = Agood.card := Finset.card_image_of_injOn htr_inj
  refine ⟨W1, W2, W3, Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    ?_, ?_, ?_, T, by rw [hTcard]; exact hAgood_bound, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      rw [h1] at h2
      exact absurd h2 (by decide)
  · exact Finset.disjoint_left.mpr fun p hp1 hp3 => by
      have h1 := (Finset.mem_filter.mp hp1).2
      have h3 := (Finset.mem_filter.mp hp3).2
      rw [h1] at h3
      exact absurd h3 (by decide)
  · exact Finset.disjoint_left.mpr fun p hp2 hp3 => by
      have h2 := (Finset.mem_filter.mp hp2).2
      have h3 := (Finset.mem_filter.mp hp3).2
      rw [h2] at h3
      exact absurd h3 (by decide)
  · intro e he
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    have hLA := (Finset.mem_filter.mp hL).1
    have hgood := (Finset.mem_filter.mp hL).2
    have hp := htr L hLA
    refine ⟨Finset.mem_filter.mpr ⟨hp.1, hgood.1⟩,
      Finset.mem_filter.mpr ⟨hp.2.1, hgood.2.1⟩,
      Finset.mem_filter.mpr ⟨hp.2.2.1, hgood.2.2⟩,
      hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.1, ?_⟩
    rw [hp.2.2.2.2.2.2.2.2]
    exact hLA
  · intro e₁ he₁ e₂ he₂ hEq
    obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
    obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
    have h1 := (htr L₁ (Finset.mem_filter.mp hL₁).1).2.2.2.2.2.2.2.2
    have h2 := (htr L₂ (Finset.mem_filter.mp hL₂).1).2.2.2.2.2.2.2.2
    exact congrArg tr (h1.symm.trans (hEq.trans h2))
