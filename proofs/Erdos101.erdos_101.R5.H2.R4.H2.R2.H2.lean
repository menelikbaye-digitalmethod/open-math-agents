import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R2

-- Step Erdos101.erdos_101.R5.H2.R4.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R5.H2.R4.H2.R2
-- Credit: @tarnhold

private lemma card_filter_le_cube_of_unique {α : Type} [DecidableEq α]
    (A D : Finset α) (n : ℕ) (hA : A.card ≤ n) (hD : D.card ≤ n)
    (P : α → α → α → α → Prop) [DecidablePred (fun t : (α × α) × (α × α) => P t.1.1 t.1.2 t.2.1 t.2.2)]
    (huniq : ∀ a0 a1 d0 d1 d1', P a0 a1 d0 d1 → P a0 a1 d0 d1' → d1 = d1') :
    (((A ×ˢ A) ×ˢ (D ×ˢ D)).filter (fun t => P t.1.1 t.1.2 t.2.1 t.2.2)).card ≤ n ^ 3 := by
  let S := ((A ×ˢ A) ×ˢ (D ×ˢ D)).filter (fun t => P t.1.1 t.1.2 t.2.1 t.2.2)
  have hle : S.card ≤ ((A ×ˢ A) ×ˢ D).card := by
    refine Finset.card_le_card_of_injOn (fun t => ((t.1.1, t.1.2), t.2.1)) ?_ ?_
    · intro t ht
      have htmem := (Finset.mem_filter.mp ht).1
      rcases Finset.mem_product.mp htmem with ⟨h1, h2⟩
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨h1, (Finset.mem_product.mp h2).1⟩)
    · intro t1 ht1 t2 ht2 heq
      have hp1 := (Finset.mem_filter.mp ht1).2
      have hp2 := (Finset.mem_filter.mp ht2).2
      have ha0 : t1.1.1 = t2.1.1 := congrArg (fun x => x.1.1) heq
      have ha1 : t1.1.2 = t2.1.2 := congrArg (fun x => x.1.2) heq
      have hd0 : t1.2.1 = t2.2.1 := congrArg (fun x => x.2) heq
      have hp2' : P t1.1.1 t1.1.2 t1.2.1 t2.2.2 := by rw [ha0, ha1, hd0]; exact hp2
      have hd1 : t1.2.2 = t2.2.2 := huniq t1.1.1 t1.1.2 t1.2.1 t1.2.2 t2.2.2 hp1 hp2'
      exact Prod.ext (Prod.ext ha0 ha1) (Prod.ext hd0 hd1)
  have hcube : ((A ×ˢ A) ×ˢ D).card ≤ n ^ 3 := by
    rw [Finset.card_product, Finset.card_product]
    calc
      A.card * A.card * D.card ≤ n * n * n :=
        Nat.mul_le_mul (Nat.mul_le_mul hA hA) hD
      _ = n ^ 3 := by ring
  exact hle.trans hcube

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R2.H2 := by
  classical
  intro ε hε
  refine ⟨ε ^ 4 / 2, by positivity, Nat.ceil (12 / ε ^ 4) + 1, ?_⟩
  intro n hn A D hA hD E hE hEcard b c hprop
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have h12 : 12 / ε ^ 4 < (n : ℝ) := by
    have h1 : (Nat.ceil (12 / ε ^ 4) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (12 / ε ^ 4) < n)
    exact lt_of_le_of_lt (Nat.le_ceil _) h1
  have h6n3 : 6 * (n : ℝ) ^ 3 ≤ (ε ^ 4 / 2) * (n : ℝ) ^ 4 := by
    have h1 : 12 < (n : ℝ) * ε ^ 4 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 4)).mp h12
    have h2 : 6 ≤ (ε ^ 4 / 2) * (n : ℝ) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
    linarith
  let RectAll : Finset ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :=
    ((A ×ˢ A) ×ˢ (D ×ˢ D)).filter (fun t =>
      (t.1.1, t.2.1) ∈ E ∧ (t.1.1, t.2.2) ∈ E ∧ (t.1.2, t.2.1) ∈ E ∧ (t.1.2, t.2.2) ∈ E)
  let degA : EuclideanSpace ℝ (Fin 2) → ℕ := fun a => (D.filter (fun d => (a, d) ∈ E)).card
  have hsum_degA : ∑ a ∈ A, degA a = E.card := by
    have hbi : E = A.biUnion (fun a => (D.filter (fun d => (a, d) ∈ E)).image (fun d => (a, d))) := by
      ext ⟨a, d⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro h
        have ha := (Finset.mem_product.mp (hE h)).1
        have hd := (Finset.mem_product.mp (hE h)).2
        exact ⟨a, ha, d, ⟨hd, h⟩, rfl⟩
      · rintro ⟨a', _, d', ⟨_, h⟩, heq⟩
        have h1 : a' = a := congrArg Prod.fst heq
        have h2 : d' = d := congrArg Prod.snd heq
        rwa [← h1, ← h2]
    conv_rhs => rw [hbi]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      exact (Finset.card_image_of_injective _ (fun d1 d2 h => congrArg Prod.snd h)).symm
    · intro a1 _ a2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a, d⟩ h1 h2
      obtain ⟨_, _, heq1⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp h2
      have ha1 : a1 = a := congrArg Prod.fst heq1
      have ha2 : a2 = a := congrArg Prod.fst heq2
      exact hne (ha1.trans ha2.symm)
  let codeg : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℕ := fun dd =>
    (A.filter (fun a => (a, dd.1) ∈ E ∧ (a, dd.2) ∈ E)).card
  have hsum_codeg : ∑ dd ∈ D ×ˢ D, codeg dd = ∑ a ∈ A, (degA a) ^ 2 := by
    have h1 : ∑ dd ∈ D ×ˢ D, codeg dd =
        ∑ a ∈ A, ((D ×ˢ D).filter (fun dd => (a, dd.1) ∈ E ∧ (a, dd.2) ∈ E)).card := by
      simp_rw [codeg, Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have heq : (D ×ˢ D).filter (fun dd => (a, dd.1) ∈ E ∧ (a, dd.2) ∈ E) =
        (D.filter (fun d => (a, d) ∈ E)) ×ˢ (D.filter (fun d => (a, d) ∈ E)) := by
      ext ⟨d1, d2⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      tauto
    rw [heq, Finset.card_product, sq]
  have hRectAll_eq : RectAll.card = ∑ dd ∈ D ×ˢ D, (codeg dd) ^ 2 := by
    have hbi : RectAll = (D ×ˢ D).biUnion (fun dd =>
        ((A.filter (fun a => (a, dd.1) ∈ E ∧ (a, dd.2) ∈ E)) ×ˢ
          (A.filter (fun a => (a, dd.1) ∈ E ∧ (a, dd.2) ∈ E))).image (fun aa => (aa, dd))) := by
      ext ⟨⟨a0, a1⟩, ⟨d0, d1⟩⟩
      simp only [RectAll, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨ha0, ha1⟩, ⟨hd0, hd1⟩⟩, h00, h01, h10, h11⟩
        exact ⟨(d0, d1), ⟨hd0, hd1⟩, (a0, a1), ⟨⟨ha0, h00, h01⟩, ⟨ha1, h10, h11⟩⟩, rfl⟩
      · rintro ⟨⟨d0', d1'⟩, ⟨hd0', hd1'⟩, ⟨a0', a1'⟩, ⟨⟨ha0', h00, h01⟩, ⟨ha1', h10, h11⟩⟩, heq⟩
        have h1 : a0' = a0 := congrArg (fun x => x.1.1) heq
        have h2 : a1' = a1 := congrArg (fun x => x.1.2) heq
        have h3 : d0' = d0 := congrArg (fun x => x.2.1) heq
        have h4 : d1' = d1 := congrArg (fun x => x.2.2) heq
        subst h1; subst h2; subst h3; subst h4
        exact ⟨⟨⟨ha0', ha1'⟩, ⟨hd0', hd1'⟩⟩, h00, h01, h10, h11⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun dd _ => ?_
      rw [Finset.card_image_of_injective _ (fun x y h => congrArg Prod.fst h), Finset.card_product, sq]
    · intro dd1 _ dd2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨aa, dd⟩ h1 h2
      obtain ⟨_, _, heq1⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp h2
      exact hne ((congrArg Prod.snd heq1).trans (congrArg Prod.snd heq2).symm)
  have hcs1 : ε ^ 2 * (n : ℝ) ^ 3 ≤ ∑ a ∈ A, ((degA a : ℝ) ^ 2) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun a => (degA a : ℝ))
    have hsumR : ∑ a ∈ A, (degA a : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_degA
    have hAR : (A.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hA
    rw [hsumR] at hcs
    have hsq : (ε * (n : ℝ) ^ 2) ^ 2 ≤ (E.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hEcard 2
    have hsum_nn : 0 ≤ ∑ a ∈ A, ((degA a : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hstep : (ε * (n : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) * ∑ a ∈ A, ((degA a : ℝ) ^ 2) :=
      hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right hAR hsum_nn))
    nlinarith
  have hcs2 : ε ^ 4 * (n : ℝ) ^ 4 ≤ (RectAll.card : ℝ) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := D ×ˢ D) (f := fun dd => (codeg dd : ℝ))
    have hsumR : ∑ dd ∈ D ×ˢ D, (codeg dd : ℝ) = ∑ a ∈ A, ((degA a : ℝ) ^ 2) := by
      exact_mod_cast hsum_codeg
    have hRectR : (RectAll.card : ℝ) = ∑ dd ∈ D ×ˢ D, ((codeg dd : ℝ) ^ 2) := by
      exact_mod_cast hRectAll_eq
    have hDDR : ((D ×ˢ D).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [Finset.card_product]
      push_cast
      have hDR : (D.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hD
      nlinarith
    rw [hsumR, ← hRectR] at hcs
    have hsq : (ε ^ 2 * (n : ℝ) ^ 3) ^ 2 ≤ (∑ a ∈ A, ((degA a : ℝ) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcs1 2
    have hstep : (ε ^ 2 * (n : ℝ) ^ 3) ^ 2 ≤ (n : ℝ) ^ 2 * (RectAll.card : ℝ) :=
      hsq.trans (hcs.trans (mul_le_mul_of_nonneg_right hDDR (by positivity)))
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    nlinarith
  let Bad1 := RectAll.filter (fun t => t.1.1 = t.1.2)
  let Bad2 := RectAll.filter (fun t => t.2.1 = t.2.2)
  let Bad3 := RectAll.filter (fun t => b (t.1.1, t.2.1) = b (t.1.2, t.2.2))
  let Bad4 := RectAll.filter (fun t => b (t.1.1, t.2.2) = b (t.1.2, t.2.1))
  let Bad5 := RectAll.filter (fun t => c (t.1.1, t.2.1) = c (t.1.2, t.2.2))
  let Bad6 := RectAll.filter (fun t => c (t.1.1, t.2.2) = c (t.1.2, t.2.1))
  have hBad1 : Bad1.card ≤ n ^ 3 := by
    have hle : Bad1.card ≤ (A ×ˢ (D ×ˢ D)).card := by
      refine Finset.card_le_card_of_injOn (fun t => (t.1.1, t.2)) ?_ ?_
      · intro t ht
        have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).1, h2⟩)
      · intro t1 ht1 t2 ht2 heq
        have he1 : t1.1.1 = t1.1.2 := (Finset.mem_filter.mp ht1).2
        have he2 : t2.1.1 = t2.1.2 := (Finset.mem_filter.mp ht2).2
        dsimp only at heq
        have ha : t1.1.1 = t2.1.1 := (Prod.mk.inj heq).1
        have hd : t1.2 = t2.2 := (Prod.mk.inj heq).2
        exact Prod.ext (Prod.ext ha (by rw [← he1, ha, he2])) hd
    have hcube : (A ×ˢ (D ×ˢ D)).card ≤ n ^ 3 := by
      rw [Finset.card_product, Finset.card_product]
      calc A.card * (D.card * D.card) ≤ n * (n * n) := Nat.mul_le_mul hA (Nat.mul_le_mul hD hD)
        _ = n ^ 3 := by ring
    exact hle.trans hcube
  have hBad2 : Bad2.card ≤ n ^ 3 := by
    have h := card_filter_le_cube_of_unique A D n hA hD (fun _ _ d0 d1 => d0 = d1)
      (fun _ _ _ _ _ h1 h2 => h1.symm.trans h2)
    refine (Finset.card_le_card ?_).trans h
    intro t ht
    obtain ⟨hR, h2⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1, h2⟩
  have hBad3 : Bad3.card ≤ n ^ 3 := by
    have h := card_filter_le_cube_of_unique A D n hA hD
      (fun a0 a1 d0 d1 => (a1, d1) ∈ E ∧ b (a0, d0) = b (a1, d1))
      (fun a0 a1 d0 d1 d1' ⟨hE1, hb1⟩ ⟨hE2, hb2⟩ =>
        congrArg Prod.snd (hprop _ hE1 _ hE2 (Or.inl rfl) (Or.inl (hb1.symm.trans hb2))))
    refine (Finset.card_le_card ?_).trans h
    intro t ht
    obtain ⟨hR, hb⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmem, _, _, _, h11⟩ := Finset.mem_filter.mp hR
    exact Finset.mem_filter.mpr ⟨hmem, h11, hb⟩
  have hBad4 : Bad4.card ≤ n ^ 3 := by
    have h := card_filter_le_cube_of_unique A D n hA hD
      (fun a0 a1 d0 d1 => (a0, d1) ∈ E ∧ b (a0, d1) = b (a1, d0))
      (fun a0 a1 d0 d1 d1' ⟨hE1, hb1⟩ ⟨hE2, hb2⟩ =>
        congrArg Prod.snd (hprop _ hE1 _ hE2 (Or.inl rfl) (Or.inl (hb1.trans hb2.symm))))
    refine (Finset.card_le_card ?_).trans h
    intro t ht
    obtain ⟨hR, hb⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmem, _, h01, _, _⟩ := Finset.mem_filter.mp hR
    exact Finset.mem_filter.mpr ⟨hmem, h01, hb⟩
  have hBad5 : Bad5.card ≤ n ^ 3 := by
    have h := card_filter_le_cube_of_unique A D n hA hD
      (fun a0 a1 d0 d1 => (a1, d1) ∈ E ∧ c (a0, d0) = c (a1, d1))
      (fun a0 a1 d0 d1 d1' ⟨hE1, hc1⟩ ⟨hE2, hc2⟩ =>
        congrArg Prod.snd (hprop _ hE1 _ hE2 (Or.inl rfl) (Or.inr (hc1.symm.trans hc2))))
    refine (Finset.card_le_card ?_).trans h
    intro t ht
    obtain ⟨hR, hc⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmem, _, _, _, h11⟩ := Finset.mem_filter.mp hR
    exact Finset.mem_filter.mpr ⟨hmem, h11, hc⟩
  have hBad6 : Bad6.card ≤ n ^ 3 := by
    have h := card_filter_le_cube_of_unique A D n hA hD
      (fun a0 a1 d0 d1 => (a0, d1) ∈ E ∧ c (a0, d1) = c (a1, d0))
      (fun a0 a1 d0 d1 d1' ⟨hE1, hc1⟩ ⟨hE2, hc2⟩ =>
        congrArg Prod.snd (hprop _ hE1 _ hE2 (Or.inl rfl) (Or.inr (hc1.trans hc2.symm))))
    refine (Finset.card_le_card ?_).trans h
    intro t ht
    obtain ⟨hR, hc⟩ := Finset.mem_filter.mp ht
    obtain ⟨hmem, _, h01, _, _⟩ := Finset.mem_filter.mp hR
    exact Finset.mem_filter.mpr ⟨hmem, h01, hc⟩
  let Bad := (((((Bad1 ∪ Bad2) ∪ Bad3) ∪ Bad4) ∪ Bad5) ∪ Bad6)
  have hBad_card : Bad.card ≤ 6 * n ^ 3 := by
    dsimp [Bad]
    have h1 := Finset.card_union_le ((((Bad1 ∪ Bad2) ∪ Bad3) ∪ Bad4) ∪ Bad5) Bad6
    have h2 := Finset.card_union_le (((Bad1 ∪ Bad2) ∪ Bad3) ∪ Bad4) Bad5
    have h3 := Finset.card_union_le ((Bad1 ∪ Bad2) ∪ Bad3) Bad4
    have h4 := Finset.card_union_le (Bad1 ∪ Bad2) Bad3
    have h5 := Finset.card_union_le Bad1 Bad2
    omega
  let Good := RectAll \ Bad
  have hGood_card : (ε ^ 4 / 2) * (n : ℝ) ^ 4 ≤ (Good.card : ℝ) := by
    have hnat : RectAll.card ≤ Good.card + Bad.card := by
      have hsub : RectAll ⊆ Good ∪ Bad := by
        intro t ht
        by_cases h : t ∈ Bad
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, h⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hR : (RectAll.card : ℝ) ≤ (Good.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hnat
    have hBadR : (Bad.card : ℝ) ≤ 6 * (n : ℝ) ^ 3 := by exact_mod_cast hBad_card
    linarith
  let toFun : ((EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) →
      ((Fin 2 → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → EuclideanSpace ℝ (Fin 2))) :=
    fun t => (![t.1.1, t.1.2], ![t.2.1, t.2.2])
  have htoFun_inj : Function.Injective toFun := by
    rintro ⟨⟨a0, a1⟩, ⟨d0, d1⟩⟩ ⟨⟨a0', a1'⟩, ⟨d0', d1'⟩⟩ heq
    have hf1 : ![a0, a1] = ![a0', a1'] := congrArg Prod.fst heq
    have hf2 : ![d0, d1] = ![d0', d1'] := congrArg Prod.snd heq
    have ha0 : a0 = a0' := congrFun hf1 0
    have ha1 : a1 = a1' := congrFun hf1 1
    have hd0 : d0 = d0' := congrFun hf2 0
    have hd1 : d1 = d1' := congrFun hf2 1
    subst ha0; subst ha1; subst hd0; subst hd1
    rfl
  let Q := Good.image toFun
  refine ⟨Q, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ htoFun_inj]
    exact hGood_card
  · intro q hq
    obtain ⟨t, htG, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨htR, htNotB⟩ := Finset.mem_sdiff.mp htG
    obtain ⟨_, h00, h01, h10, h11⟩ := Finset.mem_filter.mp htR
    have hnot1 : t.1.1 ≠ t.1.2 := fun h => htNotB (by
      simp only [Bad, Bad1, Finset.mem_union, Finset.mem_filter]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨htR, h⟩)))))
    have hnot2 : t.2.1 ≠ t.2.2 := fun h => htNotB (by
      simp only [Bad, Bad2, Finset.mem_union, Finset.mem_filter]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨htR, h⟩)))))
    have hnot3 : b (t.1.1, t.2.1) ≠ b (t.1.2, t.2.2) := fun h => htNotB (by
      simp only [Bad, Bad3, Finset.mem_union, Finset.mem_filter]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨htR, h⟩))))
    have hnot4 : b (t.1.1, t.2.2) ≠ b (t.1.2, t.2.1) := fun h => htNotB (by
      simp only [Bad, Bad4, Finset.mem_union, Finset.mem_filter]
      exact Or.inl (Or.inl (Or.inr ⟨htR, h⟩)))
    have hnot5 : c (t.1.1, t.2.1) ≠ c (t.1.2, t.2.2) := fun h => htNotB (by
      simp only [Bad, Bad5, Finset.mem_union, Finset.mem_filter]
      exact Or.inl (Or.inr ⟨htR, h⟩))
    have hnot6 : c (t.1.1, t.2.2) ≠ c (t.1.2, t.2.1) := fun h => htNotB (by
      simp only [Bad, Bad6, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨htR, h⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [toFun] at hij ⊢
      · exact (hnot1 hij).elim
      · exact (hnot1 hij.symm).elim
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [toFun] at hij ⊢
      · exact (hnot2 hij).elim
      · exact (hnot2 hij.symm).elim
    · intro i j
      fin_cases i <;> fin_cases j <;> simpa [toFun]
    · rintro ⟨i1, j1⟩ ⟨i2, j2⟩ heq
      fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
        simp [toFun] at heq ⊢
      · exact (hnot2 (congrArg Prod.snd (hprop _ h00 _ h01 (Or.inl rfl) (Or.inl heq)))).elim
      · exact (hnot1 (congrArg Prod.fst (hprop _ h00 _ h10 (Or.inr rfl) (Or.inl heq)))).elim
      · exact (hnot3 heq).elim
      · exact (hnot2 (congrArg Prod.snd (hprop _ h01 _ h00 (Or.inl rfl) (Or.inl heq))).symm).elim
      · exact (hnot4 heq).elim
      · exact (hnot1 (congrArg Prod.fst (hprop _ h01 _ h11 (Or.inr rfl) (Or.inl heq)))).elim
      · exact (hnot1 (congrArg Prod.fst (hprop _ h10 _ h00 (Or.inr rfl) (Or.inl heq))).symm).elim
      · exact (hnot4 heq.symm).elim
      · exact (hnot2 (congrArg Prod.snd (hprop _ h10 _ h11 (Or.inl rfl) (Or.inl heq)))).elim
      · exact (hnot3 heq.symm).elim
      · exact (hnot1 (congrArg Prod.fst (hprop _ h11 _ h01 (Or.inr rfl) (Or.inl heq))).symm).elim
      · exact (hnot2 (congrArg Prod.snd (hprop _ h11 _ h10 (Or.inl rfl) (Or.inl heq))).symm).elim
    · rintro ⟨i1, j1⟩ ⟨i2, j2⟩ heq
      fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
        simp [toFun] at heq ⊢
      · exact (hnot2 (congrArg Prod.snd (hprop _ h00 _ h01 (Or.inl rfl) (Or.inr heq)))).elim
      · exact (hnot1 (congrArg Prod.fst (hprop _ h00 _ h10 (Or.inr rfl) (Or.inr heq)))).elim
      · exact (hnot5 heq).elim
      · exact (hnot2 (congrArg Prod.snd (hprop _ h01 _ h00 (Or.inl rfl) (Or.inr heq))).symm).elim
      · exact (hnot6 heq).elim
      · exact (hnot1 (congrArg Prod.fst (hprop _ h01 _ h11 (Or.inr rfl) (Or.inr heq)))).elim
      · exact (hnot1 (congrArg Prod.fst (hprop _ h10 _ h00 (Or.inr rfl) (Or.inr heq))).symm).elim
      · exact (hnot6 heq.symm).elim
      · exact (hnot2 (congrArg Prod.snd (hprop _ h10 _ h11 (Or.inl rfl) (Or.inr heq)))).elim
      · exact (hnot5 heq.symm).elim
      · exact (hnot1 (congrArg Prod.fst (hprop _ h11 _ h01 (Or.inr rfl) (Or.inr heq))).symm).elim
      · exact (hnot2 (congrArg Prod.snd (hprop _ h11 _ h10 (Or.inl rfl) (Or.inr heq))).symm).elim
