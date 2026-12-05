import OMAStatements.S_arxiv_2610_17884

namespace OMA.R_arxiv_2610_17884_R1

lemma card_filter_ge_val (n b : ℕ) (hb : b ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun x : Fin n => b ≤ x.val)).card = n - b := by
  have hbij : ((Finset.univ : Finset (Fin n)).filter (fun x : Fin n => b ≤ x.val)) =
      (Finset.range (n - b)).attach.image
        (fun x => (⟨b + x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin n)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists]
    constructor
    · intro hx
      refine ⟨x.val - b, Finset.mem_range.mpr (by omega), ?_⟩
      ext; dsimp; omega
    · rintro ⟨d, hd, rfl⟩
      dsimp; omega
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    apply Subtype.ext
    have hval : b + x.1 = b + y.1 := by simpa [Fin.ext_iff] using hxy
    omega

lemma stableKneser_colorable_upper {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    (G : SimpleGraph (Fin n)) :
    (OMA.S_arxiv_2610_17884.stableKneser G k (by omega)).Colorable (n - 2 * k + 2) := by
  classical
  let b := n - 2 * k + 1
  let col : OMA.S_arxiv_2610_17884.StableSets G k → Fin (n - 2 * k + 2) := fun S =>
    have hne : S.val.Nonempty := Finset.card_pos.mp (by rw [S.property.1]; omega)
    let m := S.val.min' hne
    if hm : m.val < b then
      ⟨m.val, by omega⟩
    else
      ⟨b, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro S T hadj hcol
  change Disjoint S.val T.val at hadj
  have hneS : S.val.Nonempty := Finset.card_pos.mp (by rw [S.property.1]; omega)
  have hneT : T.val.Nonempty := Finset.card_pos.mp (by rw [T.property.1]; omega)
  let mS := S.val.min' hneS
  let mT := T.val.min' hneT
  have hval : (col S).val = (col T).val := congrArg Fin.val hcol
  by_cases hS : mS.val < b <;> by_cases hT : mT.val < b
  · simp only [col, mS, mT, hS, hT, ↓reduceDIte] at hval
    have hm_eq : mS = mT := Fin.ext hval
    have hmS : mS ∈ S.val := Finset.min'_mem S.val hneS
    have hmT : mS ∈ T.val := hm_eq ▸ Finset.min'_mem T.val hneT
    exact Finset.disjoint_left.mp hadj hmS hmT
  · simp only [col, mS, mT, hS, hT, ↓reduceDIte] at hval
    omega
  · simp only [col, mS, mT, hS, hT, ↓reduceDIte] at hval
    omega
  · let tail := (Finset.univ : Finset (Fin n)).filter (fun x : Fin n => b ≤ x.val)
    have hStail : S.val ⊆ tail := by
      intro x hx
      simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle : mS ≤ x := Finset.min'_le S.val x hx
      have hle_val : mS.val ≤ x.val := hle
      omega
    have hTtail : T.val ⊆ tail := by
      intro x hx
      simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle : mT ≤ x := Finset.min'_le T.val x hx
      have hle_val : mT.val ≤ x.val := hle
      omega
    have hunion : S.val ∪ T.val ⊆ tail := Finset.union_subset hStail hTtail
    have hcard_u : (S.val ∪ T.val).card = 2 * k := by
      rw [Finset.card_union_of_disjoint hadj, S.property.1, T.property.1]
      omega
    have hcard_tail : tail.card = n - b := card_filter_ge_val n b (by omega)
    have hle_card : (S.val ∪ T.val).card ≤ tail.card := Finset.card_le_card hunion
    omega

lemma chromaticNumber_eq_iff_not_colorable {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    (G : SimpleGraph (Fin n)) :
    (OMA.S_arxiv_2610_17884.stableKneser G k (by omega)).chromaticNumber =
      ((n - 2 * k + 2 : ℕ) : ℕ∞) ↔
    ¬ (OMA.S_arxiv_2610_17884.stableKneser G k (by omega)).Colorable (n - 2 * k + 1) := by
  let H := OMA.S_arxiv_2610_17884.stableKneser G k (by omega)
  have hup : H.Colorable (n - 2 * k + 2) := stableKneser_colorable_upper hk hn G
  have hle_top : H.chromaticNumber ≤ ((n - 2 * k + 2 : ℕ) : ℕ∞) := hup.chromaticNumber_le
  constructor
  · intro heq hcol
    have hle : H.chromaticNumber ≤ ((n - 2 * k + 1 : ℕ) : ℕ∞) := hcol.chromaticNumber_le
    rw [heq] at hle
    exact absurd (ENat.natCast_le_natCast.mp hle) (by omega)
  · intro hnot
    have hne_top : H.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_top
    have hcol_nat : H.Colorable H.chromaticNumber.toNat :=
      SimpleGraph.colorable_of_chromaticNumber_ne_top hne_top
    have hcoe : ((H.chromaticNumber.toNat : ℕ) : ℕ∞) = H.chromaticNumber :=
      ENat.natCast_toNat hne_top
    have hle_nat : H.chromaticNumber.toNat ≤ n - 2 * k + 2 := by
      rw [← ENat.natCast_le_natCast, hcoe]
      exact hle_top
    have hge_nat : n - 2 * k + 2 ≤ H.chromaticNumber.toNat := by
      by_contra hlt
      exact hnot (hcol_nat.mono (by omega))
    have heq_nat : H.chromaticNumber.toNat = n - 2 * k + 2 := by omega
    rw [← hcoe, heq_nat]

lemma stableKneser_colorable_of_spanning {k n c : ℕ} (hk : 0 < k)
    {H G : SimpleGraph (Fin n)} (f : Fin n ≃ Fin n)
    (hf : ∀ u v, H.Adj u v → G.Adj (f u) (f v))
    (hcol : (OMA.S_arxiv_2610_17884.stableKneser H k hk).Colorable c) :
    (OMA.S_arxiv_2610_17884.stableKneser G k hk).Colorable c := by
  obtain ⟨φ⟩ := hcol
  let pull : OMA.S_arxiv_2610_17884.StableSets G k → OMA.S_arxiv_2610_17884.StableSets H k :=
    fun S =>
      ⟨S.val.map f.symm.toEmbedding, by
        refine ⟨by simp [S.property.1], ?_⟩
        intro u hu v hv huv hadj
        simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hu hv
        obtain ⟨u', hu', rfl⟩ := hu
        obtain ⟨v', hv', rfl⟩ := hv
        have hne : u' ≠ v' := fun h => huv (congrArg f.symm h)
        have hG : G.Adj u' v' := by simpa using hf (f.symm u') (f.symm v') hadj
        exact S.property.2 hu' hv' hne hG⟩
  refine ⟨SimpleGraph.Coloring.mk (fun S => φ (pull S)) ?_⟩
  intro S T hadj heq
  have hdisj : (OMA.S_arxiv_2610_17884.stableKneser H k hk).Adj (pull S) (pull T) := by
    change Disjoint (S.val.map f.symm.toEmbedding) (T.val.map f.symm.toEmbedding)
    exact (Finset.disjoint_map f.symm.toEmbedding).mpr hadj
  exact φ.valid hdisj heq

lemma stableKneser_colorable_of_embed {k m n c : ℕ} (hk : 0 < k) (_hmn : m ≤ n)
    {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (f : Fin m ↪ Fin n) (hf : ∀ i j, H.Adj i j → G.Adj (f i) (f j))
    (hcol : (OMA.S_arxiv_2610_17884.stableKneser H k hk).Colorable c) :
    (OMA.S_arxiv_2610_17884.stableKneser G k hk).Colorable (c + (n - m)) := by
  classical
  obtain ⟨φ⟩ := hcol
  let img : Finset (Fin n) := Finset.univ.map f
  let complSet : Finset (Fin n) := Finset.univ \ img
  have hcard_img : img.card = m := by simp [img]
  have hcard_compl : complSet.card = n - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ img), Finset.card_univ, Fintype.card_fin, hcard_img]
  let eqv : {x : Fin n // x ∈ complSet} ≃ Fin (n - m) :=
    (Fintype.equivFinOfCardEq (by simp [hcard_compl]))
  have hpre : ∀ S : OMA.S_arxiv_2610_17884.StableSets G k,
      ¬ (S.val ∩ complSet).Nonempty →
      (Finset.univ.filter (fun i : Fin m => f i ∈ S.val)).card = k ∧
        H.IsIndepSet ((Finset.univ.filter (fun i : Fin m => f i ∈ S.val) : Finset (Fin m)) : Set (Fin m)) := by
    intro S hne
    let pre : Finset (Fin m) := Finset.univ.filter (fun i => f i ∈ S.val)
    have hmap : pre.map f = S.val := by
      ext x
      simp only [pre, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        have hnot : x ∉ complSet := fun hxc => hne ⟨x, Finset.mem_inter.mpr ⟨hx, hxc⟩⟩
        have hx_img : x ∈ img := by
          by_contra hni
          exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hni⟩)
        simp only [img, Finset.mem_map, Finset.mem_univ, true_and] at hx_img
        obtain ⟨i, rfl⟩ := hx_img
        exact ⟨i, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · have := congrArg Finset.card hmap
      simpa [pre, S.property.1] using this
    · intro i hi j hj hij hadj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact S.property.2 hi hj (fun h => hij (f.injective h)) (hf i j hadj)
  let ψ : OMA.S_arxiv_2610_17884.StableSets G k → Fin (c + (n - m)) := fun S =>
    if hne : (S.val ∩ complSet).Nonempty then
      let u := (S.val ∩ complSet).min' hne
      have hu_mem : u ∈ complSet := (Finset.mem_inter.mp (Finset.min'_mem _ hne)).2
      ⟨c + (eqv ⟨u, hu_mem⟩).val, by omega⟩
    else
      let vH : OMA.S_arxiv_2610_17884.StableSets H k :=
        ⟨Finset.univ.filter (fun i => f i ∈ S.val), hpre S hne⟩
      have hc_lt : (φ vH).val < c := (φ vH).isLt
      ⟨(φ vH).val, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk ψ ?_⟩
  intro S T hadj heq
  change Disjoint S.val T.val at hadj
  have hval : (ψ S).val = (ψ T).val := congrArg Fin.val heq
  by_cases hS : (S.val ∩ complSet).Nonempty <;> by_cases hT : (T.val ∩ complSet).Nonempty
  · simp only [ψ, hS, hT, ↓reduceDIte] at hval
    have heqv_eq :
        eqv ⟨(S.val ∩ complSet).min' hS, (Finset.mem_inter.mp (Finset.min'_mem _ hS)).2⟩ =
        eqv ⟨(T.val ∩ complSet).min' hT, (Finset.mem_inter.mp (Finset.min'_mem _ hT)).2⟩ :=
      Fin.ext (by omega)
    have hu_eq : (S.val ∩ complSet).min' hS = (T.val ∩ complSet).min' hT :=
      congrArg Subtype.val (eqv.injective heqv_eq)
    have huS_S : (S.val ∩ complSet).min' hS ∈ S.val := (Finset.mem_inter.mp (Finset.min'_mem _ hS)).1
    have huT_T : (T.val ∩ complSet).min' hT ∈ T.val := (Finset.mem_inter.mp (Finset.min'_mem _ hT)).1
    rw [hu_eq] at huS_S
    exact Finset.disjoint_left.mp hadj huS_S huT_T
  · simp only [ψ, hS, hT, ↓reduceDIte] at hval
    have hlt := (φ ⟨Finset.univ.filter (fun i => f i ∈ T.val), hpre T hT⟩).isLt
    omega
  · simp only [ψ, hS, hT, ↓reduceDIte] at hval
    have hlt := (φ ⟨Finset.univ.filter (fun i => f i ∈ S.val), hpre S hS⟩).isLt
    omega
  · simp only [ψ, hS, hT, ↓reduceDIte] at hval
    let vS : OMA.S_arxiv_2610_17884.StableSets H k := ⟨Finset.univ.filter (fun i => f i ∈ S.val), hpre S hS⟩
    let vT : OMA.S_arxiv_2610_17884.StableSets H k := ⟨Finset.univ.filter (fun i => f i ∈ T.val), hpre T hT⟩
    have hdisj_pre : (OMA.S_arxiv_2610_17884.stableKneser H k hk).Adj vS vT := by
      change Disjoint vS.val vT.val
      rw [Finset.disjoint_left]
      intro i hiS hiT
      simp only [vS, vT, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hiT
      exact Finset.disjoint_left.mp hadj hiS hiT
    have hphi_eq : φ vS = φ vT := Fin.ext hval
    exact φ.valid hdisj_pre hphi_eq

lemma stableKneser_colorable_of_deg_ge_three {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    (G : SimpleGraph (Fin n)) (v : Fin n)
    (hv : 3 ≤ ((Finset.univ : Finset (Fin n)).filter (fun w => @Decidable.decide (G.Adj v w) (Classical.propDecidable _))).card) :
    (OMA.S_arxiv_2610_17884.stableKneser G k (by omega)).Colorable (n - 2 * k + 1) := by
  classical
  let nbrs : Finset (Fin n) := Finset.univ.filter (fun w => G.Adj v w)
  have hnbrs_eq : nbrs = (Finset.univ : Finset (Fin n)).filter (fun w => @Decidable.decide (G.Adj v w) (Classical.propDecidable _)) := by
    ext w; simp [nbrs]
  have hv' : 3 ≤ nbrs.card := by rwa [hnbrs_eq]
  obtain ⟨leaves, hleaves_sub, hleaves_card⟩ := Finset.exists_subset_card_eq hv'
  have hv_not_leaves : v ∉ leaves := by
    intro h
    have := hleaves_sub h
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact G.loopless.irrefl v this
  let claw : Finset (Fin n) := insert v leaves
  have hclaw_card : claw.card = 4 := by
    rw [Finset.card_insert_of_notMem hv_not_leaves, hleaves_card]
  let rest : Finset (Fin n) := Finset.univ \ claw
  have hrest_card : rest.card = n - 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ claw), Finset.card_univ, Fintype.card_fin, hclaw_card]
  have hR_le : n - 2 * k - 1 ≤ rest.card := by omega
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hR_le
  let Z : Finset (Fin n) := rest \ R
  have hZ_card : Z.card = 2 * k - 3 := by
    rw [Finset.card_sdiff_of_subset hR_sub, hrest_card, hR_card]
    omega
  let eqv : {x : Fin n // x ∈ R} ≃ Fin (n - 2 * k - 1) :=
    Fintype.equivFinOfCardEq (by simp [hR_card])
  have hclaw_le_one : ∀ S : OMA.S_arxiv_2610_17884.StableSets G k,
      ¬ 2 ≤ (S.val ∩ leaves).card → (S.val ∩ claw).card ≤ 1 := by
    intro S hL
    by_cases hvs : v ∈ S.val
    · have hsub : S.val ∩ claw ⊆ {v} := by
        intro x hx
        obtain ⟨hxS, hxC⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_insert.mp hxC with hxv | hxL
        · rw [hxv]; exact Finset.mem_singleton_self v
        · have hadj : G.Adj v x := by
            have := hleaves_sub hxL
            simpa [nbrs] using this
          have hne : v ≠ x := fun h => hv_not_leaves (h ▸ hxL)
          exact False.elim (S.property.2 hvs hxS hne hadj)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · have hsub : S.val ∩ claw ⊆ S.val ∩ leaves := by
        intro x hx
        obtain ⟨hxS, hxC⟩ := Finset.mem_inter.mp hx
        rcases Finset.mem_insert.mp hxC with hxv | hxL
        · exact False.elim (hvs (hxv ▸ hxS))
        · exact Finset.mem_inter.mpr ⟨hxS, hxL⟩
      have := Finset.card_le_card hsub
      omega
  have hZ_ge : ∀ S : OMA.S_arxiv_2610_17884.StableSets G k,
      ¬ (S.val ∩ R).Nonempty → ¬ 2 ≤ (S.val ∩ leaves).card → k - 1 ≤ (S.val ∩ Z).card := by
    intro S hR hL
    have hsub : S.val ⊆ (S.val ∩ claw) ∪ (S.val ∩ Z) := by
      intro x hxS
      by_cases hxC : x ∈ claw
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxS, hxC⟩)
      · have hx_rest : x ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxC⟩
        have hx_not_R : x ∉ R := fun hxR => hR ⟨x, Finset.mem_inter.mpr ⟨hxS, hxR⟩⟩
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxS, Finset.mem_sdiff.mpr ⟨hx_rest, hx_not_R⟩⟩)
    have hle1 : S.val.card ≤ ((S.val ∩ claw) ∪ (S.val ∩ Z)).card := Finset.card_le_card hsub
    have hle2 : ((S.val ∩ claw) ∪ (S.val ∩ Z)).card ≤ (S.val ∩ claw).card + (S.val ∩ Z).card :=
      Finset.card_union_le _ _
    have hcl := hclaw_le_one S hL
    have hSc := S.property.1
    omega
  let ψ : OMA.S_arxiv_2610_17884.StableSets G k → Fin (n - 2 * k + 1) := fun S =>
    if hR : (S.val ∩ R).Nonempty then
      let u := (S.val ∩ R).min' hR
      have huR : u ∈ R := (Finset.mem_inter.mp (Finset.min'_mem _ hR)).2
      ⟨(eqv ⟨u, huR⟩).val, by omega⟩
    else if hL : 2 ≤ (S.val ∩ leaves).card then
      ⟨n - 2 * k - 1, by omega⟩
    else
      ⟨n - 2 * k, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk ψ ?_⟩
  intro S T hadj heq
  change Disjoint S.val T.val at hadj
  have hval : (ψ S).val = (ψ T).val := congrArg Fin.val heq
  by_cases hRS : (S.val ∩ R).Nonempty <;> by_cases hRT : (T.val ∩ R).Nonempty
  · simp only [ψ, hRS, hRT, ↓reduceDIte] at hval
    have heqv_eq :
        eqv ⟨(S.val ∩ R).min' hRS, (Finset.mem_inter.mp (Finset.min'_mem _ hRS)).2⟩ =
        eqv ⟨(T.val ∩ R).min' hRT, (Finset.mem_inter.mp (Finset.min'_mem _ hRT)).2⟩ :=
      Fin.ext hval
    have hu_eq : (S.val ∩ R).min' hRS = (T.val ∩ R).min' hRT :=
      congrArg Subtype.val (eqv.injective heqv_eq)
    have huS_S : (S.val ∩ R).min' hRS ∈ S.val := (Finset.mem_inter.mp (Finset.min'_mem _ hRS)).1
    have huT_T : (T.val ∩ R).min' hRT ∈ T.val := (Finset.mem_inter.mp (Finset.min'_mem _ hRT)).1
    rw [hu_eq] at huS_S
    exact Finset.disjoint_left.mp hadj huS_S huT_T
  · simp only [ψ, hRS, hRT, ↓reduceDIte] at hval
    have hlt := (eqv ⟨(S.val ∩ R).min' hRS, (Finset.mem_inter.mp (Finset.min'_mem _ hRS)).2⟩).isLt
    by_cases hLT : 2 ≤ (T.val ∩ leaves).card <;> simp only [hLT, ↓reduceDIte] at hval <;> omega
  · simp only [ψ, hRS, hRT, ↓reduceDIte] at hval
    have hlt := (eqv ⟨(T.val ∩ R).min' hRT, (Finset.mem_inter.mp (Finset.min'_mem _ hRT)).2⟩).isLt
    by_cases hLS : 2 ≤ (S.val ∩ leaves).card <;> simp only [hLS, ↓reduceDIte] at hval <;> omega
  · simp only [ψ, hRS, hRT, ↓reduceDIte] at hval
    by_cases hLS : 2 ≤ (S.val ∩ leaves).card <;> by_cases hLT : 2 ≤ (T.val ∩ leaves).card <;>
      simp only [hLS, hLT, ↓reduceDIte] at hval
    · have hdisjL : Disjoint (S.val ∩ leaves) (T.val ∩ leaves) :=
        hadj.mono Finset.inter_subset_left Finset.inter_subset_left
      have hsubL : (S.val ∩ leaves) ∪ (T.val ∩ leaves) ⊆ leaves :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hcu : ((S.val ∩ leaves) ∪ (T.val ∩ leaves)).card =
          (S.val ∩ leaves).card + (T.val ∩ leaves).card :=
        Finset.card_union_of_disjoint hdisjL
      have hleL : ((S.val ∩ leaves) ∪ (T.val ∩ leaves)).card ≤ leaves.card :=
        Finset.card_le_card hsubL
      omega
    · omega
    · omega
    · have hZS := hZ_ge S hRS hLS
      have hZT := hZ_ge T hRT hLT
      have hdisjZ : Disjoint (S.val ∩ Z) (T.val ∩ Z) :=
        hadj.mono Finset.inter_subset_left Finset.inter_subset_left
      have hsubZ : (S.val ∩ Z) ∪ (T.val ∩ Z) ⊆ Z :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hcuZ : ((S.val ∩ Z) ∪ (T.val ∩ Z)).card = (S.val ∩ Z).card + (T.val ∩ Z).card :=
        Finset.card_union_of_disjoint hdisjZ
      have hleZ : ((S.val ∩ Z) ∪ (T.val ∩ Z)).card ≤ Z.card := Finset.card_le_card hsubZ
      omega

lemma cycleGraph_adj_val {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) :
    (SimpleGraph.cycleGraph m).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val = m - 1) ∨ (u.val = m - 1 ∧ v.val = 0) := by
  match m, hm with
  | d + 3, _ =>
    rw [SimpleGraph.cycleGraph_adj]
    have hsub : ∀ a b : Fin (d + 3), a - b = 1 ↔
        a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val = d + 2) := by
      intro a b
      rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add]
      have h1 : (1 : Fin (d + 3)).val = 1 := rfl
      rw [h1, Nat.add_comm 1 b.val]
      have ha := a.isLt
      have hb := b.isLt
      by_cases hlt : b.val + 1 < d + 3
      · rw [Nat.mod_eq_of_lt hlt]
        omega
      · have hbe : b.val = d + 2 := by omega
        have hmod : (b.val + 1) % (d + 3) = 0 := by rw [hbe]; exact Nat.mod_self (d + 3)
        rw [hmod]
        omega
    rw [hsub u v, hsub v u]
    have hu := u.isLt
    have hv := v.isLt
    omega

lemma walk_mem_of_closed {V : Type*} {H : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S)
    {a b : V} (w : H.Walk a b) (ha : a ∈ S) : b ∈ S := by
  induction w with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)

lemma exists_max_chain {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V) :
    ∃ d : ℕ, (0 < d ∧ ∃ f : Fin d ↪ V, ∀ (i : ℕ) (hi : i + 1 < d), H.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) ∧
      ∀ d' : ℕ, d < d' → ¬ (0 < d' ∧ ∃ f : Fin d' ↪ V, ∀ (i : ℕ) (hi : i + 1 < d'), H.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) := by
  classical
  let m := Fintype.card V
  let P : ℕ → Prop := fun d =>
    0 < d ∧ ∃ f : Fin d ↪ V, ∀ (i : ℕ) (hi : i + 1 < d), H.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)
  have hP1 : P 1 := by
    refine ⟨by omega, ⟨fun _ => Classical.arbitrary V, fun a b _ => Subsingleton.elim a b⟩, ?_⟩
    intro i hi; omega
  have hle : ∀ d, P d → d ≤ m := by
    rintro d ⟨_, f, _⟩
    simpa [m] using Fintype.card_le_of_embedding f
  let S := (Finset.range (m + 1)).filter P
  have hne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hle 1 hP1; omega), hP1⟩⟩
  let d := S.max' hne
  have hd_mem : d ∈ S := Finset.max'_mem S hne
  refine ⟨d, (Finset.mem_filter.mp hd_mem).2, ?_⟩
  intro d' hlt hd'
  have hd'_mem : d' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hle d' hd'; omega), hd'⟩
  have := Finset.le_max' S d' hd'_mem
  omega

lemma right_ext_mem {V : Type*} {H : SimpleGraph V} {d : ℕ} (hd : 0 < d)
    (f : Fin d ↪ V)
    (hf : ∀ (i : ℕ) (hi : i + 1 < d), H.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    (hno : ¬ (0 < d + 1 ∧ ∃ f' : Fin (d + 1) ↪ V, ∀ (i : ℕ) (hi : i + 1 < d + 1), H.Adj (f' ⟨i, by omega⟩) (f' ⟨i + 1, hi⟩)))
    {w : V} (hadj : H.Adj (f ⟨d - 1, by omega⟩) w) :
    ∃ j : Fin d, f j = w := by
  by_contra hnot
  apply hno
  refine ⟨by omega, ⟨fun j => if hj : j.val < d then f ⟨j.val, hj⟩ else w, ?_⟩, ?_⟩
  · intro a b hab
    dsimp only at hab
    split_ifs at hab with ha hb hb
    · have hfeq : (⟨a.val, ha⟩ : Fin d) = ⟨b.val, hb⟩ := f.injective hab
      have hval : a.val = b.val := by simpa [Fin.ext_iff] using hfeq
      exact Fin.ext hval
    · exact False.elim (hnot ⟨⟨a.val, ha⟩, hab⟩)
    · exact False.elim (hnot ⟨⟨b.val, hb⟩, hab.symm⟩)
    · have ha_lt := a.isLt
      have hb_lt := b.isLt
      exact Fin.ext (by omega)
  · intro i hi
    change H.Adj (if hj : i < d then f ⟨i, hj⟩ else w) (if hj : i + 1 < d then f ⟨i + 1, hj⟩ else w)
    by_cases hi2 : i + 1 < d
    · have h1 : i < d := by omega
      rw [dif_pos h1, dif_pos hi2]
      exact hf i hi2
    · have h1 : i < d := by omega
      rw [dif_pos h1, dif_neg hi2]
      have heq : (⟨i, h1⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
      exact hadj

lemma connected_deg_le_two_iso {V : Type*} [Fintype V] [Nonempty V] (H : SimpleGraph V)
    (hconn : H.Connected)
    (hdeg : ∀ v : V, ((Finset.univ : Finset V).filter (fun w => @Decidable.decide (H.Adj v w) (Classical.propDecidable _))).card ≤ 2) :
    (∃ m : ℕ, 0 < m ∧ Nonempty (H ≃g SimpleGraph.pathGraph m)) ∨
    (∃ m : ℕ, 3 ≤ m ∧ Nonempty (H ≃g SimpleGraph.cycleGraph m)) := by
  classical
  obtain ⟨d, ⟨hd, f, hf⟩, hmax⟩ := exists_max_chain H
  have hno : ¬ (0 < d + 1 ∧ ∃ f' : Fin (d + 1) ↪ V, ∀ (i : ℕ) (hi : i + 1 < d + 1), H.Adj (f' ⟨i, by omega⟩) (f' ⟨i + 1, hi⟩)) :=
    hmax (d + 1) (by omega)
  have hright : ∀ w : V, H.Adj (f ⟨d - 1, by omega⟩) w → ∃ j : Fin d, f j = w :=
    fun w hw => right_ext_mem hd f hf hno hw
  let f_rev : Fin d ↪ V :=
    ⟨fun j => f ⟨d - 1 - j.val, by omega⟩, by
      intro a b hab
      have hfeq := f.injective hab
      have hval : d - 1 - a.val = d - 1 - b.val := by simpa [Fin.ext_iff] using hfeq
      have ha := a.isLt; have hb := b.isLt
      exact Fin.ext (by omega)⟩
  have hf_rev : ∀ (i : ℕ) (hi : i + 1 < d), H.Adj (f_rev ⟨i, by omega⟩) (f_rev ⟨i + 1, hi⟩) := by
    intro i hi
    change H.Adj (f ⟨d - 1 - i, by omega⟩) (f ⟨d - 1 - (i + 1), by omega⟩)
    have hstep := hf (d - 2 - i) (by omega)
    have heq1 : (⟨d - 2 - i, by omega⟩ : Fin d) = ⟨d - 1 - (i + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    have heq2 : (⟨d - 2 - i + 1, by omega⟩ : Fin d) = ⟨d - 1 - i, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq1, heq2] at hstep
    exact hstep.symm
  have hleft : ∀ w : V, H.Adj (f ⟨0, hd⟩) w → ∃ j : Fin d, f j = w := by
    intro w hw
    have hw_rev : H.Adj (f_rev ⟨d - 1, by omega⟩) w := by
      change H.Adj (f ⟨d - 1 - (d - 1), by omega⟩) w
      have heq : (⟨d - 1 - (d - 1), by omega⟩ : Fin d) = ⟨0, hd⟩ := Fin.ext (by dsimp; omega)
      rw [heq]; exact hw
    obtain ⟨j, rfl⟩ := right_ext_mem hd f_rev hf_rev hno hw_rev
    exact ⟨⟨d - 1 - j.val, by omega⟩, rfl⟩
  have hint : ∀ (j : Fin d) (_hj0 : 0 < j.val) (hj1 : j.val + 1 < d),
      ∀ w : V, H.Adj (f j) w → w = f ⟨j.val - 1, by omega⟩ ∨ w = f ⟨j.val + 1, hj1⟩ := by
    intro j _hj0 hj1 w hw
    let nbrs : Finset V := Finset.univ.filter (fun x => H.Adj (f j) x)
    have hnbrs_card : nbrs.card ≤ 2 := by
      have heq : nbrs = (Finset.univ : Finset V).filter (fun x => @Decidable.decide (H.Adj (f j) x) (Classical.propDecidable _)) := by
        ext x; simp [nbrs]
      rw [heq]; exact hdeg (f j)
    let u1 : V := f ⟨j.val - 1, by omega⟩
    let u2 : V := f ⟨j.val + 1, by omega⟩
    have hu1 : u1 ∈ nbrs := by
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      have h := hf (j.val - 1) (by omega)
      have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
      rw [heq] at h
      exact h.symm
    have hu2 : u2 ∈ nbrs := by
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      have h := hf j.val hj1
      have heq : (⟨j.val, by omega⟩ : Fin d) = j := Fin.ext rfl
      rw [heq] at h
      exact h
    have hne12 : u1 ≠ u2 := by
      intro heq
      have hfeq := f.injective heq
      have hval : j.val - 1 = j.val + 1 := by simpa [Fin.ext_iff] using congrArg Fin.val hfeq
      omega
    have hpair_sub : ({u1, u2} : Finset V) ⊆ nbrs := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hu1
      · rw [Finset.mem_singleton.mp hx2]; exact hu2
    have hpair_card : ({u1, u2} : Finset V).card = 2 := Finset.card_pair hne12
    have heq_nbrs : ({u1, u2} : Finset V) = nbrs :=
      Finset.eq_of_subset_of_card_le hpair_sub (by omega)
    have hw_in : w ∈ ({u1, u2} : Finset V) := by
      rw [heq_nbrs]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
    simpa [u1, u2] using hw_in
  have hclosed : ∀ u ∈ Set.range f, ∀ v, H.Adj u v → v ∈ Set.range f := by
    rintro _ ⟨j, rfl⟩ v hv
    by_cases hj0 : j.val = 0
    · have hj_eq : j = ⟨0, hd⟩ := Fin.ext hj0
      rw [hj_eq] at hv
      exact hleft v hv
    · by_cases hj1 : j.val + 1 < d
      · rcases hint j (by omega) hj1 v hv with rfl | rfl
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · have hj_eq : j = ⟨d - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        rw [hj_eq] at hv
        exact hright v hv
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨w⟩ := hconn.preconnected (f ⟨0, hd⟩) x
    exact walk_mem_of_closed hclosed w ⟨⟨0, hd⟩, rfl⟩
  let e : Fin d ≃ V := Equiv.ofBijective f ⟨f.injective, hsurj⟩
  have he_apply : ∀ i : Fin d, e i = f i := fun _ => rfl
  by_cases hd2 : d ≤ 2
  · left
    have hiso : SimpleGraph.pathGraph d ≃g H :=
      { toEquiv := e
        map_rel_iff' := by
          intro i j
          rw [SimpleGraph.pathGraph_adj, he_apply, he_apply]
          have hi := i.isLt; have hj := j.isLt
          constructor
          · intro hadj
            have hne : i ≠ j := fun h => H.loopless.irrefl (f i) (h ▸ hadj)
            have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
            omega
          · intro h
            rcases h with h1 | h2
            · have hstep := hf i.val (by omega)
              have he1 : (⟨i.val, by omega⟩ : Fin d) = i := Fin.ext rfl
              have he2 : (⟨i.val + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
              rw [he1, he2] at hstep; exact hstep
            · have hstep := (hf j.val (by omega)).symm
              have he1 : (⟨j.val + 1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
              have he2 : (⟨j.val, by omega⟩ : Fin d) = j := Fin.ext rfl
              rw [he1, he2] at hstep; exact hstep }
    exact ⟨d, hd, ⟨hiso.symm⟩⟩
  · have hd3 : 3 ≤ d := by omega
    by_cases hwrap : H.Adj (f ⟨0, hd⟩) (f ⟨d - 1, by omega⟩)
    · right
      have hiso : SimpleGraph.cycleGraph d ≃g H :=
        { toEquiv := e
          map_rel_iff' := by
            intro i j
            rw [cycleGraph_adj_val hd3, he_apply, he_apply]
            have hi := i.isLt; have hj := j.isLt
            constructor
            · intro hadj
              have hne : i.val ≠ j.val := fun h => H.loopless.irrefl (f i) (Fin.ext h ▸ hadj)
              by_cases hi_int : 0 < i.val ∧ i.val + 1 < d
              · rcases hint i hi_int.1 hi_int.2 (f j) hadj with h1 | h2
                · have hval : j.val = i.val - 1 := by simpa [Fin.ext_iff] using f.injective h1
                  omega
                · have hval : j.val = i.val + 1 := by simpa [Fin.ext_iff] using f.injective h2
                  omega
              · by_cases hj_int : 0 < j.val ∧ j.val + 1 < d
                · rcases hint j hj_int.1 hj_int.2 (f i) hadj.symm with h1 | h2
                  · have hval : i.val = j.val - 1 := by simpa [Fin.ext_iff] using f.injective h1
                    omega
                  · have hval : i.val = j.val + 1 := by simpa [Fin.ext_iff] using f.injective h2
                    omega
                · omega
            · intro h
              rcases h with h1 | h2 | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hstep := hf i.val (by omega)
                have he1 : (⟨i.val, by omega⟩ : Fin d) = i := Fin.ext rfl
                have he2 : (⟨i.val + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
                rw [he1, he2] at hstep; exact hstep
              · have hstep := (hf j.val (by omega)).symm
                have he1 : (⟨j.val + 1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
                have he2 : (⟨j.val, by omega⟩ : Fin d) = j := Fin.ext rfl
                rw [he1, he2] at hstep; exact hstep
              · have he1 : (⟨0, hd⟩ : Fin d) = i := Fin.ext h1.symm
                have he2 : (⟨d - 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
                rw [← he1, ← he2]; exact hwrap
              · have he1 : (⟨d - 1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
                have he2 : (⟨0, hd⟩ : Fin d) = j := Fin.ext h2.symm
                rw [← he1, ← he2]; exact hwrap.symm }
      exact ⟨d, hd3, ⟨hiso.symm⟩⟩
    · left
      have hiso : SimpleGraph.pathGraph d ≃g H :=
        { toEquiv := e
          map_rel_iff' := by
            intro i j
            rw [SimpleGraph.pathGraph_adj, he_apply, he_apply]
            have hi := i.isLt; have hj := j.isLt
            constructor
            · intro hadj
              have hne : i.val ≠ j.val := fun h => H.loopless.irrefl (f i) (Fin.ext h ▸ hadj)
              by_cases hi_int : 0 < i.val ∧ i.val + 1 < d
              · rcases hint i hi_int.1 hi_int.2 (f j) hadj with h1 | h2
                · have hval : j.val = i.val - 1 := by simpa [Fin.ext_iff] using f.injective h1
                  omega
                · have hval : j.val = i.val + 1 := by simpa [Fin.ext_iff] using f.injective h2
                  omega
              · by_cases hj_int : 0 < j.val ∧ j.val + 1 < d
                · rcases hint j hj_int.1 hj_int.2 (f i) hadj.symm with h1 | h2
                  · have hval : i.val = j.val - 1 := by simpa [Fin.ext_iff] using f.injective h1
                    omega
                  · have hval : i.val = j.val + 1 := by simpa [Fin.ext_iff] using f.injective h2
                    omega
                · exfalso
                  rcases (by omega : (i.val = 0 ∧ j.val = d - 1) ∨ (i.val = d - 1 ∧ j.val = 0)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · have he1 : (⟨0, hd⟩ : Fin d) = i := Fin.ext h1.symm
                    have he2 : (⟨d - 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
                    rw [← he1, ← he2] at hadj; exact hwrap hadj
                  · have he1 : (⟨d - 1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
                    have he2 : (⟨0, hd⟩ : Fin d) = j := Fin.ext h2.symm
                    rw [← he1, ← he2] at hadj; exact hwrap hadj.symm
            · intro h
              rcases h with h1 | h2
              · have hstep := hf i.val (by omega)
                have he1 : (⟨i.val, by omega⟩ : Fin d) = i := Fin.ext rfl
                have he2 : (⟨i.val + 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp; omega)
                rw [he1, he2] at hstep; exact hstep
              · have hstep := (hf j.val (by omega)).symm
                have he1 : (⟨j.val + 1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
                have he2 : (⟨j.val, by omega⟩ : Fin d) = j := Fin.ext rfl
                rw [he1, he2] at hstep; exact hstep }
      exact ⟨d, hd, ⟨hiso.symm⟩⟩

lemma cycle_indep_not_consec {m : ℕ} (hm : 3 ≤ m) {I : Finset (Fin m)}
    (hind : (SimpleGraph.cycleGraph m).IsIndepSet (I : Set (Fin m)))
    (x : ℕ) (hx : x + 1 < m) :
    ¬ ((⟨x, by omega⟩ : Fin m) ∈ I ∧ (⟨x + 1, hx⟩ : Fin m) ∈ I) := by
  rintro ⟨h1, h2⟩
  have hne : (⟨x, by omega⟩ : Fin m) ≠ ⟨x + 1, hx⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hadj : (SimpleGraph.cycleGraph m).Adj ⟨x, by omega⟩ ⟨x + 1, hx⟩ := by
    rw [cycleGraph_adj_val hm]; left; rfl
  exact hind h1 h2 hne hadj

lemma cycle_indep_not_wrap {m : ℕ} (hm : 3 ≤ m) {I : Finset (Fin m)}
    (hind : (SimpleGraph.cycleGraph m).IsIndepSet (I : Set (Fin m))) :
    ¬ ((⟨0, by omega⟩ : Fin m) ∈ I ∧ (⟨m - 1, by omega⟩ : Fin m) ∈ I) := by
  rintro ⟨h1, h2⟩
  have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hadj : (SimpleGraph.cycleGraph m).Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩ := by
    rw [cycleGraph_adj_val hm]; right; right; left; exact ⟨rfl, rfl⟩
  exact hind h1 h2 hne hadj

lemma indep_filter_pair_le {m : ℕ} (hm : 3 ≤ m) {I : Finset (Fin m)}
    (hind : (SimpleGraph.cycleGraph m).IsIndepSet (I : Set (Fin m)))
    (δ r : ℕ) (hδr : δ + 2 * r ≤ m) :
    (I.filter (fun x : Fin m => δ ≤ x.val ∧ x.val < δ + 2 * r)).card ≤ r := by
  induction r with
  | zero =>
    have hempty : I.filter (fun x : Fin m => δ ≤ x.val ∧ x.val < δ + 2 * 0) = ∅ := by
      ext x; simp
    rw [hempty]
    simp
  | succ r ih =>
    let A := I.filter (fun x : Fin m => δ ≤ x.val ∧ x.val < δ + 2 * r)
    let u : Fin m := ⟨δ + 2 * r, by omega⟩
    let v : Fin m := ⟨δ + 2 * r + 1, by omega⟩
    let B := I.filter (fun x : Fin m => x = u ∨ x = v)
    have hsub : I.filter (fun x : Fin m => δ ≤ x.val ∧ x.val < δ + 2 * (r + 1)) ⊆ A ∪ B := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      by_cases hlt : x.val < δ + 2 * r
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx.1, hx.2.1, hlt⟩)
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hx.1, ?_⟩
        by_cases heq : x.val = δ + 2 * r
        · left; exact Fin.ext heq
        · right; exact Fin.ext (by dsimp [v]; omega)
    have hB_le : B.card ≤ 1 := by
      have hnot := cycle_indep_not_consec hm hind (δ + 2 * r) (by omega)
      by_cases hu : u ∈ I
      · have hv : v ∉ I := fun hv => hnot ⟨hu, hv⟩
        have hBsub : B ⊆ {u} := by
          intro x hx
          obtain ⟨hxI, hxu | hxv⟩ := Finset.mem_filter.mp hx
          · rw [hxu]; exact Finset.mem_singleton_self u
          · exact False.elim (hv (hxv ▸ hxI))
        exact le_trans (Finset.card_le_card hBsub) (by simp)
      · have hBsub : B ⊆ {v} := by
          intro x hx
          obtain ⟨hxI, hxu | hxv⟩ := Finset.mem_filter.mp hx
          · exact False.elim (hu (hxu ▸ hxI))
          · rw [hxv]; exact Finset.mem_singleton_self v
        exact le_trans (Finset.card_le_card hBsub) (by simp)
    have hA_le : A.card ≤ r := ih (by omega)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le A B
    omega

lemma odd_cycle_indep_card_le {r : ℕ} (hr : 1 ≤ r) {I : Finset (Fin (2 * r + 1))}
    (hind : (SimpleGraph.cycleGraph (2 * r + 1)).IsIndepSet (I : Set (Fin (2 * r + 1)))) :
    I.card ≤ r := by
  have hm : 3 ≤ 2 * r + 1 := by omega
  by_contra hgt
  have hlast : (⟨2 * r, by omega⟩ : Fin (2 * r + 1)) ∈ I := by
    by_contra hni
    have hsub : I ⊆ I.filter (fun x => 0 ≤ x.val ∧ x.val < 0 + 2 * r) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨hx, Nat.zero_le _, ?_⟩
      have hxlt := x.isLt
      by_contra hge2
      have heq : x = ⟨2 * r, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hni (heq ▸ hx)
    have hle := le_trans (Finset.card_le_card hsub) (indep_filter_pair_le hm hind 0 r (by omega))
    omega
  have hzero : (⟨0, by omega⟩ : Fin (2 * r + 1)) ∈ I := by
    by_contra hni
    have hsub : I ⊆ I.filter (fun x => 1 ≤ x.val ∧ x.val < 1 + 2 * r) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨hx, ?_, by have := x.isLt; omega⟩
      by_contra hlt1
      have heq : x = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hni (heq ▸ hx)
    have hle := le_trans (Finset.card_le_card hsub) (indep_filter_pair_le hm hind 1 r (by omega))
    omega
  exact cycle_indep_not_wrap hm hind ⟨hzero, hlast⟩

lemma even_cycle_indep_card_le {r : ℕ} (hr : 2 ≤ r) {I : Finset (Fin (2 * r))}
    (hind : (SimpleGraph.cycleGraph (2 * r)).IsIndepSet (I : Set (Fin (2 * r)))) :
    I.card ≤ r := by
  have hm : 3 ≤ 2 * r := by omega
  have heq : I = I.filter (fun x => 0 ≤ x.val ∧ x.val < 0 + 2 * r) := by
    ext x; simp
  rw [heq]
  exact indep_filter_pair_le hm hind 0 r (by omega)

lemma even_cycle_max_odd_all {r : ℕ} (hr : 2 ≤ r) {I : Finset (Fin (2 * r))}
    (hind : (SimpleGraph.cycleGraph (2 * r)).IsIndepSet (I : Set (Fin (2 * r))))
    (hcard : I.card = r)
    (hodd : ∃ x ∈ I, x.val % 2 = 1) :
    ∀ t : ℕ, (ht : t < r) → (⟨2 * t + 1, by omega⟩ : Fin (2 * r)) ∈ I := by
  have hm : 3 ≤ 2 * r := by omega
  have hpair : ∀ t : ℕ, (ht : t < r) →
      (⟨2 * t, by omega⟩ : Fin (2 * r)) ∈ I ∨ (⟨2 * t + 1, by omega⟩ : Fin (2 * r)) ∈ I := by
    intro t ht
    by_contra hneither
    let L := I.filter (fun x => 0 ≤ x.val ∧ x.val < 0 + 2 * t)
    let R := I.filter (fun x => (2 * t + 2) ≤ x.val ∧ x.val < (2 * t + 2) + 2 * (r - 1 - t))
    have hsub : I ⊆ L ∪ R := by
      intro x hx
      by_cases hlt : x.val < 2 * t
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, Nat.zero_le _, by omega⟩)
      · by_cases hge : 2 * t + 2 ≤ x.val
        · apply Finset.mem_union_right
          refine Finset.mem_filter.mpr ⟨hx, hge, ?_⟩
          have := x.isLt; omega
        · by_cases heq : x.val = 2 * t
          · have hx_eq : x = (⟨2 * t, by omega⟩ : Fin (2 * r)) := Fin.ext heq
            exact False.elim (hneither (Or.inl (hx_eq ▸ hx)))
          · have hx_eq : x = (⟨2 * t + 1, by omega⟩ : Fin (2 * r)) := Fin.ext (by dsimp; omega)
            exact False.elim (hneither (Or.inr (hx_eq ▸ hx)))
    have hL : L.card ≤ t := indep_filter_pair_le hm hind 0 t (by omega)
    have hR : R.card ≤ r - 1 - t := indep_filter_pair_le hm hind (2 * t + 2) (r - 1 - t) (by omega)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le L R
    omega
  have hstep : ∀ s : ℕ, (hs : s + 1 < r) →
      (⟨2 * s + 1, by omega⟩ : Fin (2 * r)) ∈ I →
      (⟨2 * (s + 1) + 1, by omega⟩ : Fin (2 * r)) ∈ I := by
    intro s hs hmem
    have hnot_even : (⟨2 * (s + 1), by omega⟩ : Fin (2 * r)) ∉ I := by
      intro hev
      exact cycle_indep_not_consec hm hind (2 * s + 1) (by omega) ⟨hmem, hev⟩
    rcases hpair (s + 1) hs with h1 | h2
    · exact False.elim (hnot_even h1)
    · exact h2
  have hfrom_one : (⟨1, by omega⟩ : Fin (2 * r)) ∈ I →
      ∀ t : ℕ, (ht : t < r) → (⟨2 * t + 1, by omega⟩ : Fin (2 * r)) ∈ I := by
    intro h1 t
    induction t with
    | zero => intro _; exact h1
    | succ t ih =>
      intro ht
      exact hstep t ht (ih (by omega))
  have hto_last : ∀ d s : ℕ, s + d = r - 1 → (hs : s < r) →
      (⟨2 * s + 1, by omega⟩ : Fin (2 * r)) ∈ I →
      (⟨2 * (r - 1) + 1, by omega⟩ : Fin (2 * r)) ∈ I := by
    intro d
    induction d with
    | zero =>
      intro s hsd hs hmem
      have hse : s = r - 1 := by omega
      subst s; exact hmem
    | succ d ih =>
      intro s hsd hs hmem
      exact ih (s + 1) (by omega) (by omega) (hstep s (by omega) hmem)
  obtain ⟨x0, hx0I, hx0odd⟩ := hodd
  let s0 := x0.val / 2
  have hs0_lt : s0 < r := by have := x0.isLt; omega
  have hx0_eq : (⟨2 * s0 + 1, by omega⟩ : Fin (2 * r)) = x0 := Fin.ext (by dsimp [s0]; omega)
  have hs0_mem : (⟨2 * s0 + 1, by omega⟩ : Fin (2 * r)) ∈ I := by rw [hx0_eq]; exact hx0I
  have hlast_mem : (⟨2 * (r - 1) + 1, by omega⟩ : Fin (2 * r)) ∈ I :=
    hto_last (r - 1 - s0) s0 (by omega) hs0_lt hs0_mem
  have hnot0 : (⟨0, by omega⟩ : Fin (2 * r)) ∉ I := by
    intro h0
    have hl' : (⟨2 * r - 1, by omega⟩ : Fin (2 * r)) ∈ I := by
      have heq : (⟨2 * r - 1, by omega⟩ : Fin (2 * r)) = ⟨2 * (r - 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq]; exact hlast_mem
    exact cycle_indep_not_wrap hm hind ⟨h0, hl'⟩
  have h1_mem : (⟨1, by omega⟩ : Fin (2 * r)) ∈ I := by
    rcases hpair 0 (by omega) with h0 | h1
    · exact False.elim (hnot0 h0)
    · exact h1
  exact hfrom_one h1_mem

lemma stableKneser_colorable_of_odd_cycle {k n r : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    (hr1 : 1 ≤ r) (hrk : 2 * r + 1 ≤ 2 * k - 1)
    (G : SimpleGraph (Fin n)) (f : Fin (2 * r + 1) ↪ Fin n)
    (hf : ∀ i j, (SimpleGraph.cycleGraph (2 * r + 1)).Adj i j → G.Adj (f i) (f j)) :
    (OMA.S_arxiv_2610_17884.stableKneser G k (by omega)).Colorable (n - 2 * k + 1) := by
  classical
  let C : Finset (Fin n) := Finset.univ.map f
  have hC_card : C.card = 2 * r + 1 := by simp [C]
  let rest : Finset (Fin n) := Finset.univ \ C
  have hrest_card : rest.card = n - (2 * r + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin, hC_card]
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq (s := rest) (n := n - 2 * k) (by omega)
  let Z : Finset (Fin n) := rest \ R
  have hZ_card : Z.card = 2 * k - (2 * r + 1) := by
    rw [Finset.card_sdiff_of_subset hR_sub, hrest_card, hR_card]; omega
  let eqv : {x : Fin n // x ∈ R} ≃ Fin (n - 2 * k) :=
    Fintype.equivFinOfCardEq (by simp [hR_card])
  have hZ_ge : ∀ S : OMA.S_arxiv_2610_17884.StableSets G k,
      ¬ (S.val ∩ R).Nonempty → k - r ≤ (S.val ∩ Z).card := by
    intro S hR
    let pre : Finset (Fin (2 * r + 1)) := Finset.univ.filter (fun i => f i ∈ S.val)
    have hmap : pre.map f = S.val ∩ C := by
      ext x
      simp only [pre, C, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, ⟨i, rfl⟩⟩
      · rintro ⟨hx, ⟨i, rfl⟩⟩; exact ⟨i, hx, rfl⟩
    have hind_pre : (SimpleGraph.cycleGraph (2 * r + 1)).IsIndepSet (pre : Set (Fin (2 * r + 1))) := by
      intro i hi j hj hij hadj
      simp only [pre, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact S.property.2 hi hj (fun h => hij (f.injective h)) (hf i j hadj)
    have hC_le : (S.val ∩ C).card ≤ r := by
      rw [← hmap, Finset.card_map]
      exact odd_cycle_indep_card_le hr1 hind_pre
    have hsub : S.val ⊆ (S.val ∩ C) ∪ (S.val ∩ Z) := by
      intro x hxS
      by_cases hxC : x ∈ C
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxS, hxC⟩)
      · have hx_rest : x ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxC⟩
        have hx_not_R : x ∉ R := fun hxR => hR ⟨x, Finset.mem_inter.mpr ⟨hxS, hxR⟩⟩
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxS, Finset.mem_sdiff.mpr ⟨hx_rest, hx_not_R⟩⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S.val ∩ C) (S.val ∩ Z)
    have hSc := S.property.1
    omega
  let ψ : OMA.S_arxiv_2610_17884.StableSets G k → Fin (n - 2 * k + 1) := fun S =>
    if hR : (S.val ∩ R).Nonempty then
      ⟨(eqv ⟨(S.val ∩ R).min' hR, (Finset.mem_inter.mp (Finset.min'_mem _ hR)).2⟩).val, by omega⟩
    else
      ⟨n - 2 * k, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk ψ ?_⟩
  intro S T hadj heq
  change Disjoint S.val T.val at hadj
  have hval : (ψ S).val = (ψ T).val := congrArg Fin.val heq
  by_cases hRS : (S.val ∩ R).Nonempty <;> by_cases hRT : (T.val ∩ R).Nonempty <;>
    simp only [ψ, hRS, hRT, ↓reduceDIte] at hval
  · have heqv_eq := Fin.ext hval
    have hu_eq : (S.val ∩ R).min' hRS = (T.val ∩ R).min' hRT :=
      congrArg Subtype.val (eqv.injective heqv_eq)
    have huS : (S.val ∩ R).min' hRS ∈ S.val := (Finset.mem_inter.mp (Finset.min'_mem _ hRS)).1
    have huT : (T.val ∩ R).min' hRT ∈ T.val := (Finset.mem_inter.mp (Finset.min'_mem _ hRT)).1
    rw [hu_eq] at huS
    exact Finset.disjoint_left.mp hadj huS huT
  · have := (eqv ⟨(S.val ∩ R).min' hRS, (Finset.mem_inter.mp (Finset.min'_mem _ hRS)).2⟩).isLt
    omega
  · have := (eqv ⟨(T.val ∩ R).min' hRT, (Finset.mem_inter.mp (Finset.min'_mem _ hRT)).2⟩).isLt
    omega
  · have hZS := hZ_ge S hRS
    have hZT := hZ_ge T hRT
    have hdisjZ : Disjoint (S.val ∩ Z) (T.val ∩ Z) :=
      hadj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hsubZ : (S.val ∩ Z) ∪ (T.val ∩ Z) ⊆ Z :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hcuZ := Finset.card_union_of_disjoint hdisjZ
    have hleZ := Finset.card_le_card hsubZ
    omega

lemma evens_card_eq (r : ℕ) :
    ((Finset.univ : Finset (Fin (2 * r))).filter (fun x : Fin (2 * r) => x.val % 2 = 0)).card = r := by
  have hbij : ((Finset.univ : Finset (Fin (2 * r))).filter (fun x : Fin (2 * r) => x.val % 2 = 0)) =
      (Finset.range r).attach.image (fun t => (⟨2 * t.1, by have := Finset.mem_range.mp t.2; omega⟩ : Fin (2 * r))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists]
    constructor
    · intro hx
      refine ⟨x.val / 2, Finset.mem_range.mpr (by have := x.isLt; omega), ?_⟩
      ext; dsimp; omega
    · rintro ⟨t, ht, rfl⟩
      dsimp; omega
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    apply Subtype.ext
    have hval : 2 * a.1 = 2 * b.1 := by simpa [Fin.ext_iff] using hab
    omega

lemma stableKneser_colorable_of_even_cycle {k n r : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    (hr2 : 2 ≤ r) (hrk : 2 * r ≤ 2 * k)
    (G : SimpleGraph (Fin n)) (f : Fin (2 * r) ↪ Fin n)
    (hf : ∀ i j, (SimpleGraph.cycleGraph (2 * r)).Adj i j → G.Adj (f i) (f j)) :
    (OMA.S_arxiv_2610_17884.stableKneser G k (by omega)).Colorable (n - 2 * k + 1) := by
  classical
  let C : Finset (Fin n) := Finset.univ.map f
  have hC_card : C.card = 2 * r := by simp [C]
  let rest : Finset (Fin n) := Finset.univ \ C
  have hrest_card : rest.card = n - 2 * r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin, hC_card]
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq (s := rest) (n := n - 2 * k - 1) (by omega)
  let Z : Finset (Fin n) := rest \ R
  have hZ_card : Z.card = 2 * k + 1 - 2 * r := by
    rw [Finset.card_sdiff_of_subset hR_sub, hrest_card, hR_card]; omega
  let eqv : {x : Fin n // x ∈ R} ≃ Fin (n - 2 * k - 1) :=
    Fintype.equivFinOfCardEq (by simp [hR_card])
  let preOf : OMA.S_arxiv_2610_17884.StableSets G k → Finset (Fin (2 * r)) :=
    fun S => Finset.univ.filter (fun i => f i ∈ S.val)
  have hpre_map : ∀ S, (preOf S).map f = S.val ∩ C := by
    intro S; ext x
    simp only [preOf, C, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, ⟨i, rfl⟩⟩
    · rintro ⟨hx, ⟨i, rfl⟩⟩; exact ⟨i, hx, rfl⟩
  have hpre_ind : ∀ S, (SimpleGraph.cycleGraph (2 * r)).IsIndepSet ((preOf S) : Set (Fin (2 * r))) := by
    intro S i hi j hj hij hadj
    simp only [preOf, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact S.property.2 hi hj (fun h => hij (f.injective h)) (hf i j hadj)
  have hpart : ∀ S : OMA.S_arxiv_2610_17884.StableSets G k,
      ¬ (S.val ∩ R).Nonempty → k ≤ (preOf S).card + (S.val ∩ Z).card := by
    intro S hR
    have hsub : S.val ⊆ (S.val ∩ C) ∪ (S.val ∩ Z) := by
      intro x hxS
      by_cases hxC : x ∈ C
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxS, hxC⟩)
      · have hx_rest : x ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxC⟩
        have hx_not_R : x ∉ R := fun hxR => hR ⟨x, Finset.mem_inter.mpr ⟨hxS, hxR⟩⟩
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hxS, Finset.mem_sdiff.mpr ⟨hx_rest, hx_not_R⟩⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (S.val ∩ C) (S.val ∩ Z)
    have h3 : (S.val ∩ C).card = (preOf S).card := by rw [← hpre_map S, Finset.card_map]
    have hSc := S.property.1
    omega
  let ψ : OMA.S_arxiv_2610_17884.StableSets G k → Fin (n - 2 * k + 1) := fun S =>
    if hR : (S.val ∩ R).Nonempty then
      ⟨(eqv ⟨(S.val ∩ R).min' hR, (Finset.mem_inter.mp (Finset.min'_mem _ hR)).2⟩).val, by omega⟩
    else if hodd : ∃ i ∈ preOf S, i.val % 2 = 1 then
      ⟨n - 2 * k - 1, by omega⟩
    else
      ⟨n - 2 * k, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk ψ ?_⟩
  intro S T hadj heq
  change Disjoint S.val T.val at hadj
  have hval : (ψ S).val = (ψ T).val := congrArg Fin.val heq
  by_cases hRS : (S.val ∩ R).Nonempty <;> by_cases hRT : (T.val ∩ R).Nonempty
  · simp only [ψ, hRS, hRT, ↓reduceDIte] at hval
    have hu_eq : (S.val ∩ R).min' hRS = (T.val ∩ R).min' hRT :=
      congrArg Subtype.val (eqv.injective (Fin.ext hval))
    have huS : (S.val ∩ R).min' hRS ∈ S.val := (Finset.mem_inter.mp (Finset.min'_mem _ hRS)).1
    have huT : (T.val ∩ R).min' hRT ∈ T.val := (Finset.mem_inter.mp (Finset.min'_mem _ hRT)).1
    rw [hu_eq] at huS
    exact Finset.disjoint_left.mp hadj huS huT
  · simp only [ψ, hRS, hRT, ↓reduceDIte] at hval
    have hlt := (eqv ⟨(S.val ∩ R).min' hRS, (Finset.mem_inter.mp (Finset.min'_mem _ hRS)).2⟩).isLt
    by_cases hOT : ∃ i ∈ preOf T, i.val % 2 = 1 <;> simp only [hOT, ↓reduceDIte] at hval <;> omega
  · simp only [ψ, hRS, hRT, ↓reduceDIte] at hval
    have hlt := (eqv ⟨(T.val ∩ R).min' hRT, (Finset.mem_inter.mp (Finset.min'_mem _ hRT)).2⟩).isLt
    by_cases hOS : ∃ i ∈ preOf S, i.val % 2 = 1 <;> simp only [hOS, ↓reduceDIte] at hval <;> omega
  · simp only [ψ, hRS, hRT, ↓reduceDIte] at hval
    have hdisj_pre : Disjoint (preOf S) (preOf T) := by
      rw [Finset.disjoint_left]
      intro i hiS hiT
      simp only [preOf, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hiT
      exact Finset.disjoint_left.mp hadj hiS hiT
    have hdisjZ : Disjoint (S.val ∩ Z) (T.val ∩ Z) :=
      hadj.mono Finset.inter_subset_left Finset.inter_subset_left
    have hZ_sum : (S.val ∩ Z).card + (T.val ∩ Z).card ≤ Z.card := by
      rw [← Finset.card_union_of_disjoint hdisjZ]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hpS := hpart S hRS
    have hpT := hpart T hRT
    by_cases hOS : ∃ i ∈ preOf S, i.val % 2 = 1 <;> by_cases hOT : ∃ i ∈ preOf T, i.val % 2 = 1 <;>
      simp only [hOS, hOT, ↓reduceDIte] at hval
    · have hleS := even_cycle_indep_card_le hr2 (hpre_ind S)
      have hleT := even_cycle_indep_card_le hr2 (hpre_ind T)
      by_cases heqS : (preOf S).card = r
      · obtain ⟨j, hjT, hjodd⟩ := hOT
        have hall := even_cycle_max_odd_all hr2 (hpre_ind S) heqS hOS (j.val / 2) (by have := j.isLt; omega)
        have hj_eq : (⟨2 * (j.val / 2) + 1, by have := j.isLt; omega⟩ : Fin (2 * r)) = j :=
          Fin.ext (by dsimp; omega)
        exact Finset.disjoint_left.mp hdisj_pre (hj_eq ▸ hall) hjT
      · by_cases heqT : (preOf T).card = r
        · obtain ⟨j, hjS, hjodd⟩ := hOS
          have hall := even_cycle_max_odd_all hr2 (hpre_ind T) heqT hOT (j.val / 2) (by have := j.isLt; omega)
          have hj_eq : (⟨2 * (j.val / 2) + 1, by have := j.isLt; omega⟩ : Fin (2 * r)) = j :=
            Fin.ext (by dsimp; omega)
          exact Finset.disjoint_left.mp hdisj_pre hjS (hj_eq ▸ hall)
        · omega
    · omega
    · omega
    · let evens := (Finset.univ : Finset (Fin (2 * r))).filter (fun x : Fin (2 * r) => x.val % 2 = 0)
      have hsubS : preOf S ⊆ evens := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        by_contra hne0
        exact hOS ⟨i, hi, by omega⟩
      have hsubT : preOf T ⊆ evens := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        by_contra hne0
        exact hOT ⟨i, hi, by omega⟩
      have hpre_sum : (preOf S).card + (preOf T).card ≤ r := by
        calc (preOf S).card + (preOf T).card
            = (preOf S ∪ preOf T).card := (Finset.card_union_of_disjoint hdisj_pre).symm
          _ ≤ evens.card := Finset.card_le_card (Finset.union_subset hsubS hsubT)
          _ = r := evens_card_eq r
      omega

-- Triangle block helper for Lemma 2.9: in H_k, each block {4j+2, 4j+3, 4j+5} has at most 1 element
lemma filter_triangles_card_le (n : ℕ) (A : Finset ℕ)
    (h12 : ∀ j < n, ¬ (4 * j + 2 ∈ A ∧ 4 * j + 3 ∈ A))
    (h13 : ∀ j < n, ¬ (4 * j + 2 ∈ A ∧ 4 * j + 5 ∈ A))
    (h23 : ∀ j < n, ¬ (4 * j + 3 ∈ A ∧ 4 * j + 5 ∈ A)) :
    (A.filter (fun x => ∃ j < n, x = 4 * j + 2 ∨ x = 4 * j + 3 ∨ x = 4 * j + 5)).card ≤ n := by
  induction n with
  | zero =>
    have he : A.filter (fun x => ∃ j < 0, x = 4 * j + 2 ∨ x = 4 * j + 3 ∨ x = 4 * j + 5) = ∅ := by
      ext x; simp
    rw [he]; simp
  | succ n ih =>
    let S0 := A.filter (fun x => ∃ j < n, x = 4 * j + 2 ∨ x = 4 * j + 3 ∨ x = 4 * j + 5)
    let B := A.filter (fun x => x = 4 * n + 2 ∨ x = 4 * n + 3 ∨ x = 4 * n + 5)
    have hsub : A.filter (fun x => ∃ j < n + 1, x = 4 * j + 2 ∨ x = 4 * j + 3 ∨ x = 4 * j + 5) ⊆ S0 ∪ B := by
      intro x hx
      obtain ⟨hxA, j, hj, hxj⟩ := Finset.mem_filter.mp hx
      by_cases hlt : j < n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, j, hlt, hxj⟩)
      · have hjeq : j = n := by omega
        subst j
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxA, hxj⟩)
    have hB_le : B.card ≤ 1 := by
      by_cases ha : 4 * n + 2 ∈ A
      · have hb : 4 * n + 3 ∉ A := fun hb => h12 n (by omega) ⟨ha, hb⟩
        have hc : 4 * n + 5 ∉ A := fun hc => h13 n (by omega) ⟨ha, hc⟩
        have hBsub : B ⊆ {4 * n + 2} := by
          intro x hx
          obtain ⟨hxA, h1 | h2 | h3⟩ := Finset.mem_filter.mp hx
          · rw [h1]; exact Finset.mem_singleton_self _
          · exact False.elim (hb (h2 ▸ hxA))
          · exact False.elim (hc (h3 ▸ hxA))
        exact le_trans (Finset.card_le_card hBsub) (by simp)
      · by_cases hb : 4 * n + 3 ∈ A
        · have hc : 4 * n + 5 ∉ A := fun hc => h23 n (by omega) ⟨hb, hc⟩
          have hBsub : B ⊆ {4 * n + 3} := by
            intro x hx
            obtain ⟨hxA, h1 | h2 | h3⟩ := Finset.mem_filter.mp hx
            · exact False.elim (ha (h1 ▸ hxA))
            · rw [h2]; exact Finset.mem_singleton_self _
            · exact False.elim (hc (h3 ▸ hxA))
          exact le_trans (Finset.card_le_card hBsub) (by simp)
        · have hBsub : B ⊆ {4 * n + 5} := by
            intro x hx
            obtain ⟨hxA, h1 | h2 | h3⟩ := Finset.mem_filter.mp hx
            · exact False.elim (ha (h1 ▸ hxA))
            · exact False.elim (hb (h2 ▸ hxA))
            · rw [h3]; exact Finset.mem_singleton_self _
          exact le_trans (Finset.card_le_card hBsub) (by simp)
    have hS0_le : S0.card ≤ n := ih (fun j hj => h12 j (by omega)) (fun j hj => h13 j (by omega)) (fun j hj => h23 j (by omega))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le S0 B
    omega

-- Lemma 2.9: H_k - inf contains no independent k-set
lemma h_indep_card_le : ∀ (d : ℕ) (A : Finset ℕ),
    (∀ x ∈ A, x < 4 * (d + 2) - 4) →
    (∀ x, x + 1 < 4 * (d + 2) - 4 → ¬ (x ∈ A ∧ x + 1 ∈ A)) →
    ¬ (0 ∈ A ∧ 4 * (d + 2) - 5 ∈ A) →
    (∀ v ∈ A, v % 4 = 2 → ∀ x ∈ A, ¬ (x = 0 ∨ x = v - 2 ∨ (v + 3 < 4 * (d + 2) - 4 ∧ x = v + 3))) →
    (∀ v ∈ A, v % 4 = 3 → ∀ x ∈ A, ¬ (x = 1 ∨ (0 < x ∧ x < v ∧ x % 4 = 0) ∨ (v + 2 < 4 * (d + 2) - 4 ∧ x = v + 2))) →
    A.card ≤ d + 1 := by
  intro d
  induction d with
  | zero =>
    intro A hbdd hconsec hwrap hc2 hc3
    by_contra hgt
    have h2 : 1 < A.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    have ha4 := hbdd a ha
    have hb4 := hbdd b hb
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl
    · exact hab rfl
    · exact hconsec 0 (by omega) ⟨ha, hb⟩
    · exact hc2 2 hb rfl 0 ha (Or.inl rfl)
    · exact hwrap ⟨ha, hb⟩
    · exact hconsec 0 (by omega) ⟨hb, ha⟩
    · exact hab rfl
    · exact hconsec 1 (by omega) ⟨ha, hb⟩
    · exact hc3 3 hb rfl 1 ha (Or.inl rfl)
    · exact hc2 2 ha rfl 0 hb (Or.inl rfl)
    · exact hconsec 1 (by omega) ⟨hb, ha⟩
    · exact hab rfl
    · exact hconsec 2 (by omega) ⟨ha, hb⟩
    · exact hwrap ⟨hb, ha⟩
    · exact hc3 3 ha rfl 1 hb (Or.inl rfl)
    · exact hconsec 2 (by omega) ⟨hb, ha⟩
    · exact hab rfl
  | succ d ih =>
    intro A hbdd hconsec hwrap hc2 hc3
    let m0 := 4 * (d + 2) - 4
    let m1 := 4 * (d + 3) - 4
    have hm0 : m0 = 4 * d + 4 := by omega
    have hm1 : m1 = 4 * d + 8 := by omega
    let A0 := A.filter (fun x => x < m0)
    let A1 := A.filter (fun x => m0 ≤ x)
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2
      have h1 := (Finset.mem_filter.mp hx1).2
      omega
    have hunion : A0 ∪ A1 = A := by
      ext x
      simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases h : x < m0
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hcard_split : A.card = A0.card + A1.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    by_cases hboth : 0 ∈ A ∧ 4 * d + 3 ∈ A
    · obtain ⟨h0A, hlast0⟩ := hboth
      have hno_top : A1 = ∅ := by
        ext x
        simp only [A1, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hxA hxm0
        have hxm1 : x < 4 * d + 8 := by have := hbdd x hxA; omega
        rcases (by omega : x = 4 * d + 4 ∨ x = 4 * d + 5 ∨ x = 4 * d + 6 ∨ x = 4 * d + 7) with rfl | rfl | rfl | rfl
        · exact hconsec (4 * d + 3) (by omega) ⟨hlast0, hxA⟩
        · exact hc3 (4 * d + 3) hlast0 (by omega) (4 * d + 5) hxA (Or.inr (Or.inr ⟨by omega, rfl⟩))
        · exact hc2 (4 * d + 6) hxA (by omega) 0 h0A (Or.inl rfl)
        · have hw : 4 * (d + 3) - 5 = 4 * d + 7 := by omega
          exact hwrap ⟨h0A, hw.symm ▸ hxA⟩
      have hA1_zero : A1.card = 0 := by rw [hno_top]; simp
      let A' := A0.erase (4 * d + 3)
      have hmem0 : 4 * d + 3 ∈ A0 := Finset.mem_filter.mpr ⟨hlast0, by omega⟩
      have hA'_card : A'.card + 1 = A0.card := Finset.card_erase_add_one hmem0
      have hA'_le : A'.card ≤ d + 1 := by
        apply ih A'
        · intro x hx
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
        · intro x hx ⟨h1, h2⟩
          exact hconsec x (by omega) ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).1,
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase h2)).1⟩
        · rintro ⟨_, h2⟩
          have heq : 4 * (d + 2) - 5 = 4 * d + 3 := by omega
          rw [heq] at h2
          exact (Finset.mem_erase.mp h2).1 rfl
        · intro v hv hv2 x hx hN
          have hvA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).1
          have hxA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
          apply hc2 v hvA hv2 x hxA
          rcases hN with rfl | rfl | ⟨h1, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
        · intro v hv hv3 x hx hN
          have hvA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).1
          have hxA := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
          apply hc3 v hvA hv3 x hxA
          rcases hN with rfl | hmid | ⟨h1, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hmid)
          · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
      omega
    · have hA0_le : A0.card ≤ d + 1 := by
        apply ih A0
        · intro x hx; exact (Finset.mem_filter.mp hx).2
        · intro x hx ⟨h1, h2⟩
          exact hconsec x (by omega) ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
        · rintro ⟨h1, h2⟩
          have heq : 4 * (d + 2) - 5 = 4 * d + 3 := by omega
          rw [heq] at h2
          exact hboth ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩
        · intro v hv hv2 x hx hN
          apply hc2 v (Finset.mem_filter.mp hv).1 hv2 x (Finset.mem_filter.mp hx).1
          rcases hN with rfl | rfl | ⟨h1, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
        · intro v hv hv3 x hx hN
          apply hc3 v (Finset.mem_filter.mp hv).1 hv3 x (Finset.mem_filter.mp hx).1
          rcases hN with rfl | hmid | ⟨h1, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hmid)
          · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
      by_cases hA1_le : A1.card ≤ 1
      · omega
      · -- A1 has >= 2 elements in [4d+4, 4d+7]; must be {4d+5, 4d+7}
        have hnot6 : 4 * d + 6 ∉ A := by
          intro h6
          have hn4 : 4 * d + 4 ∉ A := fun h4 =>
            hc2 (4 * d + 6) h6 (by omega) (4 * d + 4) h4 (Or.inr (Or.inl (by omega)))
          have hn5 : 4 * d + 5 ∉ A := fun h5 => hconsec (4 * d + 5) (by omega) ⟨h5, h6⟩
          have hn7 : 4 * d + 7 ∉ A := fun h7 => hconsec (4 * d + 6) (by omega) ⟨h6, h7⟩
          have hsub6 : A1 ⊆ {4 * d + 6} := by
            intro x hx
            obtain ⟨hxA, hxm0⟩ := Finset.mem_filter.mp hx
            have hxm1 := hbdd x hxA
            rcases (by omega : x = 4 * d + 4 ∨ x = 4 * d + 5 ∨ x = 4 * d + 6 ∨ x = 4 * d + 7) with rfl | rfl | rfl | rfl
            · exact False.elim (hn4 hxA)
            · exact False.elim (hn5 hxA)
            · exact Finset.mem_singleton_self _
            · exact False.elim (hn7 hxA)
          have := le_trans (Finset.card_le_card hsub6) (by simp : ({4 * d + 6} : Finset ℕ).card ≤ 1)
          omega
        have h7 : 4 * d + 7 ∈ A := by
          by_contra hn7
          have hn_pair : ¬ (4 * d + 4 ∈ A ∧ 4 * d + 5 ∈ A) := hconsec (4 * d + 4) (by omega)
          by_cases h4 : 4 * d + 4 ∈ A
          · have hsub4 : A1 ⊆ {4 * d + 4} := by
              intro x hx
              obtain ⟨hxA, hxm0⟩ := Finset.mem_filter.mp hx
              have hxm1 := hbdd x hxA
              rcases (by omega : x = 4 * d + 4 ∨ x = 4 * d + 5 ∨ x = 4 * d + 6 ∨ x = 4 * d + 7) with rfl | rfl | rfl | rfl
              · exact Finset.mem_singleton_self _
              · exact False.elim (hn_pair ⟨h4, hxA⟩)
              · exact False.elim (hnot6 hxA)
              · exact False.elim (hn7 hxA)
            have := le_trans (Finset.card_le_card hsub4) (by simp : ({4 * d + 4} : Finset ℕ).card ≤ 1)
            omega
          · have hsub5 : A1 ⊆ {4 * d + 5} := by
              intro x hx
              obtain ⟨hxA, hxm0⟩ := Finset.mem_filter.mp hx
              have hxm1 := hbdd x hxA
              rcases (by omega : x = 4 * d + 4 ∨ x = 4 * d + 5 ∨ x = 4 * d + 6 ∨ x = 4 * d + 7) with rfl | rfl | rfl | rfl
              · exact False.elim (h4 hxA)
              · exact Finset.mem_singleton_self _
              · exact False.elim (hnot6 hxA)
              · exact False.elim (hn7 hxA)
            have := le_trans (Finset.card_le_card hsub5) (by simp : ({4 * d + 5} : Finset ℕ).card ≤ 1)
            omega
        have hn4 : 4 * d + 4 ∉ A := fun h4 =>
          hc3 (4 * d + 7) h7 (by omega) (4 * d + 4) h4 (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
        have h5 : 4 * d + 5 ∈ A := by
          by_contra hn5
          have hsub7 : A1 ⊆ {4 * d + 7} := by
            intro x hx
            obtain ⟨hxA, hxm0⟩ := Finset.mem_filter.mp hx
            have hxm1 := hbdd x hxA
            rcases (by omega : x = 4 * d + 4 ∨ x = 4 * d + 5 ∨ x = 4 * d + 6 ∨ x = 4 * d + 7) with rfl | rfl | rfl | rfl
            · exact False.elim (hn4 hxA)
            · exact False.elim (hn5 hxA)
            · exact False.elim (hnot6 hxA)
            · exact Finset.mem_singleton_self _
          have := le_trans (Finset.card_le_card hsub7) (by simp : ({4 * d + 7} : Finset ℕ).card ≤ 1)
          omega
        have hA1_sub : A1 ⊆ {4 * d + 5, 4 * d + 7} := by
          intro x hx
          obtain ⟨hxA, hxm0⟩ := Finset.mem_filter.mp hx
          have hxm1 := hbdd x hxA
          rcases (by omega : x = 4 * d + 4 ∨ x = 4 * d + 5 ∨ x = 4 * d + 6 ∨ x = 4 * d + 7) with rfl | rfl | rfl | rfl
          · exact False.elim (hn4 hxA)
          · simp
          · exact False.elim (hnot6 hxA)
          · simp
        have hA1_card : A1.card ≤ 2 :=
          le_trans (Finset.card_le_card hA1_sub) (Finset.card_pair (by omega)).le
        -- Now A0 lies inside the d triangle blocks {4j+2, 4j+3, 4j+5} for j < d
        have hA0_tri : A0 ⊆ A.filter (fun x => ∃ j < d, x = 4 * j + 2 ∨ x = 4 * j + 3 ∨ x = 4 * j + 5) := by
          intro x hx
          obtain ⟨hxA, hxm0⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_filter.mpr ⟨hxA, ?_⟩
          have hn0 : x ≠ 0 := by
            rintro rfl
            have hw : 4 * (d + 3) - 5 = 4 * d + 7 := by omega
            exact hwrap ⟨hxA, hw.symm ▸ h7⟩
          have hn1 : x ≠ 1 := by
            rintro rfl
            exact hc3 (4 * d + 7) h7 (by omega) 1 hxA (Or.inl rfl)
          have hn_mod0 : x % 4 ≠ 0 := by
            intro hm4
            exact hc3 (4 * d + 7) h7 (by omega) x hxA (Or.inr (Or.inl ⟨by omega, by omega, hm4⟩))
          have hn_4d2 : x ≠ 4 * d + 2 := by
            rintro rfl
            exact hc2 (4 * d + 2) hxA (by omega) (4 * d + 5) h5 (Or.inr (Or.inr ⟨by omega, rfl⟩))
          have hn_4d3 : x ≠ 4 * d + 3 := by
            rintro rfl
            exact hc3 (4 * d + 3) hxA (by omega) (4 * d + 5) h5 (Or.inr (Or.inr ⟨by omega, rfl⟩))
          by_cases hm : x % 4 = 2
          · exact ⟨x / 4, by omega, Or.inl (by omega)⟩
          · by_cases hm3 : x % 4 = 3
            · exact ⟨x / 4, by omega, Or.inr (Or.inl (by omega))⟩
            · have hm1' : x % 4 = 1 := by omega
              exact ⟨x / 4 - 1, by omega, Or.inr (Or.inr (by omega))⟩
        have htri_le : (A.filter (fun x => ∃ j < d, x = 4 * j + 2 ∨ x = 4 * j + 3 ∨ x = 4 * j + 5)).card ≤ d := by
          apply filter_triangles_card_le d A
          · intro j hj ⟨h1, h2⟩; exact hconsec (4 * j + 2) (by omega) ⟨h1, h2⟩
          · intro j hj ⟨h1, h2⟩; exact hc2 (4 * j + 2) h1 (by omega) (4 * j + 5) h2 (Or.inr (Or.inr ⟨by omega, rfl⟩))
          · intro j hj ⟨h1, h2⟩; exact hc3 (4 * j + 3) h1 (by omega) (4 * j + 5) h2 (Or.inr (Or.inr ⟨by omega, rfl⟩))
        have hA0_le_d : A0.card ≤ d := le_trans (Finset.card_le_card hA0_tri) htri_le
        omega

-- Non-center matching bound: any independent subset of {4j, 4j+1 : j < m} has size <= m
lemma noncenter_matching_card_le (m : ℕ) (B : Finset ℕ)
    (hbdd : ∀ x ∈ B, x < 4 * m ∧ (x % 4 = 0 ∨ x % 4 = 1))
    (hpair : ∀ j < m, ¬ (4 * j ∈ B ∧ 4 * j + 1 ∈ B)) :
    B.card ≤ m := by
  induction m generalizing B with
  | zero =>
    have he : B = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; have := (hbdd x hx).1; omega
    rw [he]; simp
  | succ m ih =>
    let B0 := B.filter (fun x => x < 4 * m)
    let B1 := B.filter (fun x => 4 * m ≤ x)
    have hsub : B ⊆ B0 ∪ B1 := by
      intro x hx
      by_cases h : x < 4 * m
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by omega⟩)
    have hB0 : B0.card ≤ m := ih B0
      (fun x hx => ⟨(Finset.mem_filter.mp hx).2, (hbdd x (Finset.mem_filter.mp hx).1).2⟩)
      (fun j hj ⟨h1, h2⟩ => hpair j (by omega) ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩)
    have hB1 : B1.card ≤ 1 := by
      by_cases h0 : 4 * m ∈ B
      · have hn1 : 4 * m + 1 ∉ B := fun h1 => hpair m (by omega) ⟨h0, h1⟩
        have hs : B1 ⊆ {4 * m} := by
          intro x hx
          obtain ⟨hxB, hge⟩ := Finset.mem_filter.mp hx
          obtain ⟨hlt, hmod⟩ := hbdd x hxB
          have hxe : x = 4 * m ∨ x = 4 * m + 1 := by omega
          rcases hxe with rfl | rfl
          · exact Finset.mem_singleton_self _
          · exact False.elim (hn1 hxB)
        exact le_trans (Finset.card_le_card hs) (by simp)
      · have hs : B1 ⊆ {4 * m + 1} := by
          intro x hx
          obtain ⟨hxB, hge⟩ := Finset.mem_filter.mp hx
          obtain ⟨hlt, hmod⟩ := hbdd x hxB
          have hxe : x = 4 * m ∨ x = 4 * m + 1 := by omega
          rcases hxe with rfl | rfl
          · exact False.elim (h0 hxB)
          · exact Finset.mem_singleton_self _
        exact le_trans (Finset.card_le_card hs) (by simp)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le B0 B1
    omega

-- Lemma 2.10: Non-center independent (k-1)-set covers N_k(v) \ {inf} for some center v
lemma noncenter_indep_cover : ∀ (d : ℕ) (B : Finset ℕ),
    B.card = d + 1 →
    (∀ x ∈ B, x < 4 * (d + 2) - 4 ∧ (x % 4 = 0 ∨ x % 4 = 1)) →
    (∀ x, x + 1 < 4 * (d + 2) - 4 → ¬ (x ∈ B ∧ x + 1 ∈ B)) →
    (∃ v < 4 * (d + 2) - 4,
      (v % 4 = 2 ∧ ∀ x, (x = 0 ∨ x = v - 2 ∨ (v + 3 < 4 * (d + 2) - 4 ∧ x = v + 3)) → x ∈ B) ∨
      (v % 4 = 3 ∧ ∀ x, (x = 1 ∨ (0 < x ∧ x < v ∧ x % 4 = 0) ∨ (v + 2 < 4 * (d + 2) - 4 ∧ x = v + 2)) → x ∈ B)) := by
  intro d
  induction d with
  | zero =>
    intro B hcard hbdd _hconsec
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
    have hb_mem : b ∈ B := hb ▸ Finset.mem_singleton_self b
    obtain ⟨hlt, hmod⟩ := hbdd b hb_mem
    have hbe : b = 0 ∨ b = 1 := by omega
    rcases hbe with rfl | rfl
    · refine ⟨2, by omega, Or.inl ⟨by omega, ?_⟩⟩
      intro x hx
      have hxe : x = 0 := by omega
      subst x; exact hb_mem
    · refine ⟨3, by omega, Or.inr ⟨by omega, ?_⟩⟩
      intro x hx
      have hxe : x = 1 := by omega
      subst x; exact hb_mem
  | succ d ih =>
    intro B hcard hbdd hconsec
    let B' := B.filter (fun x => x < 4 * d + 4)
    let B1 := B.filter (fun x => 4 * d + 4 ≤ x)
    have hdisj : Disjoint B' B1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2
      have h1 := (Finset.mem_filter.mp hx1).2
      omega
    have hunion : B' ∪ B1 = B := by
      ext x
      simp only [B', B1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; by_cases h : x < 4 * d + 4
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsplit : B.card = B'.card + B1.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hB'_le : B'.card ≤ d + 1 := noncenter_matching_card_le (d + 1) B'
      (fun x hx => ⟨by have := (Finset.mem_filter.mp hx).2; omega, (hbdd x (Finset.mem_filter.mp hx).1).2⟩)
      (fun j hj ⟨h1, h2⟩ => hconsec (4 * j) (by omega) ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩)
    have hB1_sub : B1 ⊆ {4 * d + 4, 4 * d + 5} := by
      intro x hx
      obtain ⟨hxB, hge⟩ := Finset.mem_filter.mp hx
      obtain ⟨hlt, hmod⟩ := hbdd x hxB
      have hxe : x = 4 * d + 4 ∨ x = 4 * d + 5 := by omega
      rcases hxe with rfl | rfl <;> simp
    have hB1_le : B1.card ≤ 1 := by
      by_cases h4 : 4 * d + 4 ∈ B
      · have hn5 : 4 * d + 5 ∉ B := fun h5 => hconsec (4 * d + 4) (by omega) ⟨h4, h5⟩
        have hs : B1 ⊆ {4 * d + 4} := by
          intro x hx
          rcases Finset.mem_insert.mp (hB1_sub hx) with rfl | hx2
          · exact Finset.mem_singleton_self _
          · rw [Finset.mem_singleton.mp hx2] at hx
            exact False.elim (hn5 (Finset.mem_filter.mp hx).1)
        exact le_trans (Finset.card_le_card hs) (by simp)
      · have hs : B1 ⊆ {4 * d + 5} := by
          intro x hx
          rcases Finset.mem_insert.mp (hB1_sub hx) with rfl | hx2
          · exact False.elim (h4 (Finset.mem_filter.mp hx).1)
          · exact hx2
        exact le_trans (Finset.card_le_card hs) (by simp)
    have hB'_eq : B'.card = d + 1 := by omega
    have hB1_eq : B1.card = 1 := by omega
    have h4_or_5 : 4 * d + 4 ∈ B ∨ 4 * d + 5 ∈ B := by
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < B1.card)
      have hyB := (Finset.mem_filter.mp hy).1
      rcases Finset.mem_insert.mp (hB1_sub hy) with rfl | hy2
      · exact Or.inl hyB
      · rw [Finset.mem_singleton.mp hy2] at hyB; exact Or.inr hyB
    obtain ⟨v, hv_lt, hv_cov⟩ := ih B' hB'_eq
      (fun x hx => ⟨by have := (Finset.mem_filter.mp hx).2; omega, (hbdd x (Finset.mem_filter.mp hx).1).2⟩)
      (fun x hx ⟨h1, h2⟩ => hconsec x (by omega) ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩)
    rcases hv_cov with ⟨hv2, hcov2⟩ | ⟨hv3, hcov3⟩
    · by_cases hv_top : v = 4 * d + 2
      · subst v
        by_cases h5 : 4 * d + 5 ∈ B
        · refine ⟨4 * d + 2, by omega, Or.inl ⟨by omega, ?_⟩⟩
          intro x hx
          rcases hx with rfl | rfl | ⟨_, rfl⟩
          · exact (Finset.mem_filter.mp (hcov2 0 (Or.inl rfl))).1
          · exact (Finset.mem_filter.mp (hcov2 (4 * d + 2 - 2) (Or.inr (Or.inl rfl)))).1
          · exact h5
        · have h4 : 4 * d + 4 ∈ B := by rcases h4_or_5 with h4 | h5' <;> [exact h4; exact False.elim (h5 h5')]
          have h0B : 0 ∈ B := (Finset.mem_filter.mp (hcov2 0 (Or.inl rfl))).1
          refine ⟨4 * d + 6, by omega, Or.inl ⟨by omega, ?_⟩⟩
          intro x hx
          rcases hx with rfl | rfl | ⟨himp, _⟩
          · exact h0B
          · have heq : 4 * d + 6 - 2 = 4 * d + 4 := by omega
            rw [heq]; exact h4
          · omega
      · refine ⟨v, by omega, Or.inl ⟨hv2, ?_⟩⟩
        intro x hx
        have hv_le : v + 3 < 4 * (d + 2) - 4 := by omega
        rcases hx with rfl | rfl | ⟨_, rfl⟩
        · exact (Finset.mem_filter.mp (hcov2 0 (Or.inl rfl))).1
        · exact (Finset.mem_filter.mp (hcov2 (v - 2) (Or.inr (Or.inl rfl)))).1
        · exact (Finset.mem_filter.mp (hcov2 (v + 3) (Or.inr (Or.inr ⟨hv_le, rfl⟩)))).1
    · by_cases hv_top : v = 4 * d + 3
      · subst v
        by_cases h5 : 4 * d + 5 ∈ B
        · refine ⟨4 * d + 3, by omega, Or.inr ⟨by omega, ?_⟩⟩
          intro x hx
          rcases hx with rfl | hmid | ⟨_, rfl⟩
          · exact (Finset.mem_filter.mp (hcov3 1 (Or.inl rfl))).1
          · exact (Finset.mem_filter.mp (hcov3 x (Or.inr (Or.inl hmid)))).1
          · exact h5
        · have h4 : 4 * d + 4 ∈ B := by rcases h4_or_5 with h4 | h5' <;> [exact h4; exact False.elim (h5 h5')]
          have h1B : 1 ∈ B := (Finset.mem_filter.mp (hcov3 1 (Or.inl rfl))).1
          refine ⟨4 * d + 7, by omega, Or.inr ⟨by omega, ?_⟩⟩
          intro x hx
          rcases hx with rfl | ⟨hxpos, hxlt, hx4⟩ | ⟨himp, _⟩
          · exact h1B
          · by_cases hxe : x = 4 * d + 4
            · subst x; exact h4
            · exact (Finset.mem_filter.mp (hcov3 x (Or.inr (Or.inl ⟨hxpos, by omega, hx4⟩)))).1
          · omega
      · refine ⟨v, by omega, Or.inr ⟨hv3, ?_⟩⟩
        intro x hx
        have hv_le : v + 2 < 4 * (d + 2) - 4 := by omega
        rcases hx with rfl | hmid | ⟨_, rfl⟩
        · exact (Finset.mem_filter.mp (hcov3 1 (Or.inl rfl))).1
        · exact (Finset.mem_filter.mp (hcov3 x (Or.inr (Or.inl hmid)))).1
        · exact (Finset.mem_filter.mp (hcov3 (v + 2) (Or.inr (Or.inr ⟨hv_le, rfl⟩)))).1

-- Unified Theorem 2.7: (2k-2)-coloring of C_{4k-4} + {inf} on Finset N
lemma cyc_dot_col_even_base (k : ℕ) (hk : 2 ≤ k) :
    ∃ col : Finset ℕ → Fin (2 * k - 2),
      (∀ U : Finset ℕ, U.card = k → (∀ x ∈ U, x ≤ 4 * k - 4) →
        (∀ x, x + 1 < 4 * k - 4 → ¬ (x ∈ U ∧ x + 1 ∈ U)) →
        ¬ (0 ∈ U ∧ 4 * k - 5 ∈ U) →
        let c := col U
        let v := 4 * (c.val / 2) + 2 + c.val % 2
        (v ∈ U ∧ ∃ x ∈ U,
          (v % 4 = 2 ∧ (x = 0 ∨ x = v - 2 ∨ x = 4 * k - 4 ∨ (v + 3 < 4 * k - 4 ∧ x = v + 3))) ∨
          (v % 4 = 3 ∧ (x = 1 ∨ x = 4 * k - 4 ∨ (0 < x ∧ x < v ∧ x % 4 = 0) ∨ (v + 2 < 4 * k - 4 ∧ x = v + 2)))) ∨
        (∀ x,
          ((v % 4 = 2 ∧ (x = 0 ∨ x = v - 2 ∨ x = 4 * k - 4 ∨ (v + 3 < 4 * k - 4 ∧ x = v + 3))) ∨
           (v % 4 = 3 ∧ (x = 1 ∨ x = 4 * k - 4 ∨ (0 < x ∧ x < v ∧ x % 4 = 0) ∨ (v + 2 < 4 * k - 4 ∧ x = v + 2)))) → x ∈ U)) ∧
      (∀ U W : Finset ℕ,
        U.card = k → (∀ x ∈ U, x ≤ 4 * k - 4) →
        (∀ x, x + 1 < 4 * k - 4 → ¬ (x ∈ U ∧ x + 1 ∈ U)) → ¬ (0 ∈ U ∧ 4 * k - 5 ∈ U) →
        W.card = k → (∀ x ∈ W, x ≤ 4 * k - 4) →
        (∀ x, x + 1 < 4 * k - 4 → ¬ (x ∈ W ∧ x + 1 ∈ W)) → ¬ (0 ∈ W ∧ 4 * k - 5 ∈ W) →
        Disjoint U W → col U ≠ col W) := by
  classical
  let inClass : Fin (2 * k - 2) → Finset ℕ → Prop := fun c U =>
    let v := 4 * (c.val / 2) + 2 + c.val % 2
    (v ∈ U ∧ ∃ x ∈ U,
      (v % 4 = 2 ∧ (x = 0 ∨ x = v - 2 ∨ x = 4 * k - 4 ∨ (v + 3 < 4 * k - 4 ∧ x = v + 3))) ∨
      (v % 4 = 3 ∧ (x = 1 ∨ x = 4 * k - 4 ∨ (0 < x ∧ x < v ∧ x % 4 = 0) ∨ (v + 2 < 4 * k - 4 ∧ x = v + 2)))) ∨
    (∀ x,
      ((v % 4 = 2 ∧ (x = 0 ∨ x = v - 2 ∨ x = 4 * k - 4 ∨ (v + 3 < 4 * k - 4 ∧ x = v + 3))) ∨
       (v % 4 = 3 ∧ (x = 1 ∨ x = 4 * k - 4 ∨ (0 < x ∧ x < v ∧ x % 4 = 0) ∨ (v + 2 < 4 * k - 4 ∧ x = v + 2)))) → x ∈ U)
  have hex : ∀ U : Finset ℕ, U.card = k → (∀ x ∈ U, x ≤ 4 * k - 4) →
      (∀ x, x + 1 < 4 * k - 4 → ¬ (x ∈ U ∧ x + 1 ∈ U)) → ¬ (0 ∈ U ∧ 4 * k - 5 ∈ U) →
      ∃ c : Fin (2 * k - 2), inClass c U := by
    intro U hcard hbdd hconsec hwrap
    by_cases hinf : 4 * k - 4 ∈ U
    · by_cases hcen : ∃ v ∈ U, v < 4 * k - 4 ∧ (v % 4 = 2 ∨ v % 4 = 3)
      · obtain ⟨v, hvU, hvlt, hvmod⟩ := hcen
        let c : Fin (2 * k - 2) := ⟨2 * (v / 4) + (v % 4 - 2), by omega⟩
        have hvc : 4 * (c.val / 2) + 2 + c.val % 2 = v := by dsimp [c]; omega
        refine ⟨c, Or.inl ?_⟩
        rw [hvc]
        refine ⟨hvU, 4 * k - 4, hinf, ?_⟩
        rcases hvmod with h2 | h3
        · exact Or.inl ⟨h2, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact Or.inr ⟨h3, Or.inr (Or.inl rfl)⟩
      · -- Type 3: B = U.erase (4k-4) has no centers
        let B := U.erase (4 * k - 4)
        have hBcard : B.card = (k - 2) + 1 := by
          have h1 : B.card + 1 = U.card := Finset.card_erase_add_one hinf
          omega
        have hBbdd : ∀ x ∈ B, x < 4 * ((k - 2) + 2) - 4 ∧ (x % 4 = 0 ∨ x % 4 = 1) := by
          intro x hx
          obtain ⟨hxne, hxU⟩ := Finset.mem_erase.mp hx
          have hle := hbdd x hxU
          have hlt : x < 4 * k - 4 := by omega
          have hn23 : ¬ (x % 4 = 2 ∨ x % 4 = 3) := fun hm => hcen ⟨x, hxU, hlt, hm⟩
          exact ⟨by omega, by omega⟩
        have hBconsec : ∀ x, x + 1 < 4 * ((k - 2) + 2) - 4 → ¬ (x ∈ B ∧ x + 1 ∈ B) := by
          intro x hx ⟨h1, h2⟩
          exact hconsec x (by omega) ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2⟩
        obtain ⟨v, hvlt, hvcov⟩ := noncenter_indep_cover (k - 2) B hBcard hBbdd hBconsec
        have hvlt' : v < 4 * k - 4 := by omega
        rcases hvcov with ⟨hv2, hcov2⟩ | ⟨hv3, hcov3⟩
        · let c : Fin (2 * k - 2) := ⟨2 * (v / 4), by omega⟩
          have hvc : 4 * (c.val / 2) + 2 + c.val % 2 = v := by dsimp [c]; omega
          refine ⟨c, Or.inr ?_⟩
          intro x hx
          rw [hvc] at hx
          rcases hx with ⟨_, hx2⟩ | ⟨h3, _⟩
          · rcases hx2 with rfl | rfl | rfl | ⟨h1, rfl⟩
            · exact Finset.mem_of_mem_erase (hcov2 0 (Or.inl rfl))
            · exact Finset.mem_of_mem_erase (hcov2 (v - 2) (Or.inr (Or.inl rfl)))
            · exact hinf
            · exact Finset.mem_of_mem_erase (hcov2 (v + 3) (Or.inr (Or.inr ⟨by omega, rfl⟩)))
          · omega
        · let c : Fin (2 * k - 2) := ⟨2 * (v / 4) + 1, by omega⟩
          have hvc : 4 * (c.val / 2) + 2 + c.val % 2 = v := by dsimp [c]; omega
          refine ⟨c, Or.inr ?_⟩
          intro x hx
          rw [hvc] at hx
          rcases hx with ⟨h2, _⟩ | ⟨_, hx3⟩
          · omega
          · rcases hx3 with rfl | rfl | hmid | ⟨h1, rfl⟩
            · exact Finset.mem_of_mem_erase (hcov3 1 (Or.inl rfl))
            · exact hinf
            · exact Finset.mem_of_mem_erase (hcov3 x (Or.inr (Or.inl hmid)))
            · exact Finset.mem_of_mem_erase (hcov3 (v + 2) (Or.inr (Or.inr ⟨by omega, rfl⟩)))
    · -- Type 1: 4k-4 not in U, apply Lemma 2.9 by contradiction
      by_contra hnone
      have hle : U.card ≤ (k - 2) + 1 := by
        apply h_indep_card_le (k - 2) U
        · intro x hx
          have hle_x := hbdd x hx
          have hne_x : x ≠ 4 * k - 4 := fun h => hinf (h ▸ hx)
          omega
        · intro x hx; exact hconsec x (by omega)
        · have heq : 4 * ((k - 2) + 2) - 5 = 4 * k - 5 := by omega
          rw [heq]; exact hwrap
        · intro v hv hv2 x hx hN
          have hvlt : v < 4 * k - 4 := by
            have := hbdd v hv
            have hnev : v ≠ 4 * k - 4 := fun h => hinf (h ▸ hv)
            omega
          let c : Fin (2 * k - 2) := ⟨2 * (v / 4), by omega⟩
          have hvc : 4 * (c.val / 2) + 2 + c.val % 2 = v := by dsimp [c]; omega
          apply hnone ⟨c, Or.inl ?_⟩
          rw [hvc]
          refine ⟨hv, x, hx, Or.inl ⟨hv2, ?_⟩⟩
          rcases hN with rfl | rfl | ⟨h1, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))
        · intro v hv hv3 x hx hN
          have hvlt : v < 4 * k - 4 := by
            have := hbdd v hv
            have hnev : v ≠ 4 * k - 4 := fun h => hinf (h ▸ hv)
            omega
          let c : Fin (2 * k - 2) := ⟨2 * (v / 4) + 1, by omega⟩
          have hvc : 4 * (c.val / 2) + 2 + c.val % 2 = v := by dsimp [c]; omega
          apply hnone ⟨c, Or.inl ?_⟩
          rw [hvc]
          refine ⟨hv, x, hx, Or.inr ⟨hv3, ?_⟩⟩
          rcases hN with rfl | hmid | ⟨h1, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl hmid))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))
      omega
  let col : Finset ℕ → Fin (2 * k - 2) := fun U =>
    if h : ∃ c : Fin (2 * k - 2), inClass c U then Classical.choose h else ⟨0, by omega⟩
  refine ⟨col, ?_, ?_⟩
  · intro U hcard hbdd hconsec hwrap
    have h := hex U hcard hbdd hconsec hwrap
    have hcol : col U = Classical.choose h := dif_pos h
    dsimp only
    rw [hcol]
    exact Classical.choose_spec h
  · intro U W hUc hUb hUcon hUw hWc hWb hWcon hWw hdisj heq
    have hU := hex U hUc hUb hUcon hUw
    have hW := hex W hWc hWb hWcon hWw
    have hcU : inClass (col U) U := by rw [ show col U = Classical.choose hU from dif_pos hU ]; exact Classical.choose_spec hU
    have hcW : inClass (col U) W := by rw [heq, show col W = Classical.choose hW from dif_pos hW ]; exact Classical.choose_spec hW
    let c := col U
    let v := 4 * (c.val / 2) + 2 + c.val % 2
    rcases hcU with ⟨hvU, x, hxU, hxN⟩ | hallU <;> rcases hcW with ⟨hvW, y, hyW, hyN⟩ | hallW
    · exact Finset.disjoint_left.mp hdisj hvU hvW
    · exact Finset.disjoint_left.mp hdisj hxU (hallW x hxN)
    · exact Finset.disjoint_left.mp hdisj (hallU y hyN) hyW
    · have hinfN : (v % 4 = 2 ∧ (4 * k - 4 = 0 ∨ 4 * k - 4 = v - 2 ∨ 4 * k - 4 = 4 * k - 4 ∨ (v + 3 < 4 * k - 4 ∧ 4 * k - 4 = v + 3))) ∨
          (v % 4 = 3 ∧ (4 * k - 4 = 1 ∨ 4 * k - 4 = 4 * k - 4 ∨ (0 < 4 * k - 4 ∧ 4 * k - 4 < v ∧ (4 * k - 4) % 4 = 0) ∨ (v + 2 < 4 * k - 4 ∧ 4 * k - 4 = v + 2))) := by
        have hvm : v % 4 = 2 ∨ v % 4 = 3 := by dsimp [v]; omega
        rcases hvm with h2 | h3
        · exact Or.inl ⟨h2, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact Or.inr ⟨h3, Or.inr (Or.inl rfl)⟩
      exact Finset.disjoint_left.mp hdisj (hallU _ hinfN) (hallW _ hinfN)

-- Theorem 2.8: (2k-3)-coloring of C_{4k-5} + {inf} on Finset N
lemma cyc_dot_col_odd_base (k : ℕ) (hk : 2 ≤ k) :
    ∃ col : Finset ℕ → Fin (2 * k - 3),
      ∀ U W : Finset ℕ,
        U.card = k → (∀ x ∈ U, x ≤ 4 * k - 5) →
        (∀ x, x + 1 < 4 * k - 5 → ¬ (x ∈ U ∧ x + 1 ∈ U)) → ¬ (0 ∈ U ∧ 4 * k - 6 ∈ U) →
        W.card = k → (∀ x ∈ W, x ≤ 4 * k - 5) →
        (∀ x, x + 1 < 4 * k - 5 → ¬ (x ∈ W ∧ x + 1 ∈ W)) → ¬ (0 ∈ W ∧ 4 * k - 6 ∈ W) →
        Disjoint U W → col U ≠ col W := by
  classical
  by_cases hk2 : k = 2
  · subst k
    refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    intro U W hUc hUb hUcon hUw hWc hWb hWcon hWw hdisj _
    have h3U : 3 ∈ U := by
      by_contra hn3
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
      have hane : a ≠ 3 := fun h => hn3 (h ▸ ha)
      have hbne : b ≠ 3 := fun h => hn3 (h ▸ hb)
      have ha2 : a ≤ 2 := by have := hUb a ha; omega
      have hb2 : b ≤ 2 := by have := hUb b hb; omega
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
        rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
      · exact hab rfl
      · exact hUcon 0 (by omega) ⟨ha, hb⟩
      · exact hUw ⟨ha, hb⟩
      · exact hUcon 0 (by omega) ⟨hb, ha⟩
      · exact hab rfl
      · exact hUcon 1 (by omega) ⟨ha, hb⟩
      · exact hUw ⟨hb, ha⟩
      · exact hUcon 1 (by omega) ⟨hb, ha⟩
      · exact hab rfl
    have h3W : 3 ∈ W := by
      by_contra hn3
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
      have hane : a ≠ 3 := fun h => hn3 (h ▸ ha)
      have hbne : b ≠ 3 := fun h => hn3 (h ▸ hb)
      have ha2 : a ≤ 2 := by have := hWb a ha; omega
      have hb2 : b ≤ 2 := by have := hWb b hb; omega
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
        rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
      · exact hab rfl
      · exact hWcon 0 (by omega) ⟨ha, hb⟩
      · exact hWw ⟨ha, hb⟩
      · exact hWcon 0 (by omega) ⟨hb, ha⟩
      · exact hab rfl
      · exact hWcon 1 (by omega) ⟨ha, hb⟩
      · exact hWw ⟨hb, ha⟩
      · exact hWcon 1 (by omega) ⟨hb, ha⟩
      · exact hab rfl
    exact Finset.disjoint_left.mp hdisj h3U h3W
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨colE, hspecE, hvalidE⟩ := cyc_dot_col_even_base k hk
    let iota : ℕ ↪ ℕ := ⟨fun x => if x ≤ 1 then x else x + 1, by
      intro a b hab
      dsimp at hab
      split_ifs at hab <;> omega⟩
    have hiota_eq : ∀ x, iota x = (if x ≤ 1 then x else x + 1) := fun _ => rfl
    have hiota_valid : ∀ U : Finset ℕ,
        U.card = k → (∀ x ∈ U, x ≤ 4 * k - 5) →
        (∀ x, x + 1 < 4 * k - 5 → ¬ (x ∈ U ∧ x + 1 ∈ U)) → ¬ (0 ∈ U ∧ 4 * k - 6 ∈ U) →
        (U.map iota).card = k ∧ (∀ y ∈ U.map iota, y ≤ 4 * k - 4) ∧
        (∀ y, y + 1 < 4 * k - 4 → ¬ (y ∈ U.map iota ∧ y + 1 ∈ U.map iota)) ∧
        ¬ (0 ∈ U.map iota ∧ 4 * k - 5 ∈ U.map iota) := by
      intro U hUc hUb hUcon hUw
      refine ⟨by simp [hUc], ?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
        have := hUb x hx
        rw [hiota_eq]; split_ifs <;> omega
      · intro y hy ⟨h1, h2⟩
        obtain ⟨x1, hx1, he1⟩ := Finset.mem_map.mp h1
        obtain ⟨x2, hx2, he2⟩ := Finset.mem_map.mp h2
        rw [hiota_eq] at he1 he2
        split_ifs at he1 he2 with ha1 ha2 ha2
        · subst y; have hx2e : x2 = x1 + 1 := by omega
          subst x2; exact hUcon x1 (by omega) ⟨hx1, hx2⟩
        · omega
        · omega
        · have hx2e : x2 = x1 + 1 := by omega
          subst x2; exact hUcon x1 (by omega) ⟨hx1, hx2⟩
      · rintro ⟨h0, hl⟩
        obtain ⟨x1, hx1, he1⟩ := Finset.mem_map.mp h0
        obtain ⟨x2, hx2, he2⟩ := Finset.mem_map.mp hl
        rw [hiota_eq] at he1 he2
        have hx1_0 : x1 = 0 := by split_ifs at he1; omega
        have hx2_l : x2 = 4 * k - 6 := by split_ifs at he2 <;> omega
        subst x1; subst x2
        exact hUw ⟨hx1, hx2⟩
    have hiota_ge2 : ∀ U : Finset ℕ,
        U.card = k → (∀ x ∈ U, x ≤ 4 * k - 5) →
        (∀ x, x + 1 < 4 * k - 5 → ¬ (x ∈ U ∧ x + 1 ∈ U)) → ¬ (0 ∈ U ∧ 4 * k - 6 ∈ U) →
        (U.filter (fun x => x = 2 ∨ x = 4 ∨ x = 4 * k - 5)).card ≤ 1 →
        2 ≤ (colE (U.map iota)).val := by
      intro U hUc hUb hUcon hUw hle1
      obtain ⟨h1, h2, h3, h4⟩ := hiota_valid U hUc hUb hUcon hUw
      have hsp := hspecE (U.map iota) h1 h2 h3 h4
      by_contra hlt2
      have hc01 : (colE (U.map iota)).val = 0 ∨ (colE (U.map iota)).val = 1 := by omega
      have hpair_bad : ∀ a b : ℕ, a ≠ b →
          (a = 2 ∨ a = 4 ∨ a = 4 * k - 5) → (b = 2 ∨ b = 4 ∨ b = 4 * k - 5) →
          ¬ (a ∈ U ∧ b ∈ U) := by
        intro a b hab ha hb ⟨haU, hbU⟩
        have hsub : ({a, b} : Finset ℕ) ⊆ U.filter (fun x => x = 2 ∨ x = 4 ∨ x = 4 * k - 5) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz2
          · exact Finset.mem_filter.mpr ⟨haU, ha⟩
          · rw [Finset.mem_singleton.mp hz2]; exact Finset.mem_filter.mpr ⟨hbU, hb⟩
        have hcp := Finset.card_pair hab
        have := Finset.card_le_card hsub
        omega
      rcases hc01 with hc0 | hc1
      · -- colE = 0 means v = 2; 2 is never in U.map iota, so N_k(2) subset U.map iota -> 5 and 4k-4 in U.map iota
        dsimp only at hsp
        rw [hc0] at hsp
        rcases hsp with ⟨h2mem, _⟩ | hall
        · obtain ⟨x, _, hex⟩ := Finset.mem_map.mp h2mem
          rw [hiota_eq] at hex; split_ifs at hex <;> omega
        · have h5mem : 5 ∈ U.map iota := hall 5 (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
          have hinf_mem : 4 * k - 4 ∈ U.map iota := hall (4 * k - 4) (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inl rfl))⟩)
          obtain ⟨x5, hx5, he5⟩ := Finset.mem_map.mp h5mem
          obtain ⟨xi, hxi, hei⟩ := Finset.mem_map.mp hinf_mem
          rw [hiota_eq] at he5 hei
          have hx5_eq : x5 = 4 := by split_ifs at he5 <;> omega
          have hxi_eq : xi = 4 * k - 5 := by split_ifs at hei <;> omega
          subst x5; subst xi
          exact hpair_bad 4 (4 * k - 5) (by omega) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) ⟨hx5, hxi⟩
      · -- colE = 1 means v = 3
        dsimp only at hsp
        rw [hc1] at hsp
        rcases hsp with ⟨h3mem, y, hyU, hyN⟩ | hall
        · obtain ⟨x3, hx3, he3⟩ := Finset.mem_map.mp h3mem
          rw [hiota_eq] at he3
          have hx3_eq : x3 = 2 := by split_ifs at he3 <;> omega
          subst x3
          obtain ⟨xy, hxy, hey⟩ := Finset.mem_map.mp hyU
          rw [hiota_eq] at hey
          rcases hyN with ⟨himp, _⟩ | ⟨_, hy3⟩
          · omega
          · rcases hy3 with rfl | rfl | ⟨_, _, _⟩ | ⟨_, hy5⟩
            · have hxy1 : xy = 1 := by split_ifs at hey <;> omega
              subst xy
              exact hUcon 1 (by omega) ⟨hxy, hx3⟩
            · have hxyi : xy = 4 * k - 5 := by split_ifs at hey <;> omega
              subst xy
              exact hpair_bad 2 (4 * k - 5) (by omega) (Or.inl rfl) (Or.inr (Or.inr rfl)) ⟨hx3, hxy⟩
            · omega
            · have hy5' : y = 5 := by omega
              rw [hy5'] at hey
              have hxy4 : xy = 4 := by split_ifs at hey <;> omega
              subst xy
              exact hpair_bad 2 4 (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) ⟨hx3, hxy⟩
        · have h5mem : 5 ∈ U.map iota := hall 5 (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)
          have hinf_mem : 4 * k - 4 ∈ U.map iota := hall (4 * k - 4) (Or.inr ⟨by omega, Or.inr (Or.inl rfl)⟩)
          obtain ⟨x5, hx5, he5⟩ := Finset.mem_map.mp h5mem
          obtain ⟨xi, hxi, hei⟩ := Finset.mem_map.mp hinf_mem
          rw [hiota_eq] at he5 hei
          have hx5_eq : x5 = 4 := by split_ifs at he5 <;> omega
          have hxi_eq : xi = 4 * k - 5 := by split_ifs at hei <;> omega
          subst x5; subst xi
          exact hpair_bad 4 (4 * k - 5) (by omega) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) ⟨hx5, hxi⟩
    let starSet : Finset ℕ := {2, 4, 4 * k - 5}
    have hstar_card : starSet.card ≤ 3 := by
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
    let col : Finset ℕ → Fin (2 * k - 3) := fun U =>
      if 2 ≤ (U ∩ starSet).card then
        ⟨0, by omega⟩
      else
        let c := colE (U.map iota)
        if hc : 2 ≤ c.val then ⟨c.val - 1, by have := c.isLt; omega⟩ else ⟨0, by omega⟩
    refine ⟨col, ?_⟩
    intro U W hUc hUb hUcon hUw hWc hWb hWcon hWw hdisj heq
    have hval : (col U).val = (col W).val := congrArg Fin.val heq
    have hfilt_eq : ∀ S : Finset ℕ, S.filter (fun x => x = 2 ∨ x = 4 ∨ x = 4 * k - 5) = S ∩ starSet := by
      intro S; ext x; simp [starSet]
    by_cases hUS : 2 ≤ (U ∩ starSet).card <;> by_cases hWS : 2 ≤ (W ∩ starSet).card
    · have hdS : Disjoint (U ∩ starSet) (W ∩ starSet) :=
        hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
      have hsubS : (U ∩ starSet) ∪ (W ∩ starSet) ⊆ starSet :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hcu := Finset.card_union_of_disjoint hdS
      have hle := Finset.card_le_card hsubS
      omega
    · have hgeW : 2 ≤ (colE (W.map iota)).val := by
        apply hiota_ge2 W hWc hWb hWcon hWw; rw [hfilt_eq]; omega
      simp only [col, hUS, hWS, ↓reduceIte, hgeW, ↓reduceDIte] at hval
      omega
    · have hgeU : 2 ≤ (colE (U.map iota)).val := by
        apply hiota_ge2 U hUc hUb hUcon hUw; rw [hfilt_eq]; omega
      simp only [col, hUS, hWS, ↓reduceIte, hgeU, ↓reduceDIte] at hval
      omega
    · have hgeU : 2 ≤ (colE (U.map iota)).val := by
        apply hiota_ge2 U hUc hUb hUcon hUw; rw [hfilt_eq]; omega
      have hgeW : 2 ≤ (colE (W.map iota)).val := by
        apply hiota_ge2 W hWc hWb hWcon hWw; rw [hfilt_eq]; omega
      simp only [col, hUS, hWS, ↓reduceIte, hgeU, hgeW, ↓reduceDIte] at hval
      have hce : colE (U.map iota) = colE (W.map iota) := Fin.ext (by omega)
      obtain ⟨hU1, hU2, hU3, hU4⟩ := hiota_valid U hUc hUb hUcon hUw
      obtain ⟨hW1, hW2, hW3, hW4⟩ := hiota_valid W hWc hWb hWcon hWw
      exact hvalidE (U.map iota) (W.map iota) hU1 hU2 hU3 hU4 hW1 hW2 hW3 hW4
        ((Finset.disjoint_map iota).mpr hdisj) hce

-- Lemma 2.12: Homomorphism step from (r+2, k+1) to (r, k) in (0..t-1 cycle + {t} inf) coordinates
lemma cyc_dot_step {r k c : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r)
    (col : Finset ℕ → Fin c)
    (hcol : ∀ U W : Finset ℕ,
      U.card = k → (∀ x ∈ U, x ≤ r) →
      (∀ x, x + 1 < r → ¬ (x ∈ U ∧ x + 1 ∈ U)) → ¬ (0 ∈ U ∧ r - 1 ∈ U) →
      W.card = k → (∀ x ∈ W, x ≤ r) →
      (∀ x, x + 1 < r → ¬ (x ∈ W ∧ x + 1 ∈ W)) → ¬ (0 ∈ W ∧ r - 1 ∈ W) →
      Disjoint U W → col U ≠ col W) :
    ∃ col' : Finset ℕ → Fin c,
      ∀ U W : Finset ℕ,
        U.card = k + 1 → (∀ x ∈ U, x ≤ r + 2) →
        (∀ x, x + 1 < r + 2 → ¬ (x ∈ U ∧ x + 1 ∈ U)) → ¬ (0 ∈ U ∧ r + 1 ∈ U) →
        W.card = k + 1 → (∀ x ∈ W, x ≤ r + 2) →
        (∀ x, x + 1 < r + 2 → ¬ (x ∈ W ∧ x + 1 ∈ W)) → ¬ (0 ∈ W ∧ r + 1 ∈ W) →
        Disjoint U W → col' U ≠ col' W := by
  classical
  let shrink : Finset ℕ → Finset ℕ := fun U =>
    let Uc := U.erase (r + 2)
    if hne : Uc.Nonempty then
      let core := Uc.erase (Uc.max' hne)
      if r + 2 ∈ U then insert r core else core
    else ∅
  have hshrink_props : ∀ U : Finset ℕ,
      U.card = k + 1 → (∀ x ∈ U, x ≤ r + 2) →
      (∀ x, x + 1 < r + 2 → ¬ (x ∈ U ∧ x + 1 ∈ U)) → ¬ (0 ∈ U ∧ r + 1 ∈ U) →
      (shrink U).card = k ∧ (∀ x ∈ shrink U, x ≤ r) ∧
      (∀ x, x + 1 < r → ¬ (x ∈ shrink U ∧ x + 1 ∈ shrink U)) ∧
      ¬ (0 ∈ shrink U ∧ r - 1 ∈ shrink U) ∧
      (∀ x ∈ shrink U, (x < r ∧ x ∈ U) ∨ (x = r ∧ r + 2 ∈ U)) := by
    intro U hUc hUb hUcon hUw
    let Uc := U.erase (r + 2)
    have hUc_pos : 0 < Uc.card := by
      by_cases hmem : r + 2 ∈ U
      · have h1 : Uc.card + 1 = U.card := Finset.card_erase_add_one hmem
        omega
      · have he : Uc = U := Finset.erase_eq_of_notMem hmem
        rw [he]; omega
    have hne : Uc.Nonempty := Finset.card_pos.mp hUc_pos
    let m := Uc.max' hne
    let core := Uc.erase m
    have hm_mem : m ∈ Uc := Finset.max'_mem Uc hne
    have hm_U : m ∈ U := Finset.mem_of_mem_erase hm_mem
    have hm_lt : m ≤ r + 1 := by
      have h1 := (Finset.mem_erase.mp hm_mem).1
      have h2 := hUb m hm_U
      omega
    have hcore_lt : ∀ x ∈ core, x < r := by
      intro x hx
      obtain ⟨hxm, hxUc⟩ := Finset.mem_erase.mp hx
      have hxU := Finset.mem_of_mem_erase hxUc
      have hle_m : x ≤ m := Finset.le_max' Uc x hxUc
      by_contra hge
      have hxr : x = r := by omega
      have hmr1 : m = r + 1 := by omega
      subst x
      exact hUcon r (by omega) ⟨hxU, hmr1 ▸ hm_U⟩
    have hr_not_core : r ∉ core := fun h => Nat.lt_irrefl r (hcore_lt r h)
    have hsh_eq : shrink U = (if r + 2 ∈ U then insert r core else core) := by
      simp [shrink, Uc, hne, core, m]
    have hmem_char : ∀ x ∈ shrink U, (x < r ∧ x ∈ U) ∨ (x = r ∧ r + 2 ∈ U) := by
      intro x hx
      rw [hsh_eq] at hx
      split_ifs at hx with hinf
      · rcases Finset.mem_insert.mp hx with rfl | hxc
        · exact Or.inr ⟨rfl, hinf⟩
        · exact Or.inl ⟨hcore_lt x hxc, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxc)⟩
      · exact Or.inl ⟨hcore_lt x hx, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)⟩
    refine ⟨?_, ?_, ?_, ?_, hmem_char⟩
    · rw [hsh_eq]
      by_cases hinf : r + 2 ∈ U
      · rw [if_pos hinf, Finset.card_insert_of_notMem hr_not_core]
        have h1 : Uc.card + 1 = U.card := Finset.card_erase_add_one hinf
        have h2 : core.card + 1 = Uc.card := Finset.card_erase_add_one hm_mem
        omega
      · rw [if_neg hinf]
        have h1 : Uc = U := Finset.erase_eq_of_notMem hinf
        have h2 : core.card + 1 = Uc.card := Finset.card_erase_add_one hm_mem
        rw [h1] at h2
        omega
    · intro x hx
      rcases hmem_char x hx with ⟨hlt, _⟩ | ⟨rfl, _⟩ <;> omega
    · intro x hx ⟨h1, h2⟩
      have hxU : x ∈ U := by rcases hmem_char x h1 with ⟨_, h⟩ | ⟨rfl, _⟩ <;> [exact h; omega]
      have hx1U : x + 1 ∈ U := by rcases hmem_char (x + 1) h2 with ⟨_, h⟩ | ⟨he, _⟩ <;> [exact h; omega]
      exact hUcon x (by omega) ⟨hxU, hx1U⟩
    · rintro ⟨h0, hrm1⟩
      rw [hsh_eq] at h0 hrm1
      have h0c : 0 ∈ core := by
        split_ifs at h0 with hinf
        · rcases Finset.mem_insert.mp h0 with he | hc <;> [omega; exact hc]
        · exact h0
      have hrm1c : r - 1 ∈ core := by
        split_ifs at hrm1 with hinf
        · rcases Finset.mem_insert.mp hrm1 with he | hc <;> [omega; exact hc]
        · exact hrm1
      obtain ⟨hrm1_ne, hrm1_Uc⟩ := Finset.mem_erase.mp hrm1c
      have hle_m : r - 1 ≤ m := Finset.le_max' Uc (r - 1) hrm1_Uc
      have h0U : 0 ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h0c)
      have hrm1U : r - 1 ∈ U := Finset.mem_of_mem_erase hrm1_Uc
      rcases (by omega : m = r ∨ m = r + 1) with hmr | hmr1
      · have heq : r - 1 + 1 = r := by omega
        exact hUcon (r - 1) (by omega) ⟨hrm1U, heq.symm ▸ hmr ▸ hm_U⟩
      · exact hUw ⟨h0U, hmr1 ▸ hm_U⟩
  refine ⟨fun U => col (shrink U), ?_⟩
  intro U W hUc hUb hUcon hUw hWc hWb hWcon hWw hdisj
  obtain ⟨hU1, hU2, hU3, hU4, hU5⟩ := hshrink_props U hUc hUb hUcon hUw
  obtain ⟨hW1, hW2, hW3, hW4, hW5⟩ := hshrink_props W hWc hWb hWcon hWw
  have hd_sh : Disjoint (shrink U) (shrink W) := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    rcases hU5 x hxU with ⟨hltU, hUmem⟩ | ⟨rfl, hUinf⟩ <;>
      rcases hW5 x hxW with ⟨hltW, hWmem⟩ | ⟨heW, hWinf⟩
    · exact Finset.disjoint_left.mp hdisj hUmem hWmem
    · omega
    · omega
    · exact Finset.disjoint_left.mp hdisj hUinf hWinf
  exact hcol (shrink U) (shrink W) hU1 hU2 hU3 hU4 hW1 hW2 hW3 hW4 hd_sh

-- Corollary 2.13: For all k >= 2 and 2k+1 <= t <= 4k-4, C_t + K_1 is (t - 2k + 2)-colorable on Finset N
lemma cyc_dot_col_med_steps : ∀ (m k t : ℕ), 2 ≤ k - m → 2 * k + 1 ≤ t →
    (t + 2 * m = 4 * k - 4 ∨ t + 2 * m = 4 * k - 5) →
    ∃ col : Finset ℕ → Fin (t - 2 * k + 2),
      ∀ U W : Finset ℕ,
        U.card = k → (∀ x ∈ U, x ≤ t) →
        (∀ x, x + 1 < t → ¬ (x ∈ U ∧ x + 1 ∈ U)) → ¬ (0 ∈ U ∧ t - 1 ∈ U) →
        W.card = k → (∀ x ∈ W, x ≤ t) →
        (∀ x, x + 1 < t → ¬ (x ∈ W ∧ x + 1 ∈ W)) → ¬ (0 ∈ W ∧ t - 1 ∈ W) →
        Disjoint U W → col U ≠ col W := by
  intro m
  induction m with
  | zero =>
    intro k t hkm htk hbase
    rcases hbase with hev | hodd
    · have ht : t = 4 * k - 4 := by omega
      subst t
      obtain ⟨col, _, hval⟩ := cyc_dot_col_even_base k (by omega)
      have hc_eq : 4 * k - 4 - 2 * k + 2 = 2 * k - 2 := by omega
      exact ⟨fun U => Fin.cast hc_eq.symm (col U), fun U W h1 h2 h3 h4 h5 h6 h7 h8 hd heq =>
        hval U W h1 h2 h3 h4 h5 h6 h7 h8 hd (Fin.ext (by simpa using congrArg Fin.val heq))⟩
    · have ht : t = 4 * k - 5 := by omega
      subst t
      obtain ⟨col, hval⟩ := cyc_dot_col_odd_base k (by omega)
      have hc_eq : 4 * k - 5 - 2 * k + 2 = 2 * k - 3 := by omega
      exact ⟨fun U => Fin.cast hc_eq.symm (col U), fun U W h1 h2 h3 h4 h5 h6 h7 h8 hd heq =>
        hval U W h1 h2 h3 h4 h5 h6 h7 h8 hd (Fin.ext (by simpa using congrArg Fin.val heq))⟩
  | succ m ih =>
    intro k t hkm htk hbase
    have hk_ge3 : 3 ≤ k := by omega
    have ht_ge7 : 7 ≤ t := by omega
    obtain ⟨col0, hcol0⟩ := ih (k - 1) (t - 2) (by omega) (by omega) (by omega)
    have hc_eq : (t - 2) - 2 * (k - 1) + 2 = t - 2 * k + 2 := by omega
    obtain ⟨col1, hcol1⟩ := cyc_dot_step (r := t - 2) (k := k - 1) (c := t - 2 * k + 2)
      (by omega) (by omega) (fun U => Fin.cast hc_eq (col0 U))
      (fun U W h1 h2 h3 h4 h5 h6 h7 h8 hd heq =>
        hcol0 U W h1 h2 h3 h4 h5 h6 h7 h8 hd (Fin.ext (by simpa using congrArg Fin.val heq)))
    refine ⟨col1, ?_⟩
    intro U W h1 h2 h3 h4 h5 h6 h7 h8 hd
    have hk1 : (k - 1) + 1 = k := by omega
    have ht2 : (t - 2) + 2 = t := by omega
    have ht1 : (t - 2) + 1 = t - 1 := by omega
    exact hcol1 U W (hk1.symm ▸ h1) (ht2.symm ▸ h2)
      (fun x hx => h3 x (by omega)) (ht1.symm ▸ h4)
      (hk1.symm ▸ h5) (ht2.symm ▸ h6)
      (fun x hx => h7 x (by omega)) (ht1.symm ▸ h8) hd

-- Lift Corollary 2.13 directly to any SimpleGraph (Fin n) properly containing C_t (2k+1 <= t <= 4k-4)
lemma stableKneser_colorable_of_med_cycle {k n t : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n)
    (ht_lo : 2 * k + 1 ≤ t) (ht_hi : t ≤ 4 * k - 4) (ht_lt_n : t < n)
    (G : SimpleGraph (Fin n)) (f0 : Fin t ↪ Fin n)
    (hf0 : ∀ i j, (SimpleGraph.cycleGraph t).Adj i j → G.Adj (f0 i) (f0 j)) :
    (OMA.S_arxiv_2610_17884.stableKneser G k (by omega)).Colorable (n - 2 * k + 1) := by
  classical
  let m := (4 * k - 4 - t) / 2
  have hm_base : t + 2 * m = 4 * k - 4 ∨ t + 2 * m = 4 * k - 5 := by omega
  obtain ⟨colNat, hcolNat⟩ := cyc_dot_col_med_steps m k t (by omega) ht_lo hm_base
  -- Pick one extra vertex w_inf outside img0 = Finset.univ.map f0
  let img0 : Finset (Fin n) := Finset.univ.map f0
  have himg0_card : img0.card = t := by simp [img0]
  have hrest0_pos : 0 < (Finset.univ \ img0).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ img0), Finset.card_univ, Fintype.card_fin, himg0_card]
    omega
  let winf : Fin n := (Finset.univ \ img0).min' (Finset.card_pos.mp hrest0_pos)
  have hwinf_not_img0 : winf ∉ img0 :=
    (Finset.mem_sdiff.mp (Finset.min'_mem _ (Finset.card_pos.mp hrest0_pos))).2
  let img1 : Finset (Fin n) := insert winf img0
  have himg1_card : img1.card = t + 1 := by
    rw [Finset.card_insert_of_notMem hwinf_not_img0, himg0_card]
  let R : Finset (Fin n) := Finset.univ \ img1
  have hR_card : R.card = n - (t + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ img1), Finset.card_univ, Fintype.card_fin, himg1_card]
  let eqvR : {x : Fin n // x ∈ R} ≃ Fin (n - (t + 1)) :=
    Fintype.equivFinOfCardEq (by simp [hR_card])
  -- Embedding f : Fin (t + 1) -> Fin n mapping < t via f0 and t to winf
  let f : Fin (t + 1) ↪ Fin n := ⟨fun j => if hj : j.val < t then f0 ⟨j.val, hj⟩ else winf, by
    intro a b hab
    dsimp at hab
    split_ifs at hab with ha hb hb
    · have hfeq := f0.injective hab
      exact Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hfeq)
    · exfalso; apply hwinf_not_img0
      rw [← hab]; exact Finset.mem_map.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, rfl⟩
    · exfalso; apply hwinf_not_img0
      rw [hab]; exact Finset.mem_map.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, rfl⟩
    · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)⟩
  have hf_eq : ∀ j : Fin (t + 1), f j = (if hj : j.val < t then f0 ⟨j.val, hj⟩ else winf) := fun _ => rfl
  let toNatSet : OMA.S_arxiv_2610_17884.StableSets G k → Finset ℕ := fun S =>
    (Finset.univ.filter (fun j : Fin (t + 1) => f j ∈ S.val)).map ⟨Fin.val, Fin.val_injective⟩
  have htoNat_valid : ∀ S : OMA.S_arxiv_2610_17884.StableSets G k,
      ¬ (S.val ∩ R).Nonempty →
      (toNatSet S).card = k ∧ (∀ x ∈ toNatSet S, x ≤ t) ∧
      (∀ x, x + 1 < t → ¬ (x ∈ toNatSet S ∧ x + 1 ∈ toNatSet S)) ∧
      ¬ (0 ∈ toNatSet S ∧ t - 1 ∈ toNatSet S) := by
    intro S hnoR
    let pre : Finset (Fin (t + 1)) := Finset.univ.filter (fun j => f j ∈ S.val)
    have hmap : pre.map f = S.val := by
      ext x
      simp only [pre, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx
        have hnotR : x ∉ R := fun hxR => hnoR ⟨x, Finset.mem_inter.mpr ⟨hx, hxR⟩⟩
        have hx1 : x ∈ img1 := by
          by_contra hni; exact hnotR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hni⟩)
        rcases Finset.mem_insert.mp hx1 with rfl | hx0
        · refine ⟨⟨t, by omega⟩, ?_, ?_⟩
          · rw [hf_eq, dif_neg (Nat.lt_irrefl t)]; exact hx
          · rw [hf_eq]; exact dif_neg (Nat.lt_irrefl t)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx0
          refine ⟨⟨i.val, by omega⟩, ?_, ?_⟩
          · rw [hf_eq, dif_pos i.isLt]; exact hx
          · rw [hf_eq]; exact dif_pos i.isLt
    have hmem_nat : ∀ x : ℕ, (hx : x ≤ t) → (x ∈ toNatSet S ↔ f ⟨x, by omega⟩ ∈ S.val) := by
      intro x hx
      simp only [toNatSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hfx; exact ⟨⟨x, by omega⟩, hfx, rfl⟩
    have ht3 : 3 ≤ t := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [toNatSet, Finset.card_map]
      have := congrArg Finset.card hmap
      simpa [pre, S.property.1] using this
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
      have := j.isLt; dsimp; omega
    · intro x hx ⟨h1, h2⟩
      have hf1 : f0 ⟨x, by omega⟩ ∈ S.val := by
        have := (hmem_nat x (by omega)).mp h1
        rwa [hf_eq, dif_pos (by omega : x < t)] at this
      have hf2 : f0 ⟨x + 1, hx⟩ ∈ S.val := by
        have := (hmem_nat (x + 1) (by omega)).mp h2
        rwa [hf_eq, dif_pos hx] at this
      have hadjC : (SimpleGraph.cycleGraph t).Adj ⟨x, by omega⟩ ⟨x + 1, hx⟩ := by
        rw [cycleGraph_adj_val ht3]; left; rfl
      have hne : f0 ⟨x, by omega⟩ ≠ f0 ⟨x + 1, hx⟩ := fun h => by
        have hv := congrArg Fin.val (f0.injective h); dsimp at hv; omega
      exact S.property.2 hf1 hf2 hne (hf0 _ _ hadjC)
    · rintro ⟨h1, h2⟩
      have hf1 : f0 ⟨0, by omega⟩ ∈ S.val := by
        have := (hmem_nat 0 (by omega)).mp h1
        rwa [hf_eq, dif_pos (by omega : 0 < t)] at this
      have hf2 : f0 ⟨t - 1, by omega⟩ ∈ S.val := by
        have := (hmem_nat (t - 1) (by omega)).mp h2
        rwa [hf_eq, dif_pos (by omega : t - 1 < t)] at this
      have hadjC : (SimpleGraph.cycleGraph t).Adj ⟨0, by omega⟩ ⟨t - 1, by omega⟩ := by
        rw [cycleGraph_adj_val ht3]; right; right; left; exact ⟨rfl, rfl⟩
      have hne : f0 ⟨0, by omega⟩ ≠ f0 ⟨t - 1, by omega⟩ := fun h => by
        have hv := congrArg Fin.val (f0.injective h); dsimp at hv; omega
      exact S.property.2 hf1 hf2 hne (hf0 _ _ hadjC)
  let c0 := t - 2 * k + 2
  let ψ : OMA.S_arxiv_2610_17884.StableSets G k → Fin (n - 2 * k + 1) := fun S =>
    if hR : (S.val ∩ R).Nonempty then
      let u := (S.val ∩ R).min' hR
      ⟨c0 + (eqvR ⟨u, (Finset.mem_inter.mp (Finset.min'_mem _ hR)).2⟩).val, by
        have := (eqvR ⟨u, (Finset.mem_inter.mp (Finset.min'_mem _ hR)).2⟩).isLt; omega⟩
    else
      ⟨(colNat (toNatSet S)).val, by have := (colNat (toNatSet S)).isLt; omega⟩
  refine ⟨SimpleGraph.Coloring.mk ψ ?_⟩
  intro S T hadj heq
  change Disjoint S.val T.val at hadj
  have hval : (ψ S).val = (ψ T).val := congrArg Fin.val heq
  by_cases hRS : (S.val ∩ R).Nonempty <;> by_cases hRT : (T.val ∩ R).Nonempty
  · simp only [ψ, hRS, hRT, ↓reduceDIte] at hval
    have heqv_eq :
        eqvR ⟨(S.val ∩ R).min' hRS, (Finset.mem_inter.mp (Finset.min'_mem _ hRS)).2⟩ =
        eqvR ⟨(T.val ∩ R).min' hRT, (Finset.mem_inter.mp (Finset.min'_mem _ hRT)).2⟩ :=
      Fin.ext (by omega)
    have hu_eq : (S.val ∩ R).min' hRS = (T.val ∩ R).min' hRT :=
      congrArg Subtype.val (eqvR.injective heqv_eq)
    have huS : (S.val ∩ R).min' hRS ∈ S.val := (Finset.mem_inter.mp (Finset.min'_mem _ hRS)).1
    have huT : (T.val ∩ R).min' hRT ∈ T.val := (Finset.mem_inter.mp (Finset.min'_mem _ hRT)).1
    rw [hu_eq] at huS
    exact Finset.disjoint_left.mp hadj huS huT
  · simp only [ψ, hRS, hRT, ↓reduceDIte] at hval
    have := (colNat (toNatSet T)).isLt; omega
  · simp only [ψ, hRS, hRT, ↓reduceDIte] at hval
    have := (colNat (toNatSet S)).isLt; omega
  · simp only [ψ, hRS, hRT, ↓reduceDIte] at hval
    obtain ⟨hS1, hS2, hS3, hS4⟩ := htoNat_valid S hRS
    obtain ⟨hT1, hT2, hT3, hT4⟩ := htoNat_valid T hRT
    have hdisj_nat : Disjoint (toNatSet S) (toNatSet T) := by
      rw [Finset.disjoint_left]
      intro x hxS hxT
      obtain ⟨jS, hjS, rfl⟩ := Finset.mem_map.mp hxS
      obtain ⟨jT, hjT, hjeq⟩ := Finset.mem_map.mp hxT
      have hj_eq : jT = jS := Fin.ext hjeq
      subst jT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjS hjT
      exact Finset.disjoint_left.mp hadj hjS hjT
    exact hcolNat (toNatSet S) (toNatSet T) hS1 hS2 hS3 hS4 hT1 hT2 hT3 hT4 hdisj_nat (Fin.ext hval)

-- Gluing & Reduction layer for OMA.R_arxiv_2610_17884_R1
-- Assumes lemmas from part1_colorable, part2_deg2, part3_short_cycles, part4_med_cycles in scope

def H1 : Prop :=
  ∀ (k n : ℕ) (hk : 2 ≤ k), 2 * k + 1 ≤ n →
    ¬ (OMA.S_arxiv_2610_17884.stableKneser (SimpleGraph.cycleGraph n) k (by omega)).Colorable (n - 2 * k + 1)

def H2 : Prop :=
  ∀ (k n : ℕ) (hk : 2 ≤ k), 2 * k + 1 ≤ n → ∀ G : SimpleGraph (Fin n),
    ¬ G.Connected →
    (∃ C : G.ConnectedComponent, ∃ m : ℕ, 4 * k - 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m)) →
    (∀ C : G.ConnectedComponent,
      (∃ m : ℕ, 0 < m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.pathGraph m)) ∨
      (∃ m : ℕ, 4 * k - 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m))) →
    ¬ (OMA.S_arxiv_2610_17884.stableKneser G k (by omega)).Colorable (n - 2 * k + 1)

lemma comp_deg_le_of_deg_le {n b : ℕ} {G : SimpleGraph (Fin n)}
    (hdeg : ∀ v : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun w => @Decidable.decide (G.Adj v w) (Classical.propDecidable _))).card ≤ b)
    (C : G.ConnectedComponent) [Fintype C] (u : C) :
    ((Finset.univ : Finset C).filter (fun w => @Decidable.decide (C.toSimpleGraph.Adj u w) (Classical.propDecidable _))).card ≤ b := by
  let emb : C ↪ Fin n := Function.Embedding.subtype _
  let subNbrs := (Finset.univ : Finset C).filter (fun w => @Decidable.decide (C.toSimpleGraph.Adj u w) (Classical.propDecidable _))
  let fullNbrs := (Finset.univ : Finset (Fin n)).filter (fun w => @Decidable.decide (G.Adj u.val w) (Classical.propDecidable _))
  have hsub : subNbrs.map emb ⊆ fullNbrs := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
    have hadj : C.toSimpleGraph.Adj u w := by simpa [subNbrs] using hw
    have hadjG : G.Adj u.val w.val := hadj
    simpa [fullNbrs, emb] using hadjG
  calc subNbrs.card
      = (subNbrs.map emb).card := (Finset.card_map emb).symm
    _ ≤ fullNbrs.card := Finset.card_le_card hsub
    _ ≤ b := hdeg u.val

lemma iso_cycle_of_card_eq {n : ℕ} {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent)
    (iso : C.toSimpleGraph ≃g SimpleGraph.cycleGraph n) :
    Nonempty (G ≃g SimpleGraph.cycleGraph n) := by
  let f0 : Fin n ↪ Fin n := ⟨fun i => (iso.symm i).val, fun a b h => iso.symm.injective (Subtype.ext h)⟩
  have hsurj : Function.Surjective f0 := Finite.injective_iff_surjective.mp f0.injective
  let e : Fin n ≃ Fin n := Equiv.ofBijective f0 ⟨f0.injective, hsurj⟩
  have hiso : SimpleGraph.cycleGraph n ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro i j
        change G.Adj (iso.symm i).val (iso.symm j).val ↔ (SimpleGraph.cycleGraph n).Adj i j
        exact iso.symm.map_rel_iff }
  exact ⟨hiso.symm⟩

lemma closed_path_components_embed {n : ℕ} {G : SimpleGraph (Fin n)}
    (hpaths : ∀ C : G.ConnectedComponent, ∃ m : ℕ, 0 < m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.pathGraph m)) :
    ∀ (s : ℕ) (S : Finset (Fin n)), S.card = s →
      (∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) →
      ∃ e : Fin s ≃ {x : Fin n // x ∈ S},
        ∀ i j : Fin s, G.Adj (e i).val (e j).val → (SimpleGraph.pathGraph s).Adj i j := by
  classical
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro S hkS hclosed
    by_cases hs0 : s = 0
    · subst hs0
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hkS
      have hempty : ∀ x : {x : Fin n // x ∈ S}, False := by
        rintro ⟨xv, hx⟩
        rw [hS0] at hx
        exact Finset.notMem_empty _ hx
      refine ⟨{
        toFun := fun i => Fin.elim0 i
        invFun := fun x => False.elim (hempty x)
        left_inv := fun i => Fin.elim0 i
        right_inv := fun x => False.elim (hempty x)
      }, fun i => Fin.elim0 i⟩
    · have hs_pos : 0 < s := by omega
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let x0 : Fin n := S.min' hne
      have hx0S : x0 ∈ S := Finset.min'_mem S hne
      let C : G.ConnectedComponent := G.connectedComponentMk x0
      have hC_sub_S : ∀ y : Fin n, y ∈ C → y ∈ S := by
        intro y hyC
        have hreach : G.Reachable x0 y := (SimpleGraph.ConnectedComponent.eq.mp hyC).symm
        obtain ⟨w⟩ := hreach
        exact walk_mem_of_closed (S := (S : Set (Fin n))) hclosed w hx0S
      let SC : Finset (Fin n) := S.filter (fun y => y ∈ C)
      let SR : Finset (Fin n) := S.filter (fun y => y ∉ C)
      have hdisj : Disjoint SC SR := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact (Finset.mem_filter.mp hy2).2 (Finset.mem_filter.mp hy1).2
      have hunion : SC ∪ SR = S := by
        ext y
        simp only [SC, SR, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hy; by_cases hyC : y ∈ C
          · exact Or.inl ⟨hy, hyC⟩
          · exact Or.inr ⟨hy, hyC⟩
      have hcard_sum : SC.card + SR.card = s := by
        rw [← hkS, ← hunion, Finset.card_union_of_disjoint hdisj]
      have hmem_SC : ∀ y : Fin n, y ∈ SC ↔ y ∈ C :=
        fun y => ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hC_sub_S y h, h⟩⟩
      obtain ⟨m, hm_pos, ⟨iso⟩⟩ := hpaths C
      let eqvSC : C ≃ {y : Fin n // y ∈ SC} :=
        { toFun := fun u => ⟨u.val, (hmem_SC u.val).mpr u.property⟩
          invFun := fun u => ⟨u.val, (hmem_SC u.val).mp u.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let e1 : Fin m ≃ {y : Fin n // y ∈ SC} := iso.symm.toEquiv.trans eqvSC
      have hm_eq : m = SC.card := by
        have hcard := Fintype.card_congr e1
        simpa using hcard
      have hSR_lt : SR.card < s := by omega
      have hSR_closed : ∀ u ∈ SR, ∀ v, G.Adj u v → v ∈ SR := by
        intro u hu v huv
        obtain ⟨huS, hunC⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_filter.mpr ⟨hclosed u huS v huv, ?_⟩
        intro hvC
        exact hunC ((C.mem_supp_congr_adj huv).mpr hvC)
      obtain ⟨e2, he2⟩ := ih SR.card hSR_lt SR rfl hSR_closed
      let fn : Fin s → {y : Fin n // y ∈ S} := fun i =>
        if hi : i.val < m then
          ⟨(e1 ⟨i.val, hi⟩).val, (Finset.mem_filter.mp (e1 ⟨i.val, hi⟩).property).1⟩
        else
          ⟨(e2 ⟨i.val - m, by omega⟩).val, (Finset.mem_filter.mp (e2 ⟨i.val - m, by omega⟩).property).1⟩
      have hinj : Function.Injective fn := by
        intro a b hab
        have hval : (fn a).val = (fn b).val := congrArg Subtype.val hab
        dsimp [fn] at hval
        split_ifs at hval with ha hb hb
        · have he1 := e1.injective (Subtype.ext hval)
          exact Fin.ext (by simpa using congrArg Fin.val he1)
        · exfalso
          have haC : (e1 ⟨a.val, ha⟩).val ∈ C := (hmem_SC _).mp (e1 ⟨a.val, ha⟩).property
          have hbnC : (e2 ⟨b.val - m, by omega⟩).val ∉ C := (Finset.mem_filter.mp (e2 ⟨b.val - m, by omega⟩).property).2
          rw [hval] at haC
          exact hbnC haC
        · exfalso
          have hbC : (e1 ⟨b.val, hb⟩).val ∈ C := (hmem_SC _).mp (e1 ⟨b.val, hb⟩).property
          have hanC : (e2 ⟨a.val - m, by omega⟩).val ∉ C := (Finset.mem_filter.mp (e2 ⟨a.val - m, by omega⟩).property).2
          rw [← hval] at hbC
          exact hanC hbC
        · have he2' := e2.injective (Subtype.ext hval)
          have hv := congrArg Fin.val he2'
          dsimp at hv
          have := a.isLt; have := b.isLt
          exact Fin.ext (by omega)
      have hbij : Function.Bijective fn :=
        (Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, by simp [hkS]⟩
      let e : Fin s ≃ {y : Fin n // y ∈ S} := Equiv.ofBijective fn hbij
      have he_eq : ∀ i : Fin s, e i = fn i := fun _ => rfl
      refine ⟨e, ?_⟩
      intro i j hadj
      rw [he_eq, he_eq] at hadj
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · dsimp [fn] at hadj
        rw [dif_pos hi, dif_pos hj] at hadj
        have hadjC : C.toSimpleGraph.Adj (iso.symm ⟨i.val, hi⟩) (iso.symm ⟨j.val, hj⟩) := hadj
        have hadjP : (SimpleGraph.pathGraph m).Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩ :=
          iso.symm.map_rel_iff.mp hadjC
        rw [SimpleGraph.pathGraph_adj] at hadjP ⊢
        simpa using hadjP
      · exfalso
        dsimp [fn] at hadj
        rw [dif_pos hi, dif_neg hj] at hadj
        have hiC : (e1 ⟨i.val, hi⟩).val ∈ C := (hmem_SC _).mp (e1 ⟨i.val, hi⟩).property
        have hjnC : (e2 ⟨j.val - m, by omega⟩).val ∉ C := (Finset.mem_filter.mp (e2 ⟨j.val - m, by omega⟩).property).2
        exact hjnC ((C.mem_supp_congr_adj hadj).mp hiC)
      · exfalso
        dsimp [fn] at hadj
        rw [dif_neg hi, dif_pos hj] at hadj
        have hjC : (e1 ⟨j.val, hj⟩).val ∈ C := (hmem_SC _).mp (e1 ⟨j.val, hj⟩).property
        have hinC : (e2 ⟨i.val - m, by omega⟩).val ∉ C := (Finset.mem_filter.mp (e2 ⟨i.val - m, by omega⟩).property).2
        exact hinC ((C.mem_supp_congr_adj hadj).mpr hjC)
      · dsimp [fn] at hadj
        rw [dif_neg hi, dif_neg hj] at hadj
        have hadjP := he2 ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ hadj
        rw [SimpleGraph.pathGraph_adj] at hadjP ⊢
        dsimp at hadjP
        omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_17884.main := by
  intro hH1 hH2 k n hk hn G
  classical
  rw [chromaticNumber_eq_iff_not_colorable hk hn G]
  constructor
  · intro hnot
    have hdeg2 : ∀ v : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun w => @Decidable.decide (G.Adj v w) (Classical.propDecidable _))).card ≤ 2 := by
      intro v
      by_contra hgt
      exact hnot (stableKneser_colorable_of_deg_ge_three hk hn G v (by omega))
    have hcomp_all : ∀ C : G.ConnectedComponent,
        (∃ m : ℕ, 0 < m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.pathGraph m)) ∨
        (∃ m : ℕ, 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m)) := by
      intro C
      have : Nonempty C := C.connected_toSimpleGraph.nonempty
      exact connected_deg_le_two_iso C.toSimpleGraph C.connected_toSimpleGraph (comp_deg_le_of_deg_le hdeg2 C)
    by_cases hall_good : ∀ C : G.ConnectedComponent,
        (∃ m : ℕ, 0 < m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.pathGraph m)) ∨
        (∃ m : ℕ, 4 * k - 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m))
    · exact Or.inr hall_good
    · obtain ⟨C, hCbad⟩ := Classical.not_forall.mp hall_good
      rcases hcomp_all C with hpath | ⟨m, hm3, ⟨iso⟩⟩
      · exact False.elim (hCbad (Or.inl hpath))
      · have hm_short : m ≤ 4 * k - 4 := by
          by_contra hlong
          exact hCbad (Or.inr ⟨m, by omega, ⟨iso⟩⟩)
        have hf0_ex : ∃ f0 : Fin m ↪ Fin n, ∀ i j, (SimpleGraph.cycleGraph m).Adj i j → G.Adj (f0 i) (f0 j) :=
          ⟨⟨fun i => (iso.symm i).val, fun a b h => iso.symm.injective (Subtype.ext h)⟩,
           fun i j hadj => iso.symm.map_rel_iff.mpr hadj⟩
        obtain ⟨f0, hf0⟩ := hf0_ex
        have hm_le_n : m ≤ n := by simpa using Fintype.card_le_of_embedding f0
        by_cases hmn_eq : m = n
        · subst hmn_eq
          exact Or.inl (iso_cycle_of_card_eq C iso)
        · exfalso
          have hm_lt_n : m < n := by omega
          by_cases hm_le_2k : m ≤ 2 * k
          · by_cases hmod : m % 2 = 1
            · obtain ⟨r, hmr⟩ : ∃ r, 2 * r + 1 = m := ⟨m / 2, by omega⟩
              subst hmr
              exact hnot (stableKneser_colorable_of_odd_cycle hk hn (by omega) (by omega) G f0 hf0)
            · obtain ⟨r, hmr⟩ : ∃ r, 2 * r = m := ⟨m / 2, by omega⟩
              subst hmr
              exact hnot (stableKneser_colorable_of_even_cycle hk hn (by omega) (by omega) G f0 hf0)
          · exact hnot (stableKneser_colorable_of_med_cycle hk hn (by omega) hm_short hm_lt_n G f0 hf0)
  · intro hrhs
    rcases hrhs with hisoG | hcomp
    · obtain ⟨isoG⟩ := hisoG
      intro hcolG
      apply hH1 k n hk hn
      exact stableKneser_colorable_of_spanning (by omega) isoG.toEquiv
        (fun u v hadj => isoG.map_rel_iff.mpr hadj) hcolG
    · by_cases hex_cyc : ∃ C : G.ConnectedComponent, ∃ m : ℕ, 4 * k - 3 ≤ m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.cycleGraph m)
      · by_cases hGconn : G.Connected
        · obtain ⟨C, m, hm_ge, ⟨iso⟩⟩ := hex_cyc
          have hm_pos : 0 < m := by omega
          let u0 : C := iso.symm ⟨0, hm_pos⟩
          have hall_C : ∀ x : Fin n, x ∈ C := by
            intro x
            have hreach : G.Reachable u0.val x := hGconn.preconnected u0.val x
            have heq : G.connectedComponentMk u0.val = G.connectedComponentMk x :=
              SimpleGraph.ConnectedComponent.sound hreach
            exact heq.symm.trans u0.property
          let eqvC : C ≃ Fin n :=
            { toFun := Subtype.val
              invFun := fun x => ⟨x, hall_C x⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          have hmn_eq : m = n := by
            simpa using Fintype.card_congr (iso.symm.toEquiv.trans eqvC)
          obtain ⟨isoG⟩ := iso_cycle_of_card_eq C (hmn_eq ▸ iso)
          intro hcolG
          apply hH1 k n hk hn
          exact stableKneser_colorable_of_spanning (by omega) isoG.toEquiv
            (fun u v hadj => isoG.map_rel_iff.mpr hadj) hcolG
        · exact hH2 k n hk hn G hGconn hex_cyc hcomp
      · have hpaths : ∀ C : G.ConnectedComponent, ∃ m : ℕ, 0 < m ∧ Nonempty (C.toSimpleGraph ≃g SimpleGraph.pathGraph m) := by
          intro C
          rcases hcomp C with hp | hc
          · exact hp
          · exact False.elim (hex_cyc ⟨C, hc⟩)
        obtain ⟨e0, he0⟩ := closed_path_components_embed hpaths n Finset.univ (by simp) (fun _ _ _ _ => Finset.mem_univ _)
        let eqvUniv : {x : Fin n // x ∈ (Finset.univ : Finset (Fin n))} ≃ Fin n :=
          { toFun := Subtype.val
            invFun := fun x => ⟨x, Finset.mem_univ x⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let e : Fin n ≃ Fin n := e0.trans eqvUniv
        let f : Fin n ≃ Fin n := e.symm
        have hf : ∀ u v : Fin n, G.Adj u v → (SimpleGraph.cycleGraph n).Adj (f u) (f v) := by
          intro u v hadj
          have he_adj : G.Adj (e0 (f u)).val (e0 (f v)).val := by
            have hu : (e0 (f u)).val = u := e.apply_symm_apply u
            have hv : (e0 (f v)).val = v := e.apply_symm_apply v
            rw [hu, hv]; exact hadj
          have hp_adj := he0 (f u) (f v) he_adj
          rw [SimpleGraph.pathGraph_adj] at hp_adj
          rw [cycleGraph_adj_val (by omega : 3 ≤ n)]
          rcases hp_adj with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        intro hcolG
        apply hH1 k n hk hn
        exact stableKneser_colorable_of_spanning (by omega) f hf hcolG

end OMA.R_arxiv_2610_17884_R1
