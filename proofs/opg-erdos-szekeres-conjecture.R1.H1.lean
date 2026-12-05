import OMAReductions.R_opg_erdos_szekeres_conjecture_R1

-- Credit: @Oceanswave

/-!
Proves `opg-erdos-szekeres-conjecture.R1.H1`: proves the `n = 3` base case (a non-collinear
triple is in convex position via `convexHull_pair`), trims `S` to exact size `2 ^ (n - 2) + 1`
for `n ≥ 4`, and applies a horizontal shear `LinearEquiv` avoiding the finitely many bad slopes
so all first coordinates are pairwise distinct while preserving general and convex position.
-/

open OMA.S_opg_erdos_szekeres_conjecture

private def shearFun (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => match i with
    | ⟨0, _⟩ => x 0 + t * x 1
    | ⟨1, _⟩ => x 1)

private def shearEquiv (t : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := shearFun t
  invFun := shearFun (-t)
  left_inv x := by
    ext i
    fin_cases i
    · change (x 0 + t * x 1) + (-t) * x 1 = x 0
      ring
    · rfl
  right_inv x := by
    ext i
    fin_cases i
    · change (x 0 + (-t) * x 1) + t * x 1 = x 0
      ring
    · rfl
  map_add' x y := by
    ext i
    fin_cases i
    · change (x 0 + y 0) + t * (x 1 + y 1) = (x 0 + t * x 1) + (y 0 + t * y 1)
      ring
    · rfl
  map_smul' c x := by
    ext i
    fin_cases i
    · simp only [shearFun, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [shearFun, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]

private lemma linearEquiv_preserves_collinear
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    {s : Set (EuclideanSpace ℝ (Fin 2))} (h : Collinear ℝ s) :
    Collinear ℝ (L '' s) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  obtain ⟨p₀, v, hv⟩ := h
  refine ⟨L p₀, L v, ?_⟩
  rintro _ ⟨q, hqs, rfl⟩
  obtain ⟨r, rfl⟩ := hv q hqs
  refine ⟨r, ?_⟩
  rw [vadd_eq_add, vadd_eq_add, map_add, map_smul]

theorem OMA.solution : OMA.R_opg_erdos_szekeres_conjecture_R1.H1 := by
  intro h2 n hn S hgp hcard
  by_cases hn3 : n = 3
  · subst hn3
    have h3 : 3 ≤ S.card := by omega
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq h3
    refine ⟨T, hTS, hTcard, fun p hp hp_hull => ?_⟩
    have hcard2 : (T.erase p).card = 2 := by
      rw [Finset.card_erase_of_mem hp, hTcard]
    obtain ⟨b, c, hbc, hTeq⟩ := Finset.card_eq_two.mp hcard2
    have hb_er : b ∈ T.erase p := by rw [hTeq]; simp
    have hc_er : c ∈ T.erase p := by rw [hTeq]; simp
    have hbp : b ≠ p := (Finset.mem_erase.mp hb_er).1
    have hcp : c ≠ p := (Finset.mem_erase.mp hc_er).1
    have hbT : b ∈ T := (Finset.mem_erase.mp hb_er).2
    have hcT : c ∈ T := (Finset.mem_erase.mp hc_er).2
    have hset : ((↑(T.erase p)) : Set (EuclideanSpace ℝ (Fin 2))) = {b, c} := by
      rw [hTeq, Finset.coe_insert, Finset.coe_singleton]
    rw [hset, convexHull_pair] at hp_hull
    obtain ⟨α, β, _, _, hαβ, hp_eq⟩ := hp_hull
    have hcol : Collinear ℝ ({p, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨b, c - b, fun q hq => ?_⟩
      rcases hq with rfl | rfl | rfl
      · refine ⟨β, ?_⟩
        rw [vadd_eq_add, ← hp_eq]
        have hα : α = 1 - β := by linarith
        rw [hα, sub_smul, one_smul, smul_sub]
        abel
      · exact ⟨0, by rw [vadd_eq_add]; simp⟩
      · exact ⟨1, by rw [vadd_eq_add]; simp⟩
    exact hgp p (hTS hp) b (hTS hbT) c (hTS hcT) hbp.symm hbc hcp.symm hcol
  · have hn4 : 4 ≤ n := by omega
    obtain ⟨S₀, hS₀S, hS₀card⟩ := Finset.exists_subset_card_eq hcard
    have hgp₀ : IsGeneralPosition S₀ :=
      fun a ha b hb c hc hab hbc hac => hgp a (hS₀S ha) b (hS₀S hb) c (hS₀S hc) hab hbc hac
    let bad : Set ℝ :=
      {t : ℝ | ∃ a ∈ S₀, ∃ b ∈ S₀, a ≠ b ∧ a 0 + t * a 1 = b 0 + t * b 1}
    have hbad_fin : bad.Finite := by
      let slope : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun p => (p.2 0 - p.1 0) / (p.1 1 - p.2 1)
      have hsub : bad ⊆ slope '' ((S₀ ×ˢ S₀ : Finset _) : Set _) := by
        rintro t ⟨a, ha, b, hb, hab, heq⟩
        have h1ne : a 1 - b 1 ≠ 0 := by
          intro h0
          apply hab
          ext i
          fin_cases i
          · change a 0 = b 0
            have h1 : a 1 = b 1 := sub_eq_zero.mp h0
            rw [h1] at heq
            linarith
          · exact sub_eq_zero.mp h0
        refine ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha, hb⟩), ?_⟩
        dsimp only [slope]
        symm
        rw [eq_div_iff h1ne]
        linarith
      exact ((Finset.finite_toSet (S₀ ×ˢ S₀)).image slope).subset hsub
    obtain ⟨t, ht_not_bad⟩ := hbad_fin.infinite_compl.nonempty
    let L := shearEquiv t
    let embL : EuclideanSpace ℝ (Fin 2) ↪ EuclideanSpace ℝ (Fin 2) := ⟨L, L.injective⟩
    let S' : Finset (EuclideanSpace ℝ (Fin 2)) := S₀.map embL
    have hS'card : S'.card = 2 ^ (n - 2) + 1 := by
      rw [Finset.card_map, hS₀card]
    have hgp' : IsGeneralPosition S' := by
      intro a' ha' b' hb' c' hc' hab' hbc' hac' hcol'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hb'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hc'
      have hab : a ≠ b := fun h => hab' (congrArg embL h)
      have hbc : b ≠ c := fun h => hbc' (congrArg embL h)
      have hac : a ≠ c := fun h => hac' (congrArg embL h)
      change Collinear ℝ ({L a, L b, L c} : Set (EuclideanSpace ℝ (Fin 2))) at hcol'
      have hcol : Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
        have himg := linearEquiv_preserves_collinear L.symm hcol'
        have hset : L.symm '' ({L a, L b, L c} : Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c} := by
          ext x
          simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨y, rfl | rfl | rfl, rfl⟩
            · exact Or.inl (L.symm_apply_apply a)
            · exact Or.inr (Or.inl (L.symm_apply_apply b))
            · exact Or.inr (Or.inr (L.symm_apply_apply c))
          · rintro (hx | hx | hx)
            · exact ⟨L a, Or.inl rfl, (L.symm_apply_apply a).trans hx.symm⟩
            · exact ⟨L b, Or.inr (Or.inl rfl), (L.symm_apply_apply b).trans hx.symm⟩
            · exact ⟨L c, Or.inr (Or.inr rfl), (L.symm_apply_apply c).trans hx.symm⟩
        rw [hset] at himg
        exact himg
      exact hgp₀ a ha b hb c hc hab hbc hac hcol
    have hx_dist : ∀ a' ∈ S', ∀ b' ∈ S', a' ≠ b' → a' 0 ≠ b' 0 := by
      intro a' ha' b' hb' hab' h0eq
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hb'
      have hab : a ≠ b := fun h => hab' (congrArg embL h)
      exact ht_not_bad ⟨a, ha, b, hb, hab, h0eq⟩
    obtain ⟨T', hT'S', hT'card, hT'conv⟩ := h2 n hn4 S' hgp' hS'card hx_dist
    let embInv : EuclideanSpace ℝ (Fin 2) ↪ EuclideanSpace ℝ (Fin 2) :=
      ⟨L.symm, L.symm.injective⟩
    refine ⟨T'.map embInv, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨p', hp'T', rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨q, hqS₀, hqp'⟩ := Finset.mem_map.mp (hT'S' hp'T')
      have hpeq : embInv p' = q := by
        show L.symm p' = q
        rw [← hqp']
        exact L.symm_apply_apply q
      exact hS₀S (hpeq ▸ hqS₀)
    · rw [Finset.card_map, hT'card]
    · intro p hp hp_hull
      obtain ⟨p', hp'T', rfl⟩ := Finset.mem_map.mp hp
      have herase : ((↑((T'.map embInv).erase (embInv p'))) : Set (EuclideanSpace ℝ (Fin 2))) =
          L.symm.toLinearMap '' ((↑(T'.erase p')) : Set (EuclideanSpace ℝ (Fin 2))) := by
        ext x
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_map, Set.mem_image]
        constructor
        · rintro ⟨hxne, ⟨q', hq'T', rfl⟩⟩
          exact ⟨q', ⟨fun h => hxne (congrArg embInv h), hq'T'⟩, rfl⟩
        · rintro ⟨q', ⟨hq'ne, hq'T'⟩, rfl⟩
          exact ⟨fun h => hq'ne (L.symm.injective h), ⟨q', hq'T', rfl⟩⟩
      have hconv := LinearMap.image_convexHull L.symm.toLinearMap
        ((↑(T'.erase p')) : Set (EuclideanSpace ℝ (Fin 2)))
      rw [herase, ← hconv] at hp_hull
      obtain ⟨q', hq'hull, hq'eq⟩ := hp_hull
      have hqp : q' = p' := L.symm.injective hq'eq
      exact hT'conv p' hp'T' (hqp ▸ hq'hull)
