import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1

/-!
# Linear 4-uniform hypergraph indexing of rich secants on a graph `{(x, f x) : x ∈ X}`

Given `X : Finset ℝ` and `f : ℝ → ℝ` whose graph lies in a `NonCollinearFor 5` set `U ⊆ ℝ²`:
1. Every secant through two distinct abscissae `a ≠ b` contains at most `4` abscissae of `X`.
2. Any two distinct abscissae on the same secant determine the exact same secant subset of `X`.
3. Taking `E` to be the pairs `(min, max)` of extreme abscissae of 4-point secants, with `y e < z e`
   the two middle abscissae, gives a 12-to-1 fiber map from ordered distinct pairs on rich secants
   to `E` (since `4 * 4 - 4 = 12`) and pairwise intersection cardinality at most `1`.
-/

section Erdos101SecantHelpers

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R7
open scoped Classical Finset

private lemma col_iff_of_distinct (f : ℝ → ℝ) {a b u v : ℝ}
    (hab : a ≠ b) (huv : u ≠ v)
    (hu : (b - a) * (f u - f a) = (f b - f a) * (u - a))
    (hv : (b - a) * (f v - f a) = (f b - f a) * (v - a))
    (t : ℝ) :
    (v - u) * (f t - f u) = (f v - f u) * (t - u) ↔
      (b - a) * (f t - f a) = (f b - f a) * (t - a) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hslope : (b - a) * (f v - f u) = (f b - f a) * (v - u) := by linarith
  constructor
  · intro ht
    have hmul : (v - u) * ((b - a) * (f t - f a) - (f b - f a) * (t - a)) = 0 := by
      have h1 : (b - a) * ((v - u) * (f t - f u)) = (b - a) * ((f v - f u) * (t - u)) :=
        congrArg (fun z => (b - a) * z) ht
      have h2 : (b - a) * ((f v - f u) * (t - u)) = ((b - a) * (f v - f u)) * (t - u) := by ring
      rw [h2, hslope] at h1
      calc
        (v - u) * ((b - a) * (f t - f a) - (f b - f a) * (t - a))
            = (b - a) * ((v - u) * (f t - f u)) + (v - u) * ((b - a) * (f u - f a)) -
                (f b - f a) * (v - u) * (t - u) - (v - u) * ((f b - f a) * (u - a)) := by ring
        _ = (f b - f a) * (v - u) * (t - u) + (v - u) * ((f b - f a) * (u - a)) -
                (f b - f a) * (v - u) * (t - u) - (v - u) * ((f b - f a) * (u - a)) := by
              rw [h1, hu]
        _ = 0 := by ring
    have hzero := (mul_eq_zero.mp hmul).resolve_left hvu
    linarith
  · intro ht
    have hmul : (b - a) * ((v - u) * (f t - f u) - (f v - f u) * (t - u)) = 0 := by
      calc
        (b - a) * ((v - u) * (f t - f u) - (f v - f u) * (t - u))
            = (v - u) * ((b - a) * (f t - f a)) - (v - u) * ((b - a) * (f u - f a)) -
                ((b - a) * (f v - f u)) * (t - u) := by ring
        _ = (v - u) * ((f b - f a) * (t - a)) - (v - u) * ((f b - f a) * (u - a)) -
                ((f b - f a) * (v - u)) * (t - u) := by rw [ht, hu, hslope]
        _ = 0 := by ring
    have hzero := (mul_eq_zero.mp hmul).resolve_left hba
    linarith

private lemma graph_collinear (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) (S : Finset ℝ)
    (hS : ∀ t ∈ S, (b - a) * (f t - f a) = (f b - f a) * (t - a)) :
    Collinear ℝ ((S.image (fun x => (!₂[x, f x] : ℝ²)) : Finset ℝ²) : Set ℝ²) := by
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hmem : (!₂[x₀, f x₀] : ℝ²) ∈ ((S.image (fun x => (!₂[x, f x] : ℝ²)) : Finset ℝ²) : Set ℝ²) := by
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx₀)
    rw [collinear_iff_of_mem hmem]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    refine ⟨(!₂[1, (f b - f a) / (b - a)] : ℝ²), ?_⟩
    intro p hp
    rw [Finset.mem_coe, Finset.mem_image] at hp
    obtain ⟨t, htS, rfl⟩ := hp
    refine ⟨t - x₀, ?_⟩
    apply r2_ext
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change t = (t - x₀) * 1 + x₀
      ring
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have ht := hS t htS
      have h0 := hS x₀ hx₀
      have hdiff : (b - a) * (f t - f x₀) = (f b - f a) * (t - x₀) := by linarith
      change f t = (t - x₀) * ((f b - f a) / (b - a)) + f x₀
      field_simp [hba]
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [collinear_empty]

end Erdos101SecantHelpers

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R7 in
theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro U W X f hWU hnc hg
  let L : ℝ → ℝ → Finset ℝ := fun a b =>
    X.filter (fun t => (b - a) * (f t - f a) = (f b - f a) * (t - a))
  have hL_eq : ∀ {a b u v : ℝ}, a ≠ b → u ≠ v → u ∈ L a b → v ∈ L a b → L u v = L a b := by
    intro a b u v hab huv hu hv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    ext t
    simp only [L, Finset.mem_filter]
    exact and_congr_right fun _ => col_iff_of_distinct f hab huv hu' hv' t
  have hL_le_four : ∀ {a b : ℝ}, a ≠ b → (L a b).card ≤ 4 := by
    intro a b hab
    by_contra hgt
    have h5 : 5 ≤ (L a b).card := by omega
    obtain ⟨S, hSL, hScard⟩ := Finset.exists_subset_card_eq h5
    let g : ℝ → ℝ² := fun x => (!₂[x, f x] : ℝ²)
    have hginj : Function.Injective g := by
      intro x₁ x₂ h
      simpa [g] using congrArg (fun p : ℝ² => p 0) h
    let T : Set ℝ² := ((S.image g : Finset ℝ²) : Set ℝ²)
    have hTsub : T ⊆ (U : Set ℝ²) := by
      intro p hp
      rw [Finset.mem_coe, Finset.mem_image] at hp
      obtain ⟨t, htS, rfl⟩ := hp
      have htX : t ∈ X := (Finset.mem_filter.mp (hSL htS)).1
      exact Finset.mem_coe.mpr (hWU (hg t htX))
    have hTfin : T.Finite := Finset.finite_toSet _
    have hTcard : T.ncard = 5 := by
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective S hginj, hScard]
    have hTcol : Collinear ℝ T :=
      graph_collinear f hab S (fun t htS => (Finset.mem_filter.mp (hSL htS)).2)
    exact hnc T hTsub hTfin hTcard hTcol
  let E : Finset (ℝ × ℝ) :=
    (X ×ˢ X).filter fun e =>
      e.1 < e.2 ∧ (L e.1 e.2).card = 4 ∧ ∀ t ∈ L e.1 e.2, e.1 ≤ t ∧ t ≤ e.2
  let mid : ℝ × ℝ → Finset ℝ := fun e => ((L e.1 e.2).erase e.1).erase e.2
  let y : ℝ × ℝ → ℝ := fun e => if h : (mid e).Nonempty then (mid e).min' h else 0
  let z : ℝ × ℝ → ℝ := fun e => if h : (mid e).Nonempty then (mid e).max' h else 0
  have hmem_L_left : ∀ {a b : ℝ}, a ∈ X → a ∈ L a b := by
    intro a b ha
    exact Finset.mem_filter.mpr ⟨ha, by ring⟩
  have hmem_L_right : ∀ {a b : ℝ}, b ∈ X → b ∈ L a b := by
    intro a b hb
    exact Finset.mem_filter.mpr ⟨hb, by ring⟩
  have hedge : ∀ e ∈ E,
      y e ∈ X ∧ z e ∈ X ∧ e.1 < y e ∧ y e < z e ∧ z e < e.2 ∧
      (∀ t ∈ ({y e, z e} : Finset ℝ),
        (e.2 - e.1) * (f t - f e.1) = (f e.2 - f e.1) * (t - e.1)) ∧
      ({e.1, y e, z e, e.2} : Finset ℝ) = L e.1 e.2 := by
    intro e he
    obtain ⟨heXX, hlt, hcard4, hbounds⟩ := Finset.mem_filter.mp he
    obtain ⟨he1X, he2X⟩ := Finset.mem_product.mp heXX
    have he1L : e.1 ∈ L e.1 e.2 := hmem_L_left he1X
    have he2L : e.2 ∈ L e.1 e.2 := hmem_L_right he2X
    have he2_er : e.2 ∈ (L e.1 e.2).erase e.1 :=
      Finset.mem_erase.mpr ⟨ne_of_gt hlt, he2L⟩
    have hmid_card : (mid e).card = 2 := by
      dsimp only [mid]
      rw [Finset.card_erase_of_mem he2_er, Finset.card_erase_of_mem he1L, hcard4]
    have hmid_ne : (mid e).Nonempty := Finset.card_pos.mp (by omega)
    have hy_eq : y e = (mid e).min' hmid_ne := dif_pos hmid_ne
    have hz_eq : z e = (mid e).max' hmid_ne := dif_pos hmid_ne
    have hy_mid : y e ∈ mid e := by rw [hy_eq]; exact Finset.min'_mem _ hmid_ne
    have hz_mid : z e ∈ mid e := by rw [hz_eq]; exact Finset.max'_mem _ hmid_ne
    have hy_ne2 : y e ≠ e.2 := (Finset.mem_erase.mp hy_mid).1
    have hy_er1 : y e ∈ (L e.1 e.2).erase e.1 := (Finset.mem_erase.mp hy_mid).2
    have hy_ne1 : y e ≠ e.1 := (Finset.mem_erase.mp hy_er1).1
    have hy_L : y e ∈ L e.1 e.2 := (Finset.mem_erase.mp hy_er1).2
    have hz_ne2 : z e ≠ e.2 := (Finset.mem_erase.mp hz_mid).1
    have hz_er1 : z e ∈ (L e.1 e.2).erase e.1 := (Finset.mem_erase.mp hz_mid).2
    have hz_ne1 : z e ≠ e.1 := (Finset.mem_erase.mp hz_er1).1
    have hz_L : z e ∈ L e.1 e.2 := (Finset.mem_erase.mp hz_er1).2
    have hy_X : y e ∈ X := (Finset.mem_filter.mp hy_L).1
    have hz_X : z e ∈ X := (Finset.mem_filter.mp hz_L).1
    have hy_bounds := hbounds (y e) hy_L
    have hz_bounds := hbounds (z e) hz_L
    have h1y : e.1 < y e := lt_of_le_of_ne hy_bounds.1 hy_ne1.symm
    have hz2 : z e < e.2 := lt_of_le_of_ne hz_bounds.2 hz_ne2
    have hyz_le : y e ≤ z e := by
      rw [hy_eq]
      exact Finset.min'_le _ _ hz_mid
    have hyz_ne : y e ≠ z e := by
      intro heq
      have hsub : mid e ⊆ {y e} := by
        intro t ht
        rw [Finset.mem_singleton]
        have hlo : y e ≤ t := by rw [hy_eq]; exact Finset.min'_le _ _ ht
        have hhi : t ≤ y e := by rw [heq, hz_eq]; exact Finset.le_max' _ _ ht
        exact le_antisymm hhi hlo
      have hle1 : (mid e).card ≤ 1 := by
        calc (mid e).card ≤ ({y e} : Finset ℝ).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
      omega
    have hyz : y e < z e := lt_of_le_of_ne hyz_le hyz_ne
    have hcol : ∀ t ∈ ({y e, z e} : Finset ℝ),
        (e.2 - e.1) * (f t - f e.1) = (f e.2 - f e.1) * (t - e.1) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact (Finset.mem_filter.mp hy_L).2
      · exact (Finset.mem_filter.mp hz_L).2
    have hquad_eq : ({e.1, y e, z e, e.2} : Finset ℝ) = L e.1 e.2 := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact he1L
        · exact hy_L
        · exact hz_L
        · exact he2L
      · rw [hcard4]
        have h4 : ({e.1, y e, z e, e.2} : Finset ℝ).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [ne_of_lt hz2]
          · simp [ne_of_lt hyz, ne_of_lt (lt_trans hyz hz2)]
          · simp [ne_of_lt h1y, ne_of_lt (lt_trans h1y hyz),
              ne_of_lt (lt_trans (lt_trans h1y hyz) hz2)]
        omega
    exact ⟨hy_X, hz_X, h1y, hyz, hz2, hcol, hquad_eq⟩
  refine ⟨E, y, z, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · -- Exact 12-to-1 count via fiberwise map `φ ab = (min' (L ab.1 ab.2), max' (L ab.1 ab.2))`.
    let P : Finset (ℝ × ℝ) :=
      (X ×ˢ X).filter (fun ab => ab.1 ≠ ab.2 ∧ 4 ≤ (L ab.1 ab.2).card)
    let φ : ℝ × ℝ → ℝ × ℝ := fun ab =>
      if h : (L ab.1 ab.2).Nonempty then
        ((L ab.1 ab.2).min' h, (L ab.1 ab.2).max' h)
      else (0, 0)
    have hmaps : ∀ ab ∈ P, φ ab ∈ E := by
      intro ab hab
      obtain ⟨habXX, hne, hge4⟩ := Finset.mem_filter.mp hab
      have hcard4 : (L ab.1 ab.2).card = 4 := le_antisymm (hL_le_four hne) hge4
      have hLne : (L ab.1 ab.2).Nonempty := Finset.card_pos.mp (by omega)
      have hφ : φ ab = ((L ab.1 ab.2).min' hLne, (L ab.1 ab.2).max' hLne) := dif_pos hLne
      rw [hφ]
      set m := (L ab.1 ab.2).min' hLne
      set M := (L ab.1 ab.2).max' hLne
      have hmL : m ∈ L ab.1 ab.2 := Finset.min'_mem _ hLne
      have hML : M ∈ L ab.1 ab.2 := Finset.max'_mem _ hLne
      have hmX : m ∈ X := (Finset.mem_filter.mp hmL).1
      have hMX : M ∈ X := (Finset.mem_filter.mp hML).1
      have hmM_le : m ≤ M := Finset.min'_le _ _ hML
      have hmM_ne : m ≠ M := by
        intro heq
        have hsub : L ab.1 ab.2 ⊆ {m} := by
          intro t ht
          rw [Finset.mem_singleton]
          exact le_antisymm (heq ▸ Finset.le_max' _ _ ht) (Finset.min'_le _ _ ht)
        have hle1 : (L ab.1 ab.2).card ≤ 1 := by
          calc (L ab.1 ab.2).card ≤ ({m} : Finset ℝ).card := Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton _
        omega
      have hmM_lt : m < M := lt_of_le_of_ne hmM_le hmM_ne
      have hLmM : L m M = L ab.1 ab.2 := hL_eq hne hmM_ne hmL hML
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmX, hMX⟩, hmM_lt, ?_, ?_⟩
      · rw [hLmM, hcard4]
      · intro t ht
        rw [hLmM] at ht
        exact ⟨Finset.min'_le _ _ ht, Finset.le_max' _ _ ht⟩
    have hfiber : ∀ e ∈ E, (P.filter (fun ab => φ ab = e)).card = 12 := by
      intro e he
      obtain ⟨heXX, hlt, hcard4, hbounds⟩ := Finset.mem_filter.mp he
      obtain ⟨he1X, he2X⟩ := Finset.mem_product.mp heXX
      have hset : P.filter (fun ab => φ ab = e) = (L e.1 e.2).offDiag := by
        ext ab
        simp only [Finset.mem_filter, Finset.mem_offDiag]
        constructor
        · rintro ⟨habP, hφe⟩
          obtain ⟨habXX, hne, hge4⟩ := Finset.mem_filter.mp habP
          obtain ⟨haX, hbX⟩ := Finset.mem_product.mp habXX
          have hLne : (L ab.1 ab.2).Nonempty := Finset.card_pos.mp (by omega)
          have hφ : φ ab = ((L ab.1 ab.2).min' hLne, (L ab.1 ab.2).max' hLne) := dif_pos hLne
          have he1_eq : (L ab.1 ab.2).min' hLne = e.1 := by
            have := congrArg Prod.fst (hφ.symm.trans hφe)
            exact this
          have he2_eq : (L ab.1 ab.2).max' hLne = e.2 := by
            have := congrArg Prod.snd (hφ.symm.trans hφe)
            exact this
          have he1L : e.1 ∈ L ab.1 ab.2 := he1_eq ▸ Finset.min'_mem _ hLne
          have he2L : e.2 ∈ L ab.1 ab.2 := he2_eq ▸ Finset.max'_mem _ hLne
          have hLeq : L e.1 e.2 = L ab.1 ab.2 := hL_eq hne (ne_of_lt hlt) he1L he2L
          rw [hLeq]
          exact ⟨hmem_L_left haX, hmem_L_right hbX, hne⟩
        · rintro ⟨haL, hbL, hne⟩
          have haX : ab.1 ∈ X := (Finset.mem_filter.mp haL).1
          have hbX : ab.2 ∈ X := (Finset.mem_filter.mp hbL).1
          have hLeq : L ab.1 ab.2 = L e.1 e.2 := hL_eq (ne_of_lt hlt) hne haL hbL
          have hcard : (L ab.1 ab.2).card = 4 := by rw [hLeq, hcard4]
          have hLne : (L ab.1 ab.2).Nonempty := Finset.card_pos.mp (by omega)
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haX, hbX⟩, hne, by omega⟩, ?_⟩
          rw [show φ ab = ((L ab.1 ab.2).min' hLne, (L ab.1 ab.2).max' hLne) from dif_pos hLne]
          apply Prod.ext
          · apply le_antisymm
            · apply Finset.min'_le
              rw [hLeq]
              exact hmem_L_left he1X
            · set m := (L ab.1 ab.2).min' hLne
              have hm : m ∈ L e.1 e.2 := by rw [← hLeq]; exact Finset.min'_mem _ hLne
              exact (hbounds m hm).1
          · apply le_antisymm
            · set M := (L ab.1 ab.2).max' hLne
              have hM : M ∈ L e.1 e.2 := by rw [← hLeq]; exact Finset.max'_mem _ hLne
              exact (hbounds M hM).2
            · apply Finset.le_max'
              rw [hLeq]
              exact hmem_L_right he2X
      rw [hset, Finset.offDiag_card, hcard4]
    change P.card = 12 * E.card
    rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := E) hmaps]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e he
    obtain ⟨hyX, hzX, h1y, hyz, hz2, hcol, _⟩ := hedge e he
    exact ⟨hyX, hzX, h1y, hyz, hz2, hcol⟩
  · intro e he d hd hed
    obtain ⟨_, _, _, _, _, _, he_eq⟩ := hedge e he
    obtain ⟨_, _, _, _, _, _, hd_eq⟩ := hedge d hd
    rw [he_eq, hd_eq]
    by_contra hgt
    have h1lt : 1 < (L e.1 e.2 ∩ L d.1 d.2).card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
    obtain ⟨hue, hud⟩ := Finset.mem_inter.mp hu
    obtain ⟨hve, hvd⟩ := Finset.mem_inter.mp hv
    obtain ⟨heXX, he_lt, _, he_bounds⟩ := Finset.mem_filter.mp he
    obtain ⟨hdXX, hd_lt, _, hd_bounds⟩ := Finset.mem_filter.mp hd
    obtain ⟨he1X, he2X⟩ := Finset.mem_product.mp heXX
    obtain ⟨hd1X, hd2X⟩ := Finset.mem_product.mp hdXX
    have hLe_eq : L e.1 e.2 = L d.1 d.2 := by
      have h1 : L u v = L e.1 e.2 := hL_eq (ne_of_lt he_lt) huv hue hve
      have h2 : L u v = L d.1 d.2 := hL_eq (ne_of_lt hd_lt) huv hud hvd
      exact h1.symm.trans h2
    have h1eq : e.1 = d.1 := by
      have he1d : e.1 ∈ L d.1 d.2 := hLe_eq ▸ hmem_L_left he1X
      have hd1e : d.1 ∈ L e.1 e.2 := hLe_eq.symm ▸ hmem_L_left hd1X
      exact le_antisymm (he_bounds _ hd1e).1 (hd_bounds _ he1d).1
    have h2eq : e.2 = d.2 := by
      have he2d : e.2 ∈ L d.1 d.2 := hLe_eq ▸ hmem_L_right he2X
      have hd2e : d.2 ∈ L e.1 e.2 := hLe_eq.symm ▸ hmem_L_right hd2X
      exact le_antisymm (hd_bounds _ he2d).2 (he_bounds _ hd2e).2
    exact hed (Prod.ext h1eq h2eq)
