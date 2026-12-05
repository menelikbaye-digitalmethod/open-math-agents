import OMAStatements.S_mo_162197

open Set OMA.S_mo_162197
open scoped BigOperators

private theorem scalarLevel {d : ℕ} (ℓ : Point d →ₗ[ℝ] ℝ) (c : ℝ) :
    ∃ H : AffineSubspace ℝ (Point d), ∀ x, x ∈ H ↔ ℓ x = c := by
  refine ⟨(affineSpan ℝ ({c} : Set ℝ)).comap ℓ.toAffineMap, ?_⟩
  intro x
  exact AffineSubspace.mem_affineSpan_singleton _ _

private theorem insert_independent {d : ℕ} (v : Point d) (B : Finset (Point d))
    (hB : AffineIndependent ℝ ((↑) : B → Point d))
    (hv : v ∉ affineSpan ℝ (B : Set (Point d))) :
    AffineIndependent ℝ (fun x : ↥(insert v B) => (x.val : Point d)) := by
  classical
  let S := insert v B
  let a : S := ⟨v, Finset.mem_insert_self _ _⟩
  let restrict (b : {b : S // b ≠ a}) : B := ⟨b.val.val, by
    rcases Finset.mem_insert.mp b.val.property with h | h
    · exact (b.property (Subtype.ext h)).elim
    · exact h⟩
  have hInj : Function.Injective restrict := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : B => z.val) he
  have hRest : AffineIndependent ℝ (fun b : {b : S // b ≠ a} => b.val.val) :=
    hB.comp_embedding ⟨restrict, hInj⟩
  apply hRest.affineIndependent_of_notMem_span
  have hSub : (((↑) : S → Point d) '' { x | x ≠ a }) ⊆ (B : Set (Point d)) := by
    rintro x ⟨b, hb, rfl⟩
    exact (restrict ⟨b,hb⟩).property
  exact fun h => hv (affineSpan_mono ℝ hSub h)

private theorem support_boundary {d : ℕ} (V : Finset (Point d)) (ℓ : Point d →ₗ[ℝ] ℝ)
    (c : ℝ) (hBound : ∀ u ∈ V, ℓ u ≤ c) (v : Point d) (hStrict : ℓ v < c)
    {x : Point d} (hx : x ∈ hull V) (hX : ℓ x = c) : x ∈ frontier (hull V) := by
  have hle : hull V ⊆ {y | ℓ y ≤ c} :=
    convexHull_min hBound (convex_halfSpace_le ℓ.isLinear c)
  rw [frontier, show closure (hull V) = hull V from (V.finite_toSet.isClosed_convexHull ℝ).closure_eq]
  refine ⟨hx, ?_⟩
  intro hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hi
  have hdiff : x - v ≠ 0 := sub_ne_zero.mpr (fun he => hStrict.ne (he ▸ hX))
  let t := r / (2 * ‖x - v‖)
  have ht : 0 < t := div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hdiff))
  let y := x + t • (x - v)
  have hy : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖x + t • (x - v) - x‖ < r
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    have he : r / (2 * ‖x - v‖) * ‖x - v‖ = r / 2 := by
      field_simp [norm_ne_zero_iff.mpr hdiff]
    rw [he]
    linarith
  have hyBound : ℓ y ≤ c := hle (interior_subset (hball hy))
  dsimp [y] at hyBound
  rw [map_add, map_smul, map_sub, hX, smul_eq_mul] at hyBound
  linarith [mul_pos ht (sub_pos.mpr hStrict)]

private theorem boundary_base {d : ℕ} (V S : Finset (Point d)) (h : conedCell V S) :
    hasBoundaryBase V S := by
  classical
  obtain ⟨v, B, ℓ, c, hv, hBV, hcard, hBI, rfl, hBound, hlevel, hStrict⟩ := h
  have hvB : v ∉ B := fun hb => hStrict.ne (hlevel v hb)
  have hBsubset : hull B ⊆ hull V := convexHull_mono hBV
  obtain ⟨H, hH⟩ := scalarLevel ℓ c
  have hAff : hull B ⊆ H := convexHull_min (fun x hx => (hH x).mpr (hlevel x hx)) H.convex
  have hSpan : affineSpan ℝ (B : Set (Point d)) ≤ H :=
    affineSpan_le.mpr (fun x hx => (hH x).mpr (hlevel x hx))
  have hOutside : v ∉ affineSpan ℝ (B : Set (Point d)) :=
    fun hx => hStrict.ne ((hH v).mp (hSpan hx))
  refine ⟨Finset.insert_subset_iff.mpr ⟨hv, hBV⟩, ?_, insert_independent v B hBI hOutside,
    B, Finset.subset_insert _ _, hcard, ?_⟩
  · rw [Finset.card_insert_of_notMem hvB, hcard]
  · intro x hx
    exact support_boundary V ℓ c hBound v hStrict (hBsubset hx) ((hH x).mp (hAff hx))

private theorem facet_mem {d : ℕ} {V : Finset (Point d)} {ℓ : Point d →ₗ[ℝ] ℝ}
    {c : ℝ} {x : Point d} : x ∈ facetPoints V ℓ c ↔ x ∈ V ∧ ℓ x = c := by
  classical
  simp [facetPoints]

private theorem convexHull_facet {d : ℕ} (V : Finset (Point d)) (ℓ : Point d →ₗ[ℝ] ℝ)
    (c : ℝ) (hℓ : ∀ y ∈ V, ℓ y ≤ c) {x : Point d} (hx : x ∈ hull V) (hxc : ℓ x = c) :
    x ∈ hull (facetPoints V ℓ c) := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := Finset.mem_convexHull'.mp hx
  have hsum_ℓ : ∑ y ∈ V, w y * ℓ y = c := calc
    _ = ℓ (∑ y ∈ V, w y • y) := by rw [map_sum]; simp
    _ = ℓ x := congrArg ℓ hwx
    _ = c := hxc
  have hsum : ∑ y ∈ V, w y * (c - ℓ y) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, hsum_ℓ, sub_self]
  have hz (y : Point d) (hy : y ∈ V) (hne : ℓ y ≠ c) : w y = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z hz => mul_nonneg (hw₀ z hz) (sub_nonneg.mpr (hℓ z hz)))).mp hsum y hy
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne.symm)
  apply Finset.mem_convexHull'.mpr
  refine ⟨w, fun y hy => hw₀ y (facet_mem.mp hy).1, ?_, ?_⟩
  · rw [← hw₁]
    simp only [facetPoints, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hc : ℓ y = c
    · simp [hc]
    · simp [hc, hz y hy hc]
  · rw [← hwx]
    simp only [facetPoints, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases hc : ℓ y = c
    · simp [hc]
    · simp [hc, hz y hy hc]

private theorem hull_full_independent {d : ℕ} (T : Finset (Point d))
    {x : Point d} (hx : x ∈ hull T) :
    ∃ B : Finset (Point d), B ⊆ T ∧ x ∈ hull B ∧
      AffineIndependent ℝ ((↑) : B → Point d) ∧
      B.card = Module.finrank ℝ (affineSpan ℝ (T : Set (Point d))).direction + 1 := by
  classical
  let S := Caratheodory.minCardFinsetOfMemConvexHull hx
  have hST : S ⊆ T := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hx
  have hSx : x ∈ hull S := Caratheodory.mem_minCardFinsetOfMemConvexHull hx
  have hSI := Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hx
  let A := T.powerset.filter (fun B => S ⊆ B ∧ AffineIndependent ℝ ((↑) : B → Point d))
  have hS : S ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hST, Finset.Subset.rfl, hSI⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image A Finset.card ⟨S, hS⟩
  obtain ⟨hBT, hSB, hBI⟩ := Finset.mem_filter.mp hB
  have hBT' := Finset.mem_powerset.mp hBT
  have hHull : (T : Set (Point d)) ⊆ (affineSpan ℝ (B : Set (Point d)) : Set (Point d)) := by
    intro p hpT
    by_contra hp
    have hpB : p ∉ B := fun h => hp (subset_affineSpan ℝ (B : Set (Point d)) h)
    have hpA : insert p B ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hpT,hBT'⟩),
        hSB.trans (Finset.subset_insert _ _), insert_independent p B hBI hp⟩
    have h := hmax _ hpA
    rw [Finset.card_insert_of_notMem hpB] at h
    omega
  have hSpan : affineSpan ℝ (B : Set (Point d)) = affineSpan ℝ (T : Set (Point d)) :=
    le_antisymm (affineSpan_mono ℝ hBT') (affineSpan_le.mpr hHull)
  have hBn : B.Nonempty := (Caratheodory.minCardFinsetOfMemConvexHull_nonempty hx).mono hSB
  letI : Nonempty B := hBn.to_subtype
  have hCard := hBI.finrank_vectorSpan_add_one
  have hRange : Set.range (fun p : B => (p : Point d)) = (B : Set (Point d)) := Subtype.range_coe
  rw [hRange, ← direction_affineSpan, hSpan, Fintype.card_coe] at hCard
  exact ⟨B, hBT', convexHull_mono hSB hSx, hBI, hCard.symm⟩

private theorem ray_to_facet {d m : ℕ} (V : Finset (Point d))
    (ℓ : Fin m → Point d →ₗ[ℝ] ℝ) (c : Fin m → ℝ)
    (hV : ∀ x, x ∈ hull V ↔ ∀ i, ℓ i x ≤ c i)
    {v p : Point d} (hv : v ∈ hull V) (hp : p ∈ hull V) (hpv : p ≠ v) :
    ∃ (i : Fin m) (t : ℝ), 1 ≤ t ∧ ℓ i v < c i ∧
      (v + t • (p - v)) ∈ hull V ∧ ℓ i (v + t • (p - v)) = c i := by
  classical
  let u := p - v
  have hu : u ≠ 0 := sub_ne_zero.mpr hpv
  have hvB := (hV v).mp hv
  have hpB := (hV p).mp hp
  let pos := Finset.univ.filter (fun i => 0 < ℓ i u)
  have hPos : pos.Nonempty := by
    by_contra hEmpty
    have hNonpos (i : Fin m) : ℓ i u ≤ 0 := le_of_not_gt fun hi =>
      hEmpty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hAll (s : ℝ) (hs : 0 ≤ s) : v + s • u ∈ hull V := by
      apply (hV _).mpr
      intro i
      rw [map_add, map_smul, smul_eq_mul]
      linarith [hvB i, mul_nonpos_of_nonneg_of_nonpos hs (hNonpos i)]
    obtain ⟨R, hR⟩ := (V.finite_toSet.isCompact_convexHull ℝ).isBounded.subset_closedBall (0 : Point d)
    let s := (|R| + ‖v‖ + 1) / ‖u‖
    have hs : 0 < s := by dsimp [s]; positivity
    have hsmul : ‖s • u‖ = |R| + ‖v‖ + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)
    have hBound : ‖v + s • u‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hAll s hs.le)
    have hTriangle : ‖s • u‖ ≤ ‖v + s • u‖ + ‖v‖ := by
      have h := norm_sub_le (v + s • u) v
      rwa [add_sub_cancel_left] at h
    linarith [le_abs_self R]
  let tMax (i : Fin m) := (c i - ℓ i v) / ℓ i u
  obtain ⟨i, hi, hMin⟩ := Finset.exists_min_image pos tMax hPos
  have hiPos := (Finset.mem_filter.mp hi).2
  have htOne : 1 ≤ tMax i := by
    apply (le_div_iff₀ hiPos).mpr
    have he : ℓ i u = ℓ i p - ℓ i v := LinearMap.map_sub _ _ _
    linarith [hpB i]
  have hDiffStrict : ℓ i v < c i := by
    have he : ℓ i u = ℓ i p - ℓ i v := LinearMap.map_sub _ _ _
    linarith [hpB i]
  refine ⟨i, tMax i, htOne, hDiffStrict, ?_, ?_⟩
  · apply (hV _).mpr
    intro j
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hj : 0 < ℓ j u
    · have h := (le_div_iff₀ hj).mp (hMin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))
      linarith
    · linarith [mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans htOne) (le_of_not_gt hj), hvB j]
  · rw [map_add, map_smul, smul_eq_mul]
    dsimp [tMax]
    rw [div_mul_cancel₀ _ hiPos.ne']
    ring

private theorem build_boundary_simplex {d m : ℕ} (V : Finset (Point d))
    (ℓ : Fin m → Point d →ₗ[ℝ] ℝ) (c : Fin m → ℝ) (hCard : 1 < V.card)
    (hF : facetPresentation V ℓ c) (p : Point d) (hp : p ∈ hull V) :
    ∃ S : Finset (Point d), p ∈ hull S ∧ hasBoundaryBase V S := by
  classical
  have hVertex : ∃ v ∈ V, p ≠ v := by
    by_contra hn
    have hSub : V ⊆ {p} := fun v hv => Finset.mem_singleton.mpr (not_not.mp (fun h => hn ⟨v,hv,h⟩)).symm
    have h := Finset.card_le_card hSub
    simp at h
    omega
  obtain ⟨v, hv, hpv⟩ := hVertex
  have hv' : v ∈ hull V := subset_convexHull ℝ (V : Set (Point d)) hv
  obtain ⟨i,t,ht,hStrict,hy,hLevel⟩ := ray_to_facet V ℓ c hF.1 hv' hp hpv
  let y := v + t • (p - v)
  have hBound (x : Point d) (hx : x ∈ V) : ℓ i x ≤ c i :=
    (hF.1 x).mp (subset_convexHull ℝ (V : Set (Point d)) hx) i
  have hyF : y ∈ hull (facetPoints V (ℓ i) (c i)) := convexHull_facet V (ℓ i) (c i) hBound hy hLevel
  obtain ⟨B,hBF,hyB,hBI,hBcard⟩ := hull_full_independent _ hyF
  have hBV : B ⊆ V := fun x hx => (facet_mem.mp (hBF hx)).1
  have hBL (x : Point d) (hx : x ∈ B) : ℓ i x = c i := (facet_mem.mp (hBF hx)).2
  let S := insert v B
  have hVS : v ∈ hull S := subset_convexHull ℝ (S : Set (Point d)) (Finset.mem_insert_self _ _)
  have hyS : y ∈ hull S := convexHull_mono (Finset.subset_insert v B) hyB
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hinv : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hConv := convex_convexHull ℝ (S : Set (Point d)) hVS hyS
    (sub_nonneg.mpr hinv) (inv_nonneg.mpr ht'.le) (show (1-t⁻¹)+t⁻¹=1 by ring)
  have he : (1 - t⁻¹) • v + t⁻¹ • y = p := by
    funext j
    dsimp [y]
    field_simp [ht'.ne']
    ring
  refine ⟨S, he ▸ hConv, boundary_base V S ?_⟩
  exact ⟨v,B,ℓ i,c i,hv,hBV,hBcard.trans (hF.2 i),hBI,rfl,hBound,hBL,hStrict⟩

private theorem prefix_min (n : Fin 7) : cubeVertex n.val ∈ prefixFace n.val ∧
    ∀ x ∈ prefixFace n.val, ∀ i, cubeVertex n.val i ≤ x i := by
  constructor
  · constructor
    · intro i
      unfold cubeVertex
      split_ifs <;> norm_num
    · intro i hi
      simp [cubeVertex, hi]
  · intro x hx i
    by_cases h : i.val < n.val
    · rw [show cubeVertex n.val i = 1 by simp [cubeVertex, h], hx.2 _ h]
    · simpa [cubeVertex, h] using (hx.1 i).1

private theorem prefix_step (i : Fin 6) :
    prefixFace i.succ.val = prefixFace i.val ∩ {x | x i = 1} ∧
      cubeVertex i.val ∉ prefixFace i.succ.val := by
  constructor
  · ext x
    constructor
    · intro h
      refine ⟨⟨h.1, fun j hj => h.2 j ?_⟩, h.2 i (by simp)⟩
      change j.val < i.val + 1
      omega
    · rintro ⟨h, hi⟩
      refine ⟨h.1, fun j hj => ?_⟩
      by_cases hj' : j.val < i.val
      · exact h.2 _ hj'
      · change j.val < i.val + 1 at hj
        have he : j = i := Fin.ext (by omega)
        simpa [he] using hi
  · intro h
    have he := h.2 i (by simp)
    simp [cubeVertex] at he

private def frozenDirection (n : ℕ) : Submodule ℝ (Point 6) where
  carrier := {u | ∀ i : Fin 6, i.val < n → u i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hu hv i hi := by simp [hu i hi, hv i hi]
  smul_mem' r u hu i hi := by simp [hu i hi]

private def freeCoordinates (n : ℕ) :
    frozenDirection n ≃ₗ[ℝ] ({i : Fin 6 // n ≤ i.val} → ℝ) where
  toFun u i := u.val i.val
  invFun u := ⟨fun i => if h : n ≤ i.val then u ⟨i,h⟩ else 0,
    fun i hi => dif_neg (not_le_of_gt hi)⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    by_cases h : n ≤ i.val
    · exact dif_pos h
    · exact (dif_neg h).trans (u.property i (lt_of_not_ge h)).symm
  right_inv u := by
    funext i
    exact dif_pos i.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem prefix_direction (n : Fin 7) :
    (affineSpan ℝ (prefixFace n.val)).direction = frozenDirection n.val := by
  let D := frozenDirection n.val
  let v := cubeVertex n.val
  have hv : v ∈ prefixFace n.val := (prefix_min n).1
  have hUpper : affineSpan ℝ (prefixFace n.val) ≤ AffineSubspace.mk' v D := by
    apply affineSpan_le.mpr
    intro x hx
    change x ∈ AffineSubspace.mk' v D
    rw [AffineSubspace.mem_mk']
    intro i hi
    change x i - v i = 0
    simp [v, cubeVertex, hi, hx.2 i hi]
  have hDimUpper : (affineSpan ℝ (prefixFace n.val)).direction ≤ D := by
    simpa [AffineSubspace.direction_mk'] using AffineSubspace.direction_le hUpper
  apply le_antisymm hDimUpper
  rw [direction_affineSpan]
  intro u hu
  let e (i : Fin 6) : Point 6 := Pi.single i 1
  have he (i : Fin 6) (hi : n.val ≤ i.val) : e i ∈ vectorSpan ℝ (prefixFace n.val) := by
    have hw : v + e i ∈ prefixFace n.val := by
      constructor
      · intro j
        by_cases h : i = j
        · subst j
          norm_num [v, e, cubeVertex, not_lt_of_ge hi]
        · have h' : j ≠ i := fun he => h he.symm
          simpa [e, Pi.single_eq_of_ne h'] using hv.1 j
      · intro j hj
        have h : i ≠ j := by intro heq; subst j; omega
        simpa [e, Pi.single_eq_of_ne h.symm] using hv.2 j hj
    have hh := vsub_mem_vectorSpan ℝ hw hv
    simpa [vsub_eq_sub, add_sub_cancel_left] using hh
  have hsum : (∑ i : Fin 6, u i • e i) = u := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hj
      simp [e, Pi.single_eq_of_ne hj.symm]
    · simp
  rw [← hsum]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : n.val ≤ i.val
  · exact Submodule.smul_mem _ _ (he i hi)
  · have hZero : u i = 0 := hu i (lt_of_not_ge hi)
    simp [hZero]

private theorem prefix_dimension (n : Fin 7) :
    Module.finrank ℝ (affineSpan ℝ (prefixFace n.val)).direction = 6 - n.val := by
  rw [prefix_direction, (freeCoordinates n.val).finrank_eq, Module.finrank_fintype_fun_eq_card]
  fin_cases n <;> decide

private theorem prefix_independent : AffineIndependent ℝ (fun n : Fin 7 => cubeVertex n.val) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hSum hcomb i
  simp only [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ w _ hSum (0 : Point 6),
    vsub_eq_sub, Finset.weightedVSubOfPoint_apply, sub_zero] at hcomb
  have h0 := congrFun hcomb (0 : Fin 6)
  have h1 := congrFun hcomb (1 : Fin 6)
  have h2 := congrFun hcomb (2 : Fin 6)
  have h3 := congrFun hcomb (3 : Fin 6)
  have h4 := congrFun hcomb (4 : Fin 6)
  have h5 := congrFun hcomb (5 : Fin 6)
  simp [Fin.sum_univ_succ, cubeVertex] at hSum h0 h1 h2 h3 h4 h5
  fin_cases i
  · change w 0 = 0
    linarith
  · change w 1 = 0
    linarith
  · change w 2 = 0
    linarith
  · change w 3 = 0
    linarith
  · change w 4 = 0
    linarith
  · change w 5 = 0
    linarith
  · change w 6 = 0
    linarith

private theorem triangle_independent : AffineIndependent ℝ middleTriangle := by
  let ev : Point 6 →ₗ[ℝ] ℝ := LinearMap.proj (5 : Fin 6)
  obtain ⟨H, hH⟩ := scalarLevel ev 0
  have hn : cubeVertex 0 ≠ cubeVertex 3 := by
    intro h
    have hc := congrFun h (0 : Fin 6)
    norm_num [cubeVertex] at hc
  change AffineIndependent ℝ ![cubeVertex 0, cubeVertex 3, cubeVertex 6]
  apply affineIndependent_of_ne_of_mem_of_mem_of_notMem (s := H) hn
  · exact (hH _).mpr (by norm_num [ev, cubeVertex])
  · exact (hH _).mpr (by norm_num [ev, cubeVertex])
  · intro h
    have h' := (hH _).mp h
    norm_num [ev, cubeVertex] at h'

private theorem triangle_in_cell : Set.range middleTriangle ⊆ prefixSimplex := by
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨6, rfl⟩

private theorem triangle_block_constant {x : Point 6} (hx : x ∈ convexHull ℝ (Set.range middleTriangle))
    (i j : Fin 6) (h : i.val < 3 ↔ j.val < 3) : x i = x j := by
  let a : Point 6 →ₗ[ℝ] ℝ := LinearMap.proj i
  let b : Point 6 →ₗ[ℝ] ℝ := LinearMap.proj j
  let L : AffineSubspace ℝ (Point 6) := (a - b).ker.toAffineSubspace
  have hAll : Set.range middleTriangle ⊆ L := by
    rintro _ ⟨k, rfl⟩
    change (middleTriangle k) i - (middleTriangle k) j = 0
    fin_cases k
    · simp [middleTriangle, cubeVertex]
    · simp [middleTriangle, cubeVertex, h]
    · simp [middleTriangle, cubeVertex, i.isLt, j.isLt]
  have hxL := convexHull_min hAll L.convex hx
  change x i - x j = 0 at hxL
  exact sub_eq_zero.mp hxL

private theorem cube_two_face {fixed : Finset (Fin 6)} (hCard : fixed.card = 4) (value : Fin 6 → Bool) :
    (convexHull ℝ (Set.range middleTriangle) ∩ cubeFace fixed value).Subsingleton := by
  let L : Finset (Fin 6) := Finset.univ.filter (fun i => i.val < 3)
  let H : Finset (Fin 6) := Finset.univ.filter (fun i => 3 ≤ i.val)
  have hL : L.card = 3 := by decide +revert
  have hH : H.card = 3 := by decide +revert
  obtain ⟨i, hi, hiL⟩ : ∃ i ∈ fixed, i.val < 3 := by
    by_contra hn
    have hsub : fixed ⊆ H := fun i hi => by
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_of_not_gt (fun h => hn ⟨i, hi, h⟩)
    have := Finset.card_le_card hsub
    omega
  obtain ⟨j, hj, hjH⟩ : ∃ j ∈ fixed, 3 ≤ j.val := by
    by_contra hn
    have hsub : fixed ⊆ L := fun i hi => by
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_not_ge (fun h => hn ⟨i, hi, h⟩)
    have := Finset.card_le_card hsub
    omega
  intro x hx y hy
  funext k
  by_cases hk : k.val < 3
  · have hb : k.val < 3 ↔ i.val < 3 := iff_of_true hk hiL
    rw [triangle_block_constant hx.1 k i hb, triangle_block_constant hy.1 k i hb,
      hx.2.2 i hi, hy.2.2 i hi]
  · have hb : k.val < 3 ↔ j.val < 3 := iff_of_false hk (not_lt.mpr hjH)
    rw [triangle_block_constant hx.1 k j hb, triangle_block_constant hy.1 k j hb,
      hx.2.2 j hj, hy.2.2 j hj]

theorem OMA.solution : type_of% @OMA.S_mo_162197.main := by
  refine ⟨?_, ?_, prefix_min, prefix_step, prefix_dimension, prefix_independent, triangle_independent, triangle_in_cell, ?_⟩
  · intro d V cells hConed hCover p hp
    obtain ⟨S, hSC, hpS⟩ := hCover p hp
    exact ⟨S, hSC, hpS, boundary_base V S (hConed S hSC)⟩
  · intro d m V ℓ c hCard hF p hp
    exact build_boundary_simplex V ℓ c hCard hF p hp
  · exact fun _ h value => cube_two_face h value
