import OMAStatements.S_mo_154101

open Set OMA.S_mo_154101
open scoped BigOperators

private theorem mem_signs {d m : ℕ} {a : Fin m → Point d} {b : Fin m → ℝ}
    {x : Point d} {j : Fin m} : j ∈ signs a b x ↔ 0 < offset a b x j := by simp [signs]

private theorem mem_feasible {d m : ℕ} {a : Fin m → Point d} {b : Fin m → ℝ}
    {S : Finset (Fin m)} : S ∈ feasibleSigns a b ↔ ∃ x ∈ regular a b, signs a b x = S := by
  classical
  simp [feasibleSigns]

private theorem same_signs_iff_component {d m : ℕ} (a : Fin m → Point d) (b : Fin m → ℝ)
    {x y : Point d} (hx : x ∈ regular a b) (hy : y ∈ regular a b) :
    signs a b x = signs a b y ↔
      connectedComponentIn (regular a b) x = connectedComponentIn (regular a b) y := by
  constructor
  · intro hsign
    let C : Set (Point d) := ⋂ j : Fin m, if j ∈ signs a b x then
      {z | b j < ∑ k, a j k * z k} else {z | (∑ k, a j k * z k) < b j}
    have hlin (j : Fin m) : IsLinearMap ℝ (fun z : Point d => ∑ k, a j k * z k) :=
      by
        constructor
        · intro u v
          simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        · intro r u
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    have hConv : Convex ℝ C := by
      apply convex_iInter
      intro j
      split_ifs
      · exact convex_halfSpace_gt (hlin j) (b j)
      · exact convex_halfSpace_lt (hlin j) (b j)
    have hMem (z : Point d) (hz : z ∈ regular a b) (hzS : signs a b z = signs a b x) : z ∈ C := by
      rw [show C = _ from rfl, mem_iInter]
      intro j
      by_cases hj : j ∈ signs a b x
      · exact (if_pos hj ▸ (show z ∈ {z | b j < ∑ k, a j k * z k} from
          sub_pos.mp (mem_signs.mp (hzS.symm ▸ hj))))
      · have hnot : ¬0 < offset a b z j := fun h => hj (hzS ▸ mem_signs.mpr h)
        have hlt : offset a b z j < 0 := lt_of_le_of_ne (le_of_not_gt hnot) (hz j)
        exact (if_neg hj ▸ (show z ∈ {z | (∑ k, a j k * z k) < b j} from sub_neg.mp hlt))
    have hSub : C ⊆ regular a b := by
      intro z hz j
      have h := mem_iInter.mp hz j
      by_cases hj : j ∈ signs a b x
      · rw [if_pos hj] at h
        exact (sub_pos.mpr h).ne'
      · rw [if_neg hj] at h
        exact (sub_neg.mpr h).ne
    exact connectedComponentIn_eq
      (hConv.isPreconnected.subset_connectedComponentIn (hMem x hx rfl) hSub (hMem y hy hsign.symm))
  · intro hcomp
    ext j
    have hC : IsPreconnected (connectedComponentIn (regular a b) x) := isPreconnected_connectedComponentIn
    have hxC : x ∈ connectedComponentIn (regular a b) x := mem_connectedComponentIn hx
    have hyC : y ∈ connectedComponentIn (regular a b) x := hcomp.symm ▸ mem_connectedComponentIn hy
    have hcont : Continuous fun z : Point d => offset a b z j := by
      unfold offset
      fun_prop
    have hIm := hC.image (fun z => offset a b z j) hcont.continuousOn
    have hNo : 0 ∉ (fun z => offset a b z j) '' connectedComponentIn (regular a b) x := by
      rintro ⟨z, hz, he⟩
      exact connectedComponentIn_subset (regular a b) x hz j he
    rw [mem_signs, mem_signs]
    constructor
    · intro hj
      by_contra hn
      exact hNo (hIm.Icc_subset (mem_image_of_mem _ hyC) (mem_image_of_mem _ hxC)
        ⟨le_of_not_gt hn, hj.le⟩)
    · intro hj
      by_contra hn
      exact hNo (hIm.Icc_subset (mem_image_of_mem _ hxC) (mem_image_of_mem _ hyC)
        ⟨le_of_not_gt hn, hj.le⟩)

private theorem regions_exact {d m : ℕ} (a : Fin m → Point d) (b : Fin m → ℝ) :
    (regions a b).Finite ∧ (regions a b).ncard = (feasibleSigns a b).card := by
  classical
  have hw (S : feasibleSigns a b) : ∃ x ∈ regular a b, signs a b x = S.val :=
    mem_feasible.mp S.property
  choose w hwReg hwSigns using hw
  let f : feasibleSigns a b → regions a b := fun S =>
    ⟨connectedComponentIn (regular a b) (w S), mem_image_of_mem _ (hwReg S)⟩
  have hf : Function.Injective f := by
    intro S T h
    have he := (same_signs_iff_component a b (hwReg S) (hwReg T)).mpr (congrArg Subtype.val h)
    exact Subtype.ext ((hwSigns S).symm.trans (he.trans (hwSigns T)))
  have hSur : Function.Surjective f := by
    intro C
    obtain ⟨x, hx, hc⟩ := C.property
    let S : feasibleSigns a b := ⟨signs a b x, mem_feasible.mpr ⟨x, hx, rfl⟩⟩
    refine ⟨S, Subtype.ext ?_⟩
    change connectedComponentIn (regular a b) (w S) = C.val
    exact ((same_signs_iff_component a b (hwReg S) hx).mp (hwSigns S)).trans hc
  letI : Finite (regions a b) := Finite.of_surjective f hSur
  refine ⟨Set.toFinite _, ?_⟩
  simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] using
    (Nat.card_congr (Equiv.ofBijective f ⟨hf, hSur⟩)).symm

private theorem shattered_card_le {d m : ℕ} (a : Fin m → Point d) (b : Fin m → ℝ)
    (s : Finset (Fin m)) (hs : (feasibleSigns a b).Shatters s) : s.card ≤ d := by
  classical
  by_contra hd
  have hDep : ¬LinearIndependent ℝ (fun j : s => a j) := by
    intro h
    apply hd
    simpa [Module.finrank_fintype_fun_eq_card] using h.fintype_card_le_finrank
  obtain ⟨w, hw, j₀, hw₀⟩ := Fintype.not_linearIndependent_iff.mp hDep
  let positive := s.filter (fun j => ∃ h : j ∈ s, 0 < w ⟨j, h⟩)
  let negative := s.filter (fun j => ∃ h : j ∈ s, w ⟨j, h⟩ < 0)
  obtain ⟨P, hP, hPos⟩ := hs (Finset.filter_subset _ _ : positive ⊆ s)
  obtain ⟨N, hN, hNeg⟩ := hs (Finset.filter_subset _ _ : negative ⊆ s)
  obtain ⟨x, hx, rfl⟩ := mem_feasible.mp hP
  obtain ⟨y, hy, rfl⟩ := mem_feasible.mp hN
  have hxPos (j : s) : 0 < offset a b x j ↔ 0 < w j := by
    calc
      _ ↔ (j : Fin m) ∈ s ∩ signs a b x := by simp [j.property, mem_signs]
      _ ↔ (j : Fin m) ∈ positive := by rw [hPos]
      _ ↔ _ := by simp [positive, j.property]
  have hyPos (j : s) : 0 < offset a b y j ↔ w j < 0 := by
    calc
      _ ↔ (j : Fin m) ∈ s ∩ signs a b y := by simp [j.property, mem_signs]
      _ ↔ (j : Fin m) ∈ negative := by rw [hNeg]
      _ ↔ _ := by simp [negative, j.property]
  have hxStrict (j : s) (h : w j ≠ 0) : 0 < w j * offset a b x j := by
    rcases lt_or_gt_of_ne h with h | h
    · have hNot : ¬0 < offset a b x j := fun h' => h.not_gt (hxPos j |>.mp h')
      exact mul_pos_of_neg_of_neg h (lt_of_le_of_ne (le_of_not_gt hNot) (hx j))
    · exact mul_pos h ((hxPos j).mpr h)
  have hX : 0 < ∑ j : s, w j * offset a b x j := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ _, hxStrict j₀ hw₀⟩
    by_cases h : w j = 0
    · simp [h]
    · exact (hxStrict j h).le
  have hY : (∑ j : s, w j * offset a b y j) ≤ 0 := by
    refine Finset.sum_nonpos (fun j _ => ?_)
    by_cases h : w j < 0
    · exact mul_nonpos_of_nonpos_of_nonneg h.le ((hyPos j).mpr h).le
    · have hoff : offset a b y j ≤ 0 := le_of_not_gt fun h' => h ((hyPos j).mp h')
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt h) hoff
  have hStable (z : Point d) : (∑ j : s, w j * offset a b z j) = -(∑ j : s, w j * b j) := by
    have hZero : (∑ j : s, w j * ∑ k, a j k * z k) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        (∑ k, ∑ j : s, w j * (a j k * z k)) = ∑ k, (∑ j : s, w j * a j k) * z k := by
          simp_rw [Finset.sum_mul, mul_assoc]
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          have hk : (∑ j : s, w j * a j k) = 0 := by
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw k
          rw [hk, zero_mul]
    simp only [offset, mul_sub, Finset.sum_sub_distrib, hZero, zero_sub]
  rw [hStable x] at hX
  rw [hStable y] at hY
  exact hX.not_ge hY

private theorem regions_bound {d m : ℕ} (a : Fin m → Point d) (b : Fin m → ℝ) :
    (feasibleSigns a b).card ≤ ∑ k ∈ Finset.range (d + 1), Nat.choose m k := by
  classical
  let U := (Finset.range (d + 1)).biUnion fun k => (Finset.univ : Finset (Fin m)).powersetCard k
  have hsub : (feasibleSigns a b).shatterer ⊆ U := by
    intro s hs
    have h := shattered_card_le a b s (Finset.mem_shatterer.mp hs)
    exact Finset.mem_biUnion.mpr ⟨s.card, Finset.mem_range.mpr (Nat.lt_succ_of_le h),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  exact (Finset.card_le_card_shatterer _).trans ((Finset.card_le_card hsub).trans (by
    simpa [U, Finset.card_powersetCard] using
      (Finset.card_biUnion_le (s := Finset.range (d + 1))
        (t := fun k => (Finset.univ : Finset (Fin m)).powersetCard k))))

private theorem induced_count {d : ℕ} (X : Finset (Point d)) :
    (inducedHyperplanes X).Finite ∧ (inducedHyperplanes X).ncard ≤ Nat.choose X.card d := by
  classical
  let family := (X.powersetCard d).image
    (fun T : Finset (Point d) => affineSpan ℝ (T : Set (Point d)))
  have hsub : inducedHyperplanes X ⊆ (family : Set (AffineSubspace ℝ (Point d))) := by
    intro H hH
    obtain ⟨Y, hYX, hYN, hY, hDim⟩ := hH
    obtain ⟨s, hs, hspan, hind⟩ := exists_affineIndependent ℝ (Point d) (Y : Set (Point d))
    have hsFin : s.Finite := Y.finite_toSet.subset hs
    let T := hsFin.toFinset
    have hT : (T : Set (Point d)) = s := hsFin.coe_toFinset
    have hSpan : affineSpan ℝ s = H := hspan.trans hY
    have hsN : s.Nonempty := by
      by_contra hn
      have hempty : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      obtain ⟨p, hp⟩ := hYN
      have h := subset_affineSpan ℝ (Y : Set (Point d)) hp
      rw [← hspan, hempty] at h
      simpa using h
    letI : Nonempty s := hsN.to_subtype
    letI : Fintype s := hsFin.fintype
    have hcard := hind.finrank_vectorSpan_add_one
    have hRange : Set.range (fun p : s => (p : Point d)) = s := Subtype.range_coe
    rw [hRange, ← direction_affineSpan, hSpan] at hcard
    have hCount : T.card = d := hsFin.card_toFinset.trans (hcard.symm.trans hDim)
    have hTX : T ⊆ X := by
      intro x hx
      exact hYX (hs (show x ∈ s by simpa [← hT] using hx))
    exact Finset.mem_image.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hTX, hCount⟩,
      (congrArg (affineSpan ℝ) hT).trans hSpan⟩
  refine ⟨family.finite_toSet.subset hsub, ?_⟩
  calc
    (inducedHyperplanes X).ncard ≤ (family : Set (AffineSubspace ℝ (Point d))).ncard :=
      Set.ncard_le_ncard hsub family.finite_toSet
    _ = family.card := Set.ncard_coe_finset _
    _ ≤ Nat.choose X.card d := by simpa [family] using
      (Finset.card_image_le (s := X.powersetCard d)
        (f := fun T => affineSpan ℝ (T : Set (Point d))))

theorem OMA.solution : type_of% @OMA.S_mo_154101.main := by
  refine ⟨?_, fun _ X => induced_count X⟩
  intro d m a b
  exact ⟨(regions_exact a b).1, (regions_exact a b).2, regions_bound a b⟩
