import OMAStatements.S_mo_375078

open OMA.S_mo_375078
open scoped Matrix Topology Pointwise

private noncomputable abbrev ℍ := Quaternion ℝ

/-! ### Module 1: Topology and path-connectedness of `Sp(n)` and `Sp(n, 1)` -/

private lemma quat_real_comm (r : ℝ) (q : ℍ) : (r : ℍ) * q = q * (r : ℍ) := by
  simpa [Quaternion.algebraMap_def] using Algebra.commutes r q

private lemma quat_mul_star_self_re (q : ℍ) : (q * star q).re = ‖q‖ ^ 2 := by
  rw [← Quaternion.inner_def, Quaternion.inner_self, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma quat_star_mul_self_re (q : ℍ) : (star q * q).re = ‖q‖ ^ 2 := by
  simpa [Quaternion.norm_star] using quat_mul_star_self_re (star q)

private lemma quat_star_mul_self (q : ℍ) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ) := by
  rw [Quaternion.star_mul_eq_coe, quat_star_mul_self_re]

private lemma quat_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ)) f s

private lemma sp_left_inv_right_inv {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℍ)
    (h : B * A = 1) : A * B = 1 := by
  have hinj : Function.Injective (LinearMap.mulLeft ℝ A) := by
    intro X Y hXY
    have := congrArg (fun M => B * M) hXY
    simpa [LinearMap.mulLeft_apply, ← Matrix.mul_assoc, h] using this
  obtain ⟨C, hC⟩ := LinearMap.injective_iff_surjective.mp hinj 1
  rw [LinearMap.mulLeft_apply] at hC
  have hBC : B = C := by
    calc B = B * (A * C) := by rw [hC, Matrix.mul_one]
      _ = (B * A) * C := by simp [Matrix.mul_assoc]
      _ = C := by simp [h]
  exact hBC ▸ hC

private lemma j_mul_j (n : ℕ) : J n * J n = 1 := by
  simp only [J, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases hi : i.val < n <;> simp [hi]

private lemma sp_mul_j_mul_conjTranspose {n : ℕ} (A : Sp n) :
    A.1 * J n * A.1ᴴ = J n := by
  have hleft : (J n * A.1ᴴ * J n) * A.1 = 1 := by
    calc (J n * A.1ᴴ * J n) * A.1
        = J n * (A.1ᴴ * J n * A.1) := by simp [Matrix.mul_assoc]
      _ = J n * J n := by rw [A.2]
      _ = 1 := j_mul_j n
  have hright := sp_left_inv_right_inv A.1 (J n * A.1ᴴ * J n) hleft
  calc A.1 * J n * A.1ᴴ
      = (A.1 * (J n * A.1ᴴ * J n)) * J n := by simp [Matrix.mul_assoc, j_mul_j n]
    _ = J n := by rw [hright, Matrix.one_mul]

private instance (n : ℕ) : IsTopologicalGroup (Sp n) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val.matrix_conjTranspose).mul continuous_const) _

private instance (n : ℕ) : T2Space (Sp n) :=
  inferInstanceAs (T2Space {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ // Aᴴ * J n * A = J n})

private instance : LocallyCompactSpace ℍ :=
  Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.toHomeomorph.isClosedEmbedding.locallyCompactSpace

private instance (n : ℕ) : LocallyCompactSpace (Sp n) := by
  let _ : LocallyCompactSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) :=
    inferInstanceAs (LocallyCompactSpace (Fin (n + 1) → Fin (n + 1) → ℍ))
  have hclosed : IsClosed {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ | Aᴴ * J n * A = J n} :=
    isClosed_eq ((continuous_id.matrix_conjTranspose.mul continuous_const).mul continuous_id)
      continuous_const
  exact hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace

private lemma sphere_quat_joined (u : ℍ) (hu : ‖u‖ = 1) :
    JoinedIn (Metric.sphere (0 : ℍ) 1) 1 u := by
  have hrank : 1 < Module.rank ℝ ℍ := by
    have hr := Quaternion.linearIsometryEquivTuple.toLinearEquiv.rank_eq
    have h4 : Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    rw [hr, h4]
    norm_num
  have hpc : IsPathConnected (Metric.sphere (0 : ℍ) 1) :=
    isPathConnected_sphere hrank 0 zero_le_one
  exact hpc.joinedIn 1 (by simp) u (by simpa [Metric.mem_sphere, dist_zero_right] using hu)

private abbrev SpCompact (m : ℕ) : Type :=
  {U : Matrix (Fin m) (Fin m) ℍ // Uᴴ * U = 1}

private noncomputable instance (m : ℕ) : Group (SpCompact m) where
  mul U V := ⟨U.1 * V.1, by
    calc (U.1 * V.1)ᴴ * (U.1 * V.1)
        = V.1ᴴ * (U.1ᴴ * U.1) * V.1 := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = V.1ᴴ * V.1 := by rw [U.2, Matrix.mul_one]
      _ = 1 := V.2⟩
  one := ⟨1, by simp⟩
  inv U := ⟨U.1ᴴ, by
    simpa [Matrix.conjTranspose_conjTranspose] using sp_left_inv_right_inv U.1 U.1ᴴ U.2⟩
  mul_assoc U V W := Subtype.ext (Matrix.mul_assoc U.1 V.1 W.1)
  one_mul U := Subtype.ext (Matrix.one_mul U.1)
  mul_one U := Subtype.ext (Matrix.mul_one U.1)
  inv_mul_cancel U := Subtype.ext U.2

private instance (m : ℕ) : IsTopologicalGroup (SpCompact m) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk continuous_subtype_val.matrix_conjTranspose _

private lemma spCompact_mul_conjTranspose {m : ℕ} (U : SpCompact m) : U.1 * U.1ᴴ = 1 :=
  sp_left_inv_right_inv U.1 U.1ᴴ U.2

private lemma joined_mul_group {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {a b : G} (ha : Joined 1 a) (hb : Joined 1 b) : Joined 1 (a * b) := by
  obtain ⟨pa⟩ := ha
  obtain ⟨pb⟩ := hb
  exact ⟨{
    toFun := fun t => pa t * pb t
    continuous_toFun := pa.continuous.mul pb.continuous
    source' := by simp
    target' := by simp }⟩

private lemma joined_inv_group {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {a : G} (ha : Joined 1 a) : Joined 1 a⁻¹ := by
  obtain ⟨pa⟩ := ha
  exact ⟨{
    toFun := fun t => (pa t)⁻¹
    continuous_toFun := pa.continuous.inv
    source' := by simp
    target' := by simp }⟩

private noncomputable def realToQuatMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℍ :=
  M.map (algebraMap ℝ ℍ)

private lemma realToQuatMat_conjTranspose {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (realToQuatMat M)ᴴ = realToQuatMat Mᵀ := by
  apply Matrix.ext
  intro i j
  simp [realToQuatMat, Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma realToQuatMat_mul {m : ℕ} (M N : Matrix (Fin m) (Fin m) ℝ) :
    realToQuatMat M * realToQuatMat N = realToQuatMat (M * N) := by
  apply Matrix.ext
  intro i j
  simp only [realToQuatMat, Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum]

private lemma realToQuatMat_one (m : ℕ) : realToQuatMat (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j <;> simp [realToQuatMat, Matrix.one_apply, hij]

private noncomputable def diagUnitMat {m : ℕ} (p : Fin m) (u : ℍ) : Matrix (Fin m) (Fin m) ℍ :=
  Matrix.diagonal fun k => if k = p then u else 1

private noncomputable def diagUnit {m : ℕ} (p : Fin m) (u : ℍ) (hu : ‖u‖ = 1) :
    SpCompact m :=
  ⟨diagUnitMat p u, by
    simp only [diagUnitMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext k
    by_cases hk : k = p
    · subst hk
      simp [quat_star_mul_self, hu]
    · simp [hk]⟩

private lemma diagUnit_joined {m : ℕ} (p : Fin m) (u : ℍ) (hu : ‖u‖ = 1) :
    Joined (1 : SpCompact m) (diagUnit p u hu) := by
  obtain ⟨γ, hγ⟩ := sphere_quat_joined u hu
  refine ⟨{
    toFun := fun t => diagUnit p (γ t) (by simpa [Metric.mem_sphere, dist_zero_right] using hγ t)
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      change Continuous (fun t : Set.Icc (0 : ℝ) 1 => fun i j : Fin m => diagUnitMat p (γ t) i j)
      rw [continuous_pi_iff]
      intro i
      rw [continuous_pi_iff]
      intro j
      simp only [diagUnitMat, Matrix.diagonal_apply]
      split_ifs
      · exact γ.continuous
      · exact continuous_const
      · exact continuous_const
    source' := Subtype.ext <| by
      change diagUnitMat p (γ 0) = (1 : Matrix (Fin m) (Fin m) ℍ)
      rw [γ.source]
      apply Matrix.ext
      intro i j
      by_cases hij : i = j
      · subst hij
        by_cases hip : i = p <;> simp [diagUnitMat, hip]
      · simp [diagUnitMat, hij]
    target' := Subtype.ext <| Matrix.ext fun i j => by
      simp [diagUnit, diagUnitMat] }⟩

private lemma diagUnit_mulVec_apply {m : ℕ} (p : Fin m) (u : ℍ) (v : Fin m → ℍ) (k : Fin m) :
    (diagUnitMat p u *ᵥ v) k = if k = p then u * v p else v k := by
  simp only [diagUnitMat, Matrix.mulVec_diagonal]
  split_ifs with h
  · rw [h]
  · rw [one_mul]

private noncomputable def givensReal {m : ℕ} (p q : Fin m) (θ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r s =>
    if r = p ∧ s = p then Real.cos θ
    else if r = p ∧ s = q then -Real.sin θ
    else if r = q ∧ s = p then Real.sin θ
    else if r = q ∧ s = q then Real.cos θ
    else if r = s then 1
    else 0

private lemma givensReal_transpose {m : ℕ} (p q : Fin m) (hpq : p ≠ q) (θ : ℝ) :
    (givensReal p q θ)ᵀ = givensReal p q (-θ) := by
  apply Matrix.ext
  intro r s
  simp only [Matrix.transpose_apply, givensReal, Matrix.of_apply, Real.cos_neg, Real.sin_neg,
    neg_neg]
  by_cases hrp : r = p
  · by_cases hsp : s = p
    · rw [hrp, hsp]
      simp
    · by_cases hsq : s = q
      · rw [hrp, hsq]; simp [hpq, hpq.symm]
      · rw [hrp]; simp [hsp, hsq, Ne.symm hsp]
  · by_cases hrq : r = q
    · by_cases hsp : s = p
      · rw [hrq, hsp]; simp [hpq, hpq.symm]
      · by_cases hsq : s = q
        · rw [hrq, hsq]
          simp [hpq.symm]
        · rw [hrq]; simp [hsp, hsq, Ne.symm hsq]
    · by_cases hsp : s = p
      · rw [hsp]; simp [hrp, hrq, Ne.symm hrp]
      · by_cases hsq : s = q
        · rw [hsq]; simp [hrp, hrq, Ne.symm hrq]
        · by_cases hrs : r = s
          · rw [hrs]
            simp [hsp, hsq]
          · simp [hrp, hrq, hsp, hsq, hrs, Ne.symm hrs]

private lemma givensReal_zero {m : ℕ} (p q : Fin m) (hpq : p ≠ q) :
    givensReal p q 0 = 1 := by
  apply Matrix.ext
  intro r s
  simp only [givensReal, Matrix.of_apply, Matrix.one_apply, Real.cos_zero, Real.sin_zero, neg_zero]
  by_cases hrp : r = p <;> by_cases hrq : r = q <;>
    by_cases hsp : s = p <;> by_cases hsq : s = q <;>
    simp [hrp, hrq, hsp, hsq, hpq, hpq.symm]

private lemma givensReal_mulVec {m : ℕ} (p q : Fin m) (hpq : p ≠ q) (θ : ℝ) (v : Fin m → ℝ) :
    (givensReal p q θ *ᵥ v) p = Real.cos θ * v p - Real.sin θ * v q ∧
    (givensReal p q θ *ᵥ v) q = Real.sin θ * v p + Real.cos θ * v q ∧
    ∀ r : Fin m, r ≠ p → r ≠ q → (givensReal p q θ *ᵥ v) r = v r := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, givensReal, Matrix.of_apply]
    rw [Finset.sum_eq_add p q hpq]
    · simp [hpq.symm, sub_eq_add_neg]
    · rintro k _ ⟨hkp, hkq⟩; simp [hkp, hkq, Ne.symm hkp]
    · intro h; exact absurd (Finset.mem_univ p) h
    · intro h; exact absurd (Finset.mem_univ q) h
  · simp only [Matrix.mulVec, dotProduct, givensReal, Matrix.of_apply]
    rw [Finset.sum_eq_add p q hpq]
    · simp [hpq, hpq.symm]
    · rintro k _ ⟨hkp, hkq⟩; simp [hkp, hkq, Ne.symm hkq]
    · intro h; exact absurd (Finset.mem_univ p) h
    · intro h; exact absurd (Finset.mem_univ q) h
  · intro r hrp hrq
    simp only [Matrix.mulVec, dotProduct, givensReal, Matrix.of_apply]
    rw [Finset.sum_eq_single r]
    · simp [hrp, hrq]
    · intro k _ hkr
      simp [Ne.symm hkr, hrp, hrq]
    · intro h
      exact absurd (Finset.mem_univ r) h

private lemma givensReal_mul {m : ℕ} (p q : Fin m) (hpq : p ≠ q) (θ₁ θ₂ : ℝ) :
    givensReal p q θ₁ * givensReal p q θ₂ = givensReal p q (θ₁ + θ₂) := by
  apply Matrix.ext
  intro r s
  have hcol : (givensReal p q θ₁ * givensReal p q θ₂) r s =
      (givensReal p q θ₁ *ᵥ (givensReal p q θ₂ *ᵥ Pi.single s 1)) r := by
    rw [Matrix.mulVec_mulVec]
    simp [Matrix.mulVec_single]
  rw [hcol]
  obtain ⟨hp1, hq1, hr1⟩ := givensReal_mulVec p q hpq θ₁ (givensReal p q θ₂ *ᵥ Pi.single s 1)
  obtain ⟨hp2, hq2, hr2⟩ := givensReal_mulVec p q hpq θ₂ (Pi.single s (1 : ℝ))
  by_cases hrp : r = p
  · rw [hrp, hp1, hp2, hq2]
    simp only [givensReal, Matrix.of_apply, Real.cos_add, Real.sin_add]
    by_cases hsp : s = p
    · rw [hsp]; simp [hpq.symm]; try ring
    · by_cases hsq : s = q
      · rw [hsq]; simp [hpq.symm]; try ring
      · simp [hsp, hsq, Ne.symm hsp]
  · by_cases hrq : r = q
    · rw [hrq, hq1, hp2, hq2]
      simp only [givensReal, Matrix.of_apply, Real.cos_add, Real.sin_add]
      by_cases hsp : s = p
      · rw [hsp]; simp [hpq.symm]; try ring
      · by_cases hsq : s = q
        · rw [hsq]; simp [hpq, hpq.symm]; try ring
        · simp [hsp, hsq, Ne.symm hsq]
    · rw [hr1 r hrp hrq, hr2 r hrp hrq]
      simp only [givensReal, Matrix.of_apply]
      by_cases hrs : r = s
      · subst hrs; simp [hrp, hrq]
      · simp [hrp, hrq, hrs]

private noncomputable def givensMat {m : ℕ} (p q : Fin m) (θ : ℝ) : Matrix (Fin m) (Fin m) ℍ :=
  realToQuatMat (givensReal p q θ)

private noncomputable def givens {m : ℕ} (p q : Fin m) (hpq : p ≠ q) (θ : ℝ) : SpCompact m :=
  ⟨givensMat p q θ, by
    rw [givensMat, realToQuatMat_conjTranspose, realToQuatMat_mul, givensReal_transpose p q hpq,
      givensReal_mul p q hpq, neg_add_cancel, givensReal_zero p q hpq, realToQuatMat_one]⟩

private lemma givens_joined {m : ℕ} (p q : Fin m) (hpq : p ≠ q) (θ : ℝ) :
    Joined (1 : SpCompact m) (givens p q hpq θ) := by
  refine ⟨{
    toFun := fun t => givens p q hpq ((t : ℝ) * θ)
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.matrix_map ?_ Quaternion.continuous_coe
      change Continuous (fun t : Set.Icc (0 : ℝ) 1 => fun r s : Fin m => givensReal p q ((t : ℝ) * θ) r s)
      rw [continuous_pi_iff]
      intro r
      rw [continuous_pi_iff]
      intro s
      simp only [givensReal, Matrix.of_apply]
      split_ifs <;> fun_prop
    source' := Subtype.ext <| by
      change givensMat p q ((0 : ℝ) * θ) = 1
      rw [zero_mul, givensMat, givensReal_zero p q hpq, realToQuatMat_one]
    target' := Subtype.ext <| by simp [givens] }⟩

private lemma givens_mulVec {m : ℕ} (p q : Fin m) (hpq : p ≠ q) (θ : ℝ) (v : Fin m → ℍ) :
    (givensMat p q θ *ᵥ v) p = (Real.cos θ : ℍ) * v p - (Real.sin θ : ℍ) * v q ∧
    (givensMat p q θ *ᵥ v) q = (Real.sin θ : ℍ) * v p + (Real.cos θ : ℍ) * v q ∧
    ∀ r : Fin m, r ≠ p → r ≠ q → (givensMat p q θ *ᵥ v) r = v r := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, givensMat, realToQuatMat, Matrix.map_apply,
      givensReal, Matrix.of_apply]
    rw [Finset.sum_eq_add p q hpq]
    · simp [hpq.symm, sub_eq_add_neg, Quaternion.algebraMap_def]
    · rintro k _ ⟨hkp, hkq⟩; simp [hkp, hkq, Ne.symm hkp]
    · intro h; exact absurd (Finset.mem_univ p) h
    · intro h; exact absurd (Finset.mem_univ q) h
  · simp only [Matrix.mulVec, dotProduct, givensMat, realToQuatMat, Matrix.map_apply,
      givensReal, Matrix.of_apply]
    rw [Finset.sum_eq_add p q hpq]
    · simp [hpq, hpq.symm, Quaternion.algebraMap_def]
    · rintro k _ ⟨hkp, hkq⟩; simp [hkp, hkq, Ne.symm hkq]
    · intro h; exact absurd (Finset.mem_univ p) h
    · intro h; exact absurd (Finset.mem_univ q) h
  · intro r hrp hrq
    simp only [Matrix.mulVec, dotProduct, givensMat, realToQuatMat, Matrix.map_apply,
      givensReal, Matrix.of_apply]
    rw [Finset.sum_eq_single r]
    · simp [hrp, hrq]
    · intro k _ hkr
      simp [Ne.symm hkr, hrp, hrq]
    · intro h
      exact absurd (Finset.mem_univ r) h

private lemma zero_coord_step {k : ℕ} (p : Fin (k + 1)) (hp : p ≠ Fin.last k)
    (v : Fin (k + 1) → ℍ) :
    ∃ G : SpCompact (k + 1), Joined 1 G ∧
      (G.1 *ᵥ v) p = 0 ∧
      ∀ r : Fin (k + 1), r ≠ p → r ≠ Fin.last k → (G.1 *ᵥ v) r = v r := by
  let q := Fin.last k
  by_cases ha : v p = 0
  · refine ⟨1, Joined.refl 1, ?_, fun r _ _ => by
      change ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ) *ᵥ v) r = v r
      simp⟩
    change ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℍ) *ᵥ v) p = 0
    simp [ha]
  · by_cases hb : v q = 0
    · refine ⟨givens p q hp (Real.pi / 2), givens_joined p q hp (Real.pi / 2), ?_⟩
      obtain ⟨hpv, _, hrv⟩ := givens_mulVec p q hp (Real.pi / 2) v
      refine ⟨?_, hrv⟩
      change (givensMat p q (Real.pi / 2) *ᵥ v) p = 0
      rw [hpv, Real.cos_pi_div_two, Real.sin_pi_div_two, hb]
      simp
    · have hna : 0 < ‖v p‖ := norm_pos_iff.mpr ha
      have hnb : 0 < ‖v q‖ := norm_pos_iff.mpr hb
      let u : ℍ := (v q / (‖v q‖ : ℍ)) * (v p / (‖v p‖ : ℍ))⁻¹
      have hu : ‖u‖ = 1 := by
        simp only [u, norm_mul, norm_inv, norm_div, Quaternion.norm_coe, Real.norm_of_nonneg hna.le,
          Real.norm_of_nonneg hnb.le]
        rw [div_self hnb.ne', div_self hna.ne']
        norm_num
      let D := diagUnit p u hu
      let θ := Real.arctan (‖v p‖ / ‖v q‖)
      let R := givens p q hp θ
      refine ⟨R * D, joined_mul_group (givens_joined p q hp θ) (diagUnit_joined p u hu), ?_, ?_⟩
      · change ((R.1 * D.1) *ᵥ v) p = 0
        rw [← Matrix.mulVec_mulVec]
        obtain ⟨hpv, _, _⟩ := givens_mulVec p q hp θ (D.1 *ᵥ v)
        change (givensMat p q θ *ᵥ (D.1 *ᵥ v)) p = 0
        rw [hpv]
        change (Real.cos θ : ℍ) * (diagUnitMat p u *ᵥ v) p -
          (Real.sin θ : ℍ) * (diagUnitMat p u *ᵥ v) q = 0
        rw [diagUnit_mulVec_apply p u v p, diagUnit_mulVec_apply p u v q, if_pos rfl, if_neg hp.symm]
        have huva : u * v p = v q * ((‖v p‖ / ‖v q‖ : ℝ) : ℍ) := by
          have hpa : (v p / (‖v p‖ : ℍ))⁻¹ * v p = (‖v p‖ : ℍ) := by
            rw [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel₀ ha, mul_one]
          calc u * v p
              = (v q / (‖v q‖ : ℍ)) * ((v p / (‖v p‖ : ℍ))⁻¹ * v p) := by
                  simp only [u, mul_assoc]
            _ = (v q / (‖v q‖ : ℍ)) * (‖v p‖ : ℍ) := by rw [hpa]
            _ = v q * ((‖v p‖ / ‖v q‖ : ℝ) : ℍ) := by
                  rw [div_eq_mul_inv, mul_assoc]
                  congr 1
                  rw [← Quaternion.coe_inv, ← Quaternion.coe_mul, mul_comm, ← div_eq_mul_inv]
        rw [huva]
        have hcos : Real.cos θ = 1 / √(1 + (‖v p‖ / ‖v q‖) ^ 2) := Real.cos_arctan _
        have hsin : Real.sin θ = (‖v p‖ / ‖v q‖) / √(1 + (‖v p‖ / ‖v q‖) ^ 2) := Real.sin_arctan _
        have hzero : Real.cos θ * (‖v p‖ / ‖v q‖) - Real.sin θ = 0 := by
          rw [hcos, hsin]
          ring
        calc (Real.cos θ : ℍ) * (v q * ((‖v p‖ / ‖v q‖ : ℝ) : ℍ)) - (Real.sin θ : ℍ) * v q
            = v q * ((Real.cos θ * (‖v p‖ / ‖v q‖) - Real.sin θ : ℝ) : ℍ) := by
                rw [← mul_assoc, quat_real_comm (Real.cos θ) (v q), mul_assoc,
                  quat_real_comm (Real.sin θ) (v q), ← mul_sub]
                congr 1
                push_cast
                ring
          _ = 0 := by rw [hzero]; simp
      · intro r hrp hrq
        change ((R.1 * D.1) *ᵥ v) r = v r
        rw [← Matrix.mulVec_mulVec]
        obtain ⟨_, _, hrv⟩ := givens_mulVec p q hp θ (D.1 *ᵥ v)
        change (givensMat p q θ *ᵥ (D.1 *ᵥ v)) r = v r
        rw [hrv r hrp hrq]
        change (diagUnitMat p u *ᵥ v) r = v r
        rw [diagUnit_mulVec_apply, if_neg hrp]

private lemma zero_prefix_coords (k : ℕ) :
    ∀ (m : ℕ), m ≤ k → ∀ (v : Fin (k + 1) → ℍ),
      ∃ G : SpCompact (k + 1), Joined 1 G ∧
        ∀ i : Fin (k + 1), i.val < m → (G.1 *ᵥ v) i = 0 := by
  intro m
  induction m with
  | zero =>
    intro _ v
    exact ⟨1, Joined.refl 1, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm v
    obtain ⟨G₁, hG₁, hv₁⟩ := ih (Nat.le_of_succ_le hm) v
    let p : Fin (k + 1) := ⟨m, Nat.lt_succ_of_lt hm⟩
    have hp : p ≠ Fin.last k := by
      intro heq
      have : m = k := congrArg Fin.val heq
      omega
    obtain ⟨G₂, hG₂, hp₂, hr₂⟩ := zero_coord_step p hp (G₁.1 *ᵥ v)
    refine ⟨G₂ * G₁, joined_mul_group hG₂ hG₁, fun i hi => ?_⟩
    change ((G₂.1 * G₁.1) *ᵥ v) i = 0
    rw [← Matrix.mulVec_mulVec]
    by_cases him : i.val = m
    · have hip : i = p := Fin.ext him
      rw [hip]
      exact hp₂
    · have hilt : i.val < m := by omega
      have hip : i ≠ p := fun heq => him (congrArg Fin.val heq)
      have hiq : i ≠ Fin.last k := fun heq => by
        have : i.val = k := congrArg Fin.val heq
        omega
      rw [hr₂ i hip hiq]
      exact hv₁ i hilt

private lemma spCompact_col_reduction (k : ℕ) (v : Fin (k + 1) → ℍ)
    (hv : ∑ i : Fin (k + 1), ‖v i‖ ^ 2 = 1) :
    ∃ U : SpCompact (k + 1), Joined 1 U ∧
      U.1 *ᵥ v = fun i => if i = Fin.last k then 1 else 0 := by
  obtain ⟨G, hG, hzeros⟩ := zero_prefix_coords k k le_rfl v
  let w := G.1 *ᵥ v
  have hwnorm : ∑ i : Fin (k + 1), ‖w i‖ ^ 2 = 1 := by
    have h1 : (∑ i : Fin (k + 1), star (w i) * w i) = ∑ i : Fin (k + 1), star (v i) * v i := by
      have hdot : (∑ i : Fin (k + 1), star (w i) * w i) =
          ∑ i : Fin (k + 1), star (v i) * ((G.1ᴴ * G.1) *ᵥ v) i := by
        calc (∑ i : Fin (k + 1), star (w i) * w i)
            = ∑ i : Fin (k + 1), ∑ x : Fin (k + 1), ∑ y : Fin (k + 1),
                star (v x) * (star (G.1 i x) * (G.1 i y * v y)) := by
                simp only [w, Matrix.mulVec, dotProduct, star_sum, star_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by simp only [mul_assoc]
          _ = ∑ x : Fin (k + 1), ∑ i : Fin (k + 1), ∑ y : Fin (k + 1),
                star (v x) * (star (G.1 i x) * (G.1 i y * v y)) := Finset.sum_comm
          _ = ∑ x : Fin (k + 1), ∑ y : Fin (k + 1), ∑ i : Fin (k + 1),
                star (v x) * (star (G.1 i x) * (G.1 i y * v y)) := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ x : Fin (k + 1), star (v x) * ((G.1ᴴ * G.1) *ᵥ v) x := by
                simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
                  Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [hdot, G.2, Matrix.one_mulVec]
    calc ∑ i : Fin (k + 1), ‖w i‖ ^ 2
        = (∑ i : Fin (k + 1), star (w i) * w i).re := by
            simp only [quat_re_sum, quat_star_mul_self_re]
      _ = (∑ i : Fin (k + 1), star (v i) * v i).re := by rw [h1]
      _ = ∑ i : Fin (k + 1), ‖v i‖ ^ 2 := by
            simp only [quat_re_sum, quat_star_mul_self_re]
      _ = 1 := hv
  have hwlast : ‖w (Fin.last k)‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_castSucc] at hwnorm
    have hzero_sum : ∑ i : Fin k, ‖w i.castSucc‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [w, hzeros i.castSucc i.isLt]
    simpa [hzero_sum] using hwnorm
  have hnorm1 : ‖w (Fin.last k)‖ = 1 := by nlinarith [norm_nonneg (w (Fin.last k))]
  have hne0 : w (Fin.last k) ≠ 0 := norm_pos_iff.mp (by linarith)
  let u := (w (Fin.last k))⁻¹
  have hu : ‖u‖ = 1 := by simp [u, hnorm1]
  let D := diagUnit (Fin.last k) u hu
  refine ⟨D * G, joined_mul_group (diagUnit_joined (Fin.last k) u hu) hG, ?_⟩
  funext i
  change ((D.1 * G.1) *ᵥ v) i = _
  rw [← Matrix.mulVec_mulVec]
  change (diagUnitMat (Fin.last k) u *ᵥ w) i = _
  rw [diagUnit_mulVec_apply]
  by_cases hi : i = Fin.last k
  · subst hi
    simp [u, inv_mul_cancel₀ hne0]
  · have hilt : i.val < k := Fin.lt_last_iff_ne_last.mpr hi
    simp [hi, w, hzeros i hilt]

private lemma spCompact_joined_one : ∀ (m : ℕ) (U : SpCompact m), Joined (1 : SpCompact m) U
  | 0, U => by
    have hU : U = 1 := Subtype.ext (Matrix.ext fun i => Fin.elim0 i)
    rw [hU]
  | m + 1, U => by
    let v : Fin (m + 1) → ℍ := fun i => U.1 i (Fin.last m)
    have hv : ∑ i : Fin (m + 1), ‖v i‖ ^ 2 = 1 := by
      have hU := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ =>
        (M (Fin.last m) (Fin.last m)).re) U.2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Quaternion.re_one, quat_re_sum, quat_star_mul_self_re] at hU
      simpa [v] using hU
    obtain ⟨P, hP, hPv⟩ := spCompact_col_reduction m v hv
    let W : SpCompact (m + 1) := P * U
    have hWcol : ∀ i : Fin (m + 1), W.1 i (Fin.last m) = if i = Fin.last m then 1 else 0 := by
      intro i
      have := congrFun hPv i
      change (P.1 * U.1) i (Fin.last m) = _
      simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
    have hWrow : ∀ j : Fin (m + 1), W.1 (Fin.last m) j = if j = Fin.last m then 1 else 0 := by
      have hWW := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ =>
        (M (Fin.last m) (Fin.last m)).re) (spCompact_mul_conjTranspose W)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Quaternion.re_one, quat_re_sum, quat_mul_star_self_re] at hWW
      rw [Fin.sum_univ_castSucc, hWcol (Fin.last m), if_pos rfl] at hWW
      simp only [norm_one, one_pow, add_eq_right] at hWW
      intro j
      by_cases hj : j = Fin.last m
      · subst hj
        simpa using hWcol (Fin.last m)
      · have hjlt : j.val < m := Fin.lt_last_iff_ne_last.mpr hj
        let j' : Fin m := ⟨j.val, hjlt⟩
        have hnonneg : ∀ a : Fin m, 0 ≤ ‖W.1 (Fin.last m) a.castSucc‖ ^ 2 := fun _ => sq_nonneg _
        have h0 : ‖W.1 (Fin.last m) j'.castSucc‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hnonneg a).mp hWW j' (Finset.mem_univ j')
        have hw0 : W.1 (Fin.last m) j = 0 := by
          have : ‖W.1 (Fin.last m) j‖ = 0 := by
            have h0' : ‖W.1 (Fin.last m) j‖ ^ 2 = 0 := by simpa [j'] using h0
            nlinarith [norm_nonneg (W.1 (Fin.last m) j)]
          exact norm_eq_zero.mp this
        simp [hj, hw0]
    let U' : SpCompact m :=
      ⟨Matrix.of fun i j => W.1 i.castSucc j.castSucc, by
        apply Matrix.ext
        intro i j
        have hWij := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ =>
          M i.castSucc j.castSucc) W.2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hWij
        rw [Fin.sum_univ_castSucc, hWrow i.castSucc, if_neg (Fin.castSucc_ne_last i),
          star_zero, zero_mul, add_zero] at hWij
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          Fin.castSucc_inj] using hWij⟩
    let embed : SpCompact m → SpCompact (m + 1) := fun B =>
      ⟨Matrix.of fun i j =>
        if hi : i.val < m then
          if hj : j.val < m then B.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else if hj : j.val < m then 0 else 1, by
        apply Matrix.ext
        intro i j
        have hi_lt : i.val < m + 1 := i.isLt
        have hj_lt : j.val < m + 1 := j.isLt
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.of_apply]
        by_cases hi : i.val < m <;> by_cases hj : j.val < m
        · rw [Fin.sum_univ_castSucc]
          have hlast : ¬ (Fin.last m).val < m := by simp
          simp only [hi, hj, ↓reduceDIte, hlast, Fin.val_castSucc]
          have hB := congrArg (fun M : Matrix (Fin m) (Fin m) ℍ =>
            M ⟨i.val, hi⟩ ⟨j.val, hj⟩) B.2
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hB
          have hsum : (∑ x : Fin m, star (if _ : x.val < m then B.1 ⟨x.val, x.isLt⟩ ⟨i.val, hi⟩ else 0) *
              (if _ : x.val < m then B.1 ⟨x.val, x.isLt⟩ ⟨j.val, hj⟩ else 0)) =
              ∑ x : Fin m, star (B.1 x ⟨i.val, hi⟩) * B.1 x ⟨j.val, hj⟩ := by
            refine Finset.sum_congr rfl fun x _ => by simp [x.isLt]
          rw [hsum, star_zero, zero_mul, add_zero, hB]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : (⟨i.val, hi⟩ : Fin m) ≠ ⟨j.val, hj⟩ := by
              intro h
              exact hij (Fin.ext (by simpa [Fin.ext_iff] using h))
            simp [hij, hne]
        · rw [Fin.sum_univ_castSucc]
          have hij : i ≠ j := fun heq => hj (heq ▸ hi)
          simp [hi, hj, hij]
        · rw [Fin.sum_univ_castSucc]
          have hij : i ≠ j := fun heq => hi (heq ▸ hj)
          simp [hi, hj, hij]
        · rw [Fin.sum_univ_castSucc]
          have hieq : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
          have hjeq : j = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
          subst hieq hjeq
          simp⟩
    have hembed_cont : Continuous embed := by
      refine Continuous.subtype_mk ?_ _
      change Continuous (fun B : SpCompact m => fun i j : Fin (m + 1) => (embed B).1 i j)
      rw [continuous_pi_iff]
      intro i
      rw [continuous_pi_iff]
      intro j
      simp only [embed, Matrix.of_apply]
      split_ifs
      · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
    have hW_eq : W = embed U' := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      have hi_lt : i.val < m + 1 := i.isLt
      have hj_lt : j.val < m + 1 := j.isLt
      simp only [embed, Matrix.of_apply]
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp [U', hi, hj]
      · have hjlast : j = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
        subst hjlast
        have hne : i ≠ Fin.last m := fun heq => by have := congrArg Fin.val heq; simp [Fin.val_last] at this; omega
        simp [hi, hWcol i, hne]
      · have hilast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
        subst hilast
        have hne : j ≠ Fin.last m := fun heq => by have := congrArg Fin.val heq; simp [Fin.val_last] at this; omega
        simp [hj, hWrow j, hne]
      · have hilast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
        have hjlast : j = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
        subst hilast hjlast
        simpa [hi, hj] using hWcol (Fin.last m)
    have hU' : Joined (1 : SpCompact m) U' := spCompact_joined_one m U'
    have hW : Joined (1 : SpCompact (m + 1)) W := by
      have hembed1 : embed 1 = 1 := Subtype.ext <| by
        change (embed 1).1 = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ)
        apply Matrix.ext
        intro i j
        have hi_lt : i.val < m + 1 := i.isLt
        have hj_lt : j.val < m + 1 := j.isLt
        simp only [embed, Matrix.of_apply, Matrix.one_apply]
        by_cases hij : i = j
        · rw [hij]
          by_cases hj' : j.val < m <;> simp [hj', show (1 : SpCompact m).1 = 1 from rfl]
        · by_cases hi : i.val < m <;> by_cases hj : j.val < m
          · have hne : (⟨i.val, hi⟩ : Fin m) ≠ ⟨j.val, hj⟩ := by
              intro h
              exact hij (Fin.ext (by simpa [Fin.ext_iff] using h))
            simp [hi, hj, hij, hne, show (1 : SpCompact m).1 = 1 from rfl]
          · simp [hi, hj, hij]
          · simp [hi, hj, hij]
          · exfalso; apply hij; exact Fin.ext (by omega)
      rw [hW_eq, ← hembed1]
      exact hU'.map hembed_cont
    have hU_eq : U = P⁻¹ * W := by simp [W]
    rw [hU_eq]
    exact joined_mul_group (joined_inv_group hP) hW

private noncomputable def boostReal {k : ℕ} (p q : Fin (k + 2)) (t : ℝ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  Matrix.of fun r s =>
    if r = p ∧ s = p then Real.cosh t
    else if r = p ∧ s = q then -Real.sinh t
    else if r = q ∧ s = p then -Real.sinh t
    else if r = q ∧ s = q then Real.cosh t
    else if r = s then 1
    else 0

private lemma boostReal_transpose {k : ℕ} (p q : Fin (k + 2)) (hpq : p ≠ q) (t : ℝ) :
    (boostReal p q t)ᵀ = boostReal p q t := by
  apply Matrix.ext
  intro r s
  simp only [Matrix.transpose_apply, boostReal, Matrix.of_apply]
  by_cases hrp : r = p
  · by_cases hsp : s = p
    · rw [hrp, hsp]
    · by_cases hsq : s = q
      · rw [hrp, hsq]; simp [hpq, hpq.symm]
      · rw [hrp]; simp [hsp, hsq, Ne.symm hsp]
  · by_cases hrq : r = q
    · by_cases hsp : s = p
      · rw [hrq, hsp]; simp [hpq.symm]
      · by_cases hsq : s = q
        · rw [hrq, hsq]
        · rw [hrq]; simp [hsp, hsq, Ne.symm hsq]
    · by_cases hsp : s = p
      · rw [hsp]; simp [hrp, hrq, Ne.symm hrp]
      · by_cases hsq : s = q
        · rw [hsq]; simp [hrp, hrq, Ne.symm hrq]
        · by_cases hrs : r = s
          · rw [hrs]
          · simp [hrp, hrq, hsp, hsq, hrs, Ne.symm hrs]

private lemma boostReal_zero {k : ℕ} (p q : Fin (k + 2)) (hpq : p ≠ q) :
    boostReal p q 0 = 1 := by
  apply Matrix.ext
  intro r s
  simp only [boostReal, Matrix.of_apply, Matrix.one_apply, Real.cosh_zero, Real.sinh_zero, neg_zero]
  by_cases hrp : r = p <;> by_cases hrq : r = q <;>
    by_cases hsp : s = p <;> by_cases hsq : s = q <;>
    simp [hrp, hrq, hsp, hsq, hpq, hpq.symm]

private lemma boostReal_mulVec {k : ℕ} (p q : Fin (k + 2)) (hpq : p ≠ q) (t : ℝ)
    (v : Fin (k + 2) → ℝ) :
    (boostReal p q t *ᵥ v) p = Real.cosh t * v p - Real.sinh t * v q ∧
    (boostReal p q t *ᵥ v) q = -Real.sinh t * v p + Real.cosh t * v q ∧
    ∀ r : Fin (k + 2), r ≠ p → r ≠ q → (boostReal p q t *ᵥ v) r = v r := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, boostReal, Matrix.of_apply]
    rw [Finset.sum_eq_add p q hpq]
    · simp [hpq.symm, sub_eq_add_neg]
    · rintro x _ ⟨hxp, hxq⟩; simp [hxp, hxq, Ne.symm hxp]
    · intro h; exact absurd (Finset.mem_univ p) h
    · intro h; exact absurd (Finset.mem_univ q) h
  · simp only [Matrix.mulVec, dotProduct, boostReal, Matrix.of_apply]
    rw [Finset.sum_eq_add p q hpq]
    · simp [hpq, hpq.symm]
    · rintro x _ ⟨hxp, hxq⟩; simp [hxp, hxq, Ne.symm hxq]
    · intro h; exact absurd (Finset.mem_univ p) h
    · intro h; exact absurd (Finset.mem_univ q) h
  · intro r hrp hrq
    simp only [Matrix.mulVec, dotProduct, boostReal, Matrix.of_apply]
    rw [Finset.sum_eq_single r]
    · simp [hrp, hrq]
    · intro x _ hxr
      simp [Ne.symm hxr, hrp, hrq]
    · intro h
      exact absurd (Finset.mem_univ r) h

private lemma boostReal_mul {k : ℕ} (p q : Fin (k + 2)) (hpq : p ≠ q) (t₁ t₂ : ℝ) :
    boostReal p q t₁ * boostReal p q t₂ = boostReal p q (t₁ + t₂) := by
  apply Matrix.ext
  intro r s
  have hcol : (boostReal p q t₁ * boostReal p q t₂) r s =
      (boostReal p q t₁ *ᵥ (boostReal p q t₂ *ᵥ Pi.single s 1)) r := by
    rw [Matrix.mulVec_mulVec]
    simp [Matrix.mulVec_single]
  rw [hcol]
  obtain ⟨hp1, hq1, hr1⟩ := boostReal_mulVec p q hpq t₁ (boostReal p q t₂ *ᵥ Pi.single s 1)
  obtain ⟨hp2, hq2, hr2⟩ := boostReal_mulVec p q hpq t₂ (Pi.single s (1 : ℝ))
  by_cases hrp : r = p
  · rw [hrp, hp1, hp2, hq2]
    simp only [boostReal, Matrix.of_apply, Real.cosh_add, Real.sinh_add]
    by_cases hsp : s = p
    · rw [hsp]; simp [hpq.symm]; try ring
    · by_cases hsq : s = q
      · rw [hsq]; simp [hpq.symm]; try ring
      · simp [hsp, hsq, Ne.symm hsp]
  · by_cases hrq : r = q
    · rw [hrq, hq1, hp2, hq2]
      simp only [boostReal, Matrix.of_apply, Real.cosh_add, Real.sinh_add]
      by_cases hsp : s = p
      · rw [hsp]; simp [hpq.symm]; try ring
      · by_cases hsq : s = q
        · rw [hsq]; simp [hpq, hpq.symm]; try ring
        · simp [hsp, hsq, Ne.symm hsq]
    · rw [hr1 r hrp hrq, hr2 r hrp hrq]
      simp only [boostReal, Matrix.of_apply]
      by_cases hrs : r = s
      · subst hrs; simp [hrp, hrq]
      · simp [hrp, hrq, hrs]

private lemma jReal_mul_boostReal (k : ℕ) (t : ℝ) :
    let p : Fin (k + 2) := (Fin.last k).castSucc
    let q : Fin (k + 2) := Fin.last (k + 1)
    let JReal : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
      Matrix.diagonal fun i => if i.val < k + 1 then 1 else -1
    JReal * boostReal p q t = boostReal p q (-t) * JReal := by
  intro p q JReal
  apply Matrix.ext
  intro r s
  simp only [JReal, Matrix.diagonal_mul, Matrix.mul_diagonal, boostReal, Matrix.of_apply,
    Real.cosh_neg, Real.sinh_neg, neg_neg]
  have hpq : p ≠ q := Fin.castSucc_ne_last _
  have hplt : p.val < k + 1 := by simp [p]
  have hqlt : ¬ q.val < k + 1 := by simp [q]
  by_cases hrp : r = p
  · by_cases hsp : s = p
    · rw [hrp, hsp]; simp [hplt]
    · by_cases hsq : s = q
      · rw [hrp, hsq]; simp [hplt, hqlt, hpq.symm]; try ring
      · have hslt : s.val < k + 1 := by
          have := s.isLt
          have hq_val : q.val = k + 1 := by simp [q, Fin.val_last]
          have hne : s.val ≠ k + 1 := fun h => hsq (Fin.ext (by omega))
          omega
        rw [hrp]; simp [hplt, hslt, hsp, hsq, Ne.symm hsp]
  · by_cases hrq : r = q
    · by_cases hsp : s = p
      · rw [hrq, hsp]; simp [hplt, hqlt, hpq.symm]; try ring
      · by_cases hsq : s = q
        · rw [hrq, hsq]; simp [hqlt, hpq.symm]
        · rw [hrq]; simp [hqlt, hsp, hsq, Ne.symm hsq]
    · by_cases hsp : s = p
      · rw [hsp]; simp [hrp, hrq, hplt]
      · by_cases hsq : s = q
        · rw [hsq]; simp [hrp, hrq, hqlt]
        · by_cases hrs : r = s
          · rw [hrs]; simp [hsp, hsq]
          · simp [hrp, hrq, hsp, hsq, hrs]

private lemma sp_joined_one (n : ℕ) (A : Sp n) : Joined (1 : Sp n) A := by
  let vlast := A.1 (Fin.last n) (Fin.last n)
  have hAnorm : (∑ i : Fin n, ‖A.1 i.castSucc (Fin.last n)‖ ^ 2) - ‖vlast‖ ^ 2 = -1 := by
    have hA2 := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ =>
      (M (Fin.last n) (Fin.last n)).re) A.2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J, Matrix.diagonal_apply] at hA2
    have hsplit : (∑ x : Fin (n + 1), (∑ x_1 : Fin (n + 1),
        star (A.1 x_1 (Fin.last n)) * (if x_1 = x then if x_1.val < n then 1 else -1 else 0)) *
        A.1 x (Fin.last n)).re = -1 := by
      simpa [Quaternion.re_neg, Quaternion.re_one] using hA2
    have hsimp : (∑ x : Fin (n + 1), (if x.val < n then (star (A.1 x (Fin.last n)) *
        A.1 x (Fin.last n)).re else -(star (A.1 x (Fin.last n)) * A.1 x (Fin.last n)).re)) =
        -1 := by
      have hre : (∑ x : Fin (n + 1), (∑ x_1 : Fin (n + 1),
          star (A.1 x_1 (Fin.last n)) * (if x_1 = x then if x_1.val < n then 1 else -1 else 0)) *
          A.1 x (Fin.last n)).re =
          ∑ x : Fin (n + 1), (if x.val < n then (star (A.1 x (Fin.last n)) *
            A.1 x (Fin.last n)).re else -(star (A.1 x (Fin.last n)) * A.1 x (Fin.last n)).re) := by
        rw [quat_re_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · by_cases hx : x.val < n <;> simp [hx]
        · intro y _ hyx
          simp [hyx]
        · intro h
          exact absurd (Finset.mem_univ x) h
      exact hre.symm.trans hsplit
    rw [Fin.sum_univ_castSucc] at hsimp
    simp only [Fin.val_castSucc, Fin.isLt, ↓reduceIte, Fin.val_last, lt_self_iff_false,
      quat_star_mul_self_re] at hsimp
    change (∑ x : Fin n, ‖A.1 x.castSucc (Fin.last n)‖ ^ 2) + -‖vlast‖ ^ 2 = -1 at hsimp
    linarith
  have hvlast_sq : ‖vlast‖ ^ 2 = 1 + ∑ i : Fin n, ‖A.1 i.castSucc (Fin.last n)‖ ^ 2 := by
    linarith
  have hvlast_ge : 1 ≤ ‖vlast‖ := by
    have hsum_nn : 0 ≤ ∑ i : Fin n, ‖A.1 i.castSucc (Fin.last n)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [norm_nonneg vlast]
  have hvlast_pos : 0 < ‖vlast‖ := by linarith
  have hvlast_ne : vlast ≠ 0 := norm_pos_iff.mp hvlast_pos
  let u : ℍ := vlast⁻¹ * (‖vlast‖ : ℍ)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_mul, norm_inv, Quaternion.norm_coe, Real.norm_of_nonneg hvlast_pos.le]
    exact inv_mul_cancel₀ hvlast_pos.ne'
  let diagBot : ℍ → Sp n := fun q => if hq : ‖q‖ = 1 then
    ⟨Matrix.diagonal fun i => if i = Fin.last n then q else 1, by
      simp only [Matrix.diagonal_conjTranspose, J, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : i = Fin.last n
      · subst hi
        simp [quat_star_mul_self, hq]
      · have hilt : i.val < n := Fin.lt_last_iff_ne_last.mpr hi
        simp [hi, hilt]⟩ else 1
  have hdiagBot_joined : ∀ q (hq : ‖q‖ = 1), Joined (1 : Sp n) (diagBot q) := by
    intro q hq
    obtain ⟨γ, hγ⟩ := sphere_quat_joined q hq
    refine ⟨{
      toFun := fun t => diagBot (γ t)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        change Continuous (fun t : Set.Icc (0 : ℝ) 1 => fun i j : Fin (n + 1) => (diagBot (γ t)).1 i j)
        rw [continuous_pi_iff]
        intro i
        rw [continuous_pi_iff]
        intro j
        have hnorm : ∀ t : Set.Icc (0 : ℝ) 1, ‖γ t‖ = 1 := fun t => by
          simpa [Metric.mem_sphere, dist_zero_right] using hγ t
        have heq : (fun t : Set.Icc (0 : ℝ) 1 => (diagBot (γ t)).1 i j) = fun t =>
            if i = j then (if i = Fin.last n then γ t else 1) else 0 := by
          funext t
          simp [diagBot, hnorm t, Matrix.diagonal_apply]
        rw [heq]
        split_ifs
        · exact γ.continuous
        · exact continuous_const
        · exact continuous_const
      source' := Subtype.ext <| by
        change (diagBot (γ 0)).1 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)
        rw [γ.source]
        apply Matrix.ext
        intro i j
        by_cases hij : i = j
        · subst hij
          by_cases hin : i = Fin.last n <;> simp [diagBot, hin]
        · simp [diagBot, hij]
      target' := Subtype.ext <| Matrix.ext fun i j => by simp [diagBot, hq] }⟩
  let D₁ := diagBot u
  have hD₁ : Joined (1 : Sp n) D₁ := hdiagBot_joined u hu
  let A₁ := D₁ * A
  have hA₁_last : A₁.1 (Fin.last n) (Fin.last n) = (‖vlast‖ : ℍ) := by
    have hD₁_mat : D₁.1 = Matrix.diagonal fun i => if i = Fin.last n then u else 1 := by
      simp [D₁, diagBot, hu]
    change (D₁.1 * A.1) (Fin.last n) (Fin.last n) = _
    simp only [hD₁_mat, Matrix.diagonal_mul, ↓reduceIte]
    change u * vlast = (‖vlast‖ : ℍ)
    calc u * vlast
        = (‖vlast‖ : ℍ) * (vlast⁻¹ * vlast) := by
            dsimp only [u]
            rw [← quat_real_comm ‖vlast‖ vlast⁻¹, mul_assoc]
      _ = (‖vlast‖ : ℍ) := by rw [inv_mul_cancel₀ hvlast_ne, mul_one]
  let embedCompact : SpCompact n → Sp n := fun U =>
    ⟨Matrix.of fun i j =>
      if hi : i.val < n then
        if hj : j.val < n then U.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if hj : j.val < n then 0 else 1, by
      apply Matrix.ext
      intro i j
      have hi_lt : i.val < n + 1 := i.isLt
      have hj_lt : j.val < n + 1 := j.isLt
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J, Matrix.diagonal_apply,
        Matrix.of_apply]
      by_cases hi : i.val < n <;> by_cases hj : j.val < n
      · rw [Fin.sum_univ_castSucc]
        have hU := congrArg (fun M : Matrix (Fin n) (Fin n) ℍ => M ⟨i.val, hi⟩ ⟨j.val, hj⟩) U.2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hU
        simp only [hi, hj, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
        have hsum_cast : (∑ x : Fin n, (∑ y : Fin (n + 1),
            star (if hy : y.val < n then U.1 ⟨y.val, hy⟩ ⟨i.val, hi⟩ else 0) *
              (if y = x.castSucc then if y.val < n then (1 : ℍ) else -1 else 0)) *
            (if hx : x.castSucc.val < n then U.1 ⟨x.castSucc.val, hx⟩ ⟨j.val, hj⟩ else 0)) =
            ∑ x : Fin n, star (U.1 x ⟨i.val, hi⟩) * U.1 x ⟨j.val, hj⟩ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Fin.val_castSucc, x.isLt, ↓reduceDIte]
          rw [Finset.sum_eq_single x.castSucc]
          · simp [x.isLt]
          · intro y _ hyx
            simp [hyx]
          · intro h
            exact absurd (Finset.mem_univ x.castSucc) h
        rw [hsum_cast, mul_zero, add_zero, hU]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val, hi⟩ : Fin n) ≠ ⟨j.val, hj⟩ := by
            intro h
            exact hij (Fin.ext (by simpa [Fin.ext_iff] using h))
          simp [hij, hne]
      · rw [Fin.sum_univ_castSucc]
        have hij : i ≠ j := fun heq => hj (heq ▸ hi)
        simp only [hi, hj, ↓reduceDIte, hij, ↓reduceIte]
        rw [Finset.sum_eq_zero, zero_add]
        · rw [Finset.sum_eq_single (Fin.last n)]
          · simp
          · intro y _ hy
            simp [hy]
          · intro h
            exact absurd (Finset.mem_univ (Fin.last n)) h
        · intro x _
          simp [x.isLt]
      · rw [Fin.sum_univ_castSucc]
        have hij : i ≠ j := fun heq => hi (heq ▸ hj)
        simp only [hi, hj, ↓reduceDIte, hij, ↓reduceIte]
        rw [Finset.sum_eq_zero, zero_add]
        · rw [Finset.sum_eq_single (Fin.last n)]
          · simp
          · intro y _ hy
            simp [hy]
          · intro h
            exact absurd (Finset.mem_univ (Fin.last n)) h
        · intro x _
          rw [Finset.sum_eq_single x.castSucc]
          · simp [x.isLt]
          · intro y _ hy
            simp [hy]
          · intro h
            exact absurd (Finset.mem_univ x.castSucc) h
      · have hieq : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
        have hjeq : j = Fin.last n := Fin.ext (by have := j.isLt; simp [Fin.val_last]; omega)
        subst hieq hjeq
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, ↓reduceDIte,
          Fin.val_castSucc, Fin.isLt]
        rw [Finset.sum_eq_zero, zero_add]
        · rw [Finset.sum_eq_single (Fin.last n)]
          · simp
          · intro y _ hy
            simp [hy]
          · intro h
            exact absurd (Finset.mem_univ (Fin.last n)) h
        · intro x _
          simp only [mul_zero]⟩
  have hembed_cont : Continuous embedCompact := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun U : SpCompact n => fun i j : Fin (n + 1) => (embedCompact U).1 i j)
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    simp only [embedCompact, Matrix.of_apply]
    split_ifs
    · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have hembed_one : embedCompact 1 = 1 := Subtype.ext <| by
    change (embedCompact 1).1 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)
    apply Matrix.ext
    intro i j
    have hi_lt : i.val < n + 1 := i.isLt
    have hj_lt : j.val < n + 1 := j.isLt
    simp only [embedCompact, Matrix.of_apply, Matrix.one_apply]
    by_cases hij : i = j
    · rw [hij]
      by_cases hj' : j.val < n <;> simp [hj', show (1 : SpCompact n).1 = 1 from rfl]
    · by_cases hi : i.val < n <;> by_cases hj : j.val < n
      · have hne : (⟨i.val, hi⟩ : Fin n) ≠ ⟨j.val, hj⟩ := by
          intro h
          exact hij (Fin.ext (by simpa [Fin.ext_iff] using h))
        simp [hi, hj, hij, hne, show (1 : SpCompact n).1 = 1 from rfl]
      · simp [hi, hj, hij]
      · simp [hi, hj, hij]
      · exfalso; apply hij; exact Fin.ext (by omega)
  have hembed_joined : ∀ U : SpCompact n, Joined (1 : Sp n) (embedCompact U) := fun U => by
    rw [← hembed_one]
    exact (spCompact_joined_one n U).map hembed_cont
  suffices hred : ∃ P : Sp n, Joined (1 : Sp n) P ∧
      ∀ i : Fin (n + 1), (P * A₁).1 i (Fin.last n) = if i = Fin.last n then 1 else 0 by
    obtain ⟨P, hP, hPcol⟩ := hred
    let B := P * A₁
    have hBrow : ∀ j : Fin (n + 1), B.1 (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
      have hBB := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ =>
        (M (Fin.last n) (Fin.last n)).re) (sp_mul_j_mul_conjTranspose B)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J, Matrix.diagonal_apply] at hBB
      have hsplit : (∑ x : Fin (n + 1), (∑ y : Fin (n + 1), B.1 (Fin.last n) y *
          (if y = x then if y.val < n then 1 else -1 else 0)) *
          star (B.1 (Fin.last n) x)).re = -1 := by
        simpa [Quaternion.re_neg, Quaternion.re_one] using hBB
      have hsimp : (∑ x : Fin (n + 1), (if x.val < n then (B.1 (Fin.last n) x *
          star (B.1 (Fin.last n) x)).re else -(B.1 (Fin.last n) x *
          star (B.1 (Fin.last n) x)).re)) = -1 := by
        have hre : (∑ x : Fin (n + 1), (∑ y : Fin (n + 1), B.1 (Fin.last n) y *
            (if y = x then if y.val < n then 1 else -1 else 0)) *
            star (B.1 (Fin.last n) x)).re =
            ∑ x : Fin (n + 1), (if x.val < n then (B.1 (Fin.last n) x *
              star (B.1 (Fin.last n) x)).re else -(B.1 (Fin.last n) x *
              star (B.1 (Fin.last n) x)).re) := by
          rw [quat_re_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · by_cases hx : x.val < n <;> simp [hx]
          · intro y _ hyx
            simp [hyx]
          · intro h
            exact absurd (Finset.mem_univ x) h
        exact hre.symm.trans hsplit
      rw [Fin.sum_univ_castSucc] at hsimp
      simp only [Fin.val_castSucc, Fin.isLt, ↓reduceIte, Fin.val_last, lt_self_iff_false,
        quat_mul_star_self_re] at hsimp
      rw [hPcol (Fin.last n), if_pos rfl] at hsimp
      simp only [norm_one, one_pow] at hsimp
      have hsum0 : ∑ x : Fin n, ‖B.1 (Fin.last n) x.castSucc‖ ^ 2 = 0 := by linarith
      intro j
      by_cases hj : j = Fin.last n
      · subst hj
        simpa using hPcol (Fin.last n)
      · have hjlt : j.val < n := Fin.lt_last_iff_ne_last.mpr hj
        let j' : Fin n := ⟨j.val, hjlt⟩
        have h0 : ‖B.1 (Fin.last n) j'.castSucc‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp hsum0 j' (Finset.mem_univ j')
        have hb0 : B.1 (Fin.last n) j = 0 := by
          have : ‖B.1 (Fin.last n) j‖ = 0 := by
            have h0' : ‖B.1 (Fin.last n) j‖ ^ 2 = 0 := by simpa [j'] using h0
            nlinarith [norm_nonneg (B.1 (Fin.last n) j)]
          exact norm_eq_zero.mp this
        simp [hj, hb0]
    let U' : SpCompact n :=
      ⟨Matrix.of fun i j => B.1 i.castSucc j.castSucc, by
        apply Matrix.ext
        intro i j
        have hBij := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ =>
          M i.castSucc j.castSucc) B.2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, J, Matrix.diagonal_apply] at hBij
        rw [Fin.sum_univ_castSucc] at hBij
        have hsum_cast : (∑ x : Fin n, (∑ y : Fin (n + 1), star (B.1 y i.castSucc) *
            (if y = x.castSucc then if y.val < n then 1 else -1 else 0)) *
            B.1 x.castSucc j.castSucc) =
            ∑ x : Fin n, star (B.1 x.castSucc i.castSucc) * B.1 x.castSucc j.castSucc := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x.castSucc]
          · simp [x.isLt]
          · intro y _ hyx
            simp [hyx]
          · intro h
            exact absurd (Finset.mem_univ x.castSucc) h
        have hlast0 : (∑ y : Fin (n + 1), star (B.1 y i.castSucc) *
            (if y = Fin.last n then if y.val < n then 1 else -1 else 0)) *
            B.1 (Fin.last n) j.castSucc = 0 := by
          rw [hBrow j.castSucc, if_neg (Fin.castSucc_ne_last j), mul_zero]
        rw [hsum_cast, hlast0, add_zero] at hBij
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          Fin.castSucc_inj] using hBij⟩
    have hB_eq : B = embedCompact U' := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      have hi_lt : i.val < n + 1 := i.isLt
      have hj_lt : j.val < n + 1 := j.isLt
      simp only [embedCompact, Matrix.of_apply]
      by_cases hi : i.val < n <;> by_cases hj : j.val < n
      · have hi' : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
        have hj' : (⟨j.val, hj⟩ : Fin n).castSucc = j := Fin.ext rfl
        simp only [hi, hj, ↓reduceDIte, U', Matrix.of_apply, hi', hj']
      · have hjlast : j = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
        subst hjlast
        have hne : i ≠ Fin.last n := fun heq => by have := congrArg Fin.val heq; simp [Fin.val_last] at this; omega
        change (P * A₁).1 i (Fin.last n) = _
        rw [hPcol i, if_neg hne]
        simp [hi]
      · have hilast : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
        subst hilast
        have hne : j ≠ Fin.last n := fun heq => by have := congrArg Fin.val heq; simp [Fin.val_last] at this; omega
        rw [hBrow j, if_neg hne]
        simp [hj]
      · have hilast : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
        have hjlast : j = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
        subst hilast hjlast
        simpa [hi, hj] using hPcol (Fin.last n)
    have hB_joined : Joined (1 : Sp n) B := by
      rw [hB_eq]
      exact hembed_joined U'
    have hA_eq : A = D₁⁻¹ * (P⁻¹ * B) := by simp [B, A₁]
    rw [hA_eq]
    exact joined_mul_group (joined_inv_group hD₁) (joined_mul_group (joined_inv_group hP) hB_joined)
  cases n with
  | zero =>
    refine ⟨1, Joined.refl 1, fun i => ?_⟩
    have hi : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    change (1 * A₁).1 (Fin.last 0) (Fin.last 0) = 1
    rw [one_mul]
    have h1 : A₁.1 (Fin.last 0) (Fin.last 0) = (‖vlast‖ : ℍ) := hA₁_last
    have hsq : ‖vlast‖ ^ 2 = 1 := by simpa using hvlast_sq
    have hnorm1 : ‖vlast‖ = 1 := by nlinarith
    rw [h1, hnorm1]
    simp
  | succ k =>
    let w : Fin (k + 1) → ℍ := fun i => A₁.1 i.castSucc (Fin.last (k + 1))
    have hA₁norm : (∑ i : Fin (k + 1), ‖w i‖ ^ 2) + 1 = ‖vlast‖ ^ 2 := by
      have hD₁_mat : D₁.1 = Matrix.diagonal fun i => if i = Fin.last (k + 1) then u else 1 := by
        simp [D₁, diagBot, hu]
      have hw_eq : ∀ i : Fin (k + 1), w i = A.1 i.castSucc (Fin.last (k + 1)) := fun i => by
        change (D₁.1 * A.1) i.castSucc (Fin.last (k + 1)) = _
        simp [hD₁_mat, Matrix.diagonal_mul, Fin.castSucc_ne_last i]
      simp_rw [hw_eq]
      linarith [hvlast_sq]
    by_cases hw0 : ∑ i : Fin (k + 1), ‖w i‖ ^ 2 = 0
    · refine ⟨1, Joined.refl 1, fun i => ?_⟩
      rw [one_mul]
      by_cases hi : i = Fin.last (k + 1)
      · subst hi
        have hsq : ‖vlast‖ ^ 2 = 1 := by linarith
        have hnorm1 : ‖vlast‖ = 1 := by nlinarith
        rw [hA₁_last, hnorm1]
        simp
      · have hilt : i.val < k + 1 := Fin.lt_last_iff_ne_last.mpr hi
        let i' : Fin (k + 1) := ⟨i.val, hilt⟩
        have h0 : ‖w i'‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp hw0 i' (Finset.mem_univ i')
        have hwi : w i' = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (w i')])
        simpa [w, i', hi] using hwi
    · have hwpos : 0 < ∑ i : Fin (k + 1), ‖w i‖ ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hw0)
      let s : ℝ := √(∑ i : Fin (k + 1), ‖w i‖ ^ 2)
      have hspos : 0 < s := Real.sqrt_pos.mpr hwpos
      have hs_sq : s ^ 2 = ∑ i : Fin (k + 1), ‖w i‖ ^ 2 := Real.sq_sqrt hwpos.le
      let wUnit : Fin (k + 1) → ℍ := fun i => (s⁻¹ : ℝ) • w i
      have hwUnit : ∑ i : Fin (k + 1), ‖wUnit i‖ ^ 2 = 1 := by
        simp only [wUnit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspos), mul_pow,
          ← Finset.mul_sum, ← hs_sq]
        field_simp
      obtain ⟨U, hU, hUw⟩ := spCompact_col_reduction k wUnit hwUnit
      let P₁ := embedCompact U
      have hP₁ : Joined (1 : Sp (k + 1)) P₁ := hembed_joined U
      let p : Fin (k + 2) := (Fin.last k).castSucc
      let q : Fin (k + 2) := Fin.last (k + 1)
      have hpq : p ≠ q := Fin.castSucc_ne_last _
      let JReal : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
        Matrix.diagonal fun i => if i.val < k + 1 then 1 else -1
      have hJ_eq : J (k + 1) = realToQuatMat JReal := by
        apply Matrix.ext
        intro r c
        by_cases hrc : r = c
        · rw [hrc]
          simp only [J, JReal, realToQuatMat, Matrix.diagonal_apply, Matrix.map_apply, ↓reduceIte]
          split_ifs <;> simp [Quaternion.algebraMap_def]
        · simp [J, JReal, realToQuatMat, hrc]
      let boost : ℝ → Sp (k + 1) := fun t =>
        ⟨realToQuatMat (boostReal p q t), by
          rw [realToQuatMat_conjTranspose, hJ_eq, realToQuatMat_mul, realToQuatMat_mul,
            boostReal_transpose p q hpq, Matrix.mul_assoc, jReal_mul_boostReal k t,
            ← Matrix.mul_assoc, boostReal_mul p q hpq, add_neg_cancel, boostReal_zero p q hpq,
            Matrix.one_mul]⟩
      let θ := Real.arsinh s
      have hboost_joined : Joined (1 : Sp (k + 1)) (boost θ) := by
        refine ⟨{
          toFun := fun t => boost ((t : ℝ) * θ)
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            refine Continuous.matrix_map ?_ Quaternion.continuous_coe
            change Continuous (fun t : Set.Icc (0 : ℝ) 1 => fun r c : Fin (k + 2) =>
              boostReal p q ((t : ℝ) * θ) r c)
            rw [continuous_pi_iff]
            intro r
            rw [continuous_pi_iff]
            intro c
            simp only [boostReal, Matrix.of_apply]
            split_ifs <;> fun_prop
          source' := Subtype.ext <| by
            change realToQuatMat (boostReal p q ((0 : ℝ) * θ)) = 1
            rw [zero_mul, boostReal_zero p q hpq, realToQuatMat_one]
          target' := Subtype.ext <| by simp [boost] }⟩
      refine ⟨boost θ * P₁, joined_mul_group hboost_joined hP₁, fun i => ?_⟩
      have hP₁A : ∀ j : Fin (k + 2), (P₁ * A₁).1 j (Fin.last (k + 1)) =
          if j = p then (s : ℍ) else if j = q then (‖vlast‖ : ℍ) else 0 := by
        intro j
        have hj_lt : j.val < k + 2 := j.isLt
        change (P₁.1 * A₁.1) j (Fin.last (k + 1)) = _
        simp only [P₁, embedCompact, Matrix.mul_apply, Matrix.of_apply]
        rw [Fin.sum_univ_castSucc]
        by_cases hj : j.val < k + 1
        · have hjq : j ≠ q := fun heq => by
            have := congrArg Fin.val heq
            simp [q, Fin.val_last] at this
            omega
          have hsum : (∑ x : Fin (k + 1), U.1 ⟨j.val, hj⟩ x * A₁.1 x.castSucc (Fin.last (k + 1))) =
              if j = p then (s : ℍ) else 0 := by
            have hUw_j := congrFun hUw ⟨j.val, hj⟩
            simp only [Matrix.mulVec, dotProduct, wUnit, Algebra.smul_def,
              Quaternion.algebraMap_def] at hUw_j
            have hmul : (∑ x : Fin (k + 1), U.1 ⟨j.val, hj⟩ x * w x) =
                (s : ℍ) * ∑ x : Fin (k + 1), U.1 ⟨j.val, hj⟩ x * ((s⁻¹ : ℝ) : ℍ) * w x := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← mul_assoc, ← mul_assoc, quat_real_comm s (U.1 ⟨j.val, hj⟩ x),
                mul_assoc, mul_assoc]
              congr 1
              rw [← mul_assoc, ← Quaternion.coe_mul, mul_inv_cancel₀ hspos.ne',
                Quaternion.coe_one, one_mul]
            change (∑ x : Fin (k + 1), U.1 ⟨j.val, hj⟩ x * w x) = _
            rw [hmul]
            have hUw_j' : (∑ x : Fin (k + 1), U.1 ⟨j.val, hj⟩ x * ((s⁻¹ : ℝ) : ℍ) * w x) =
                if (⟨j.val, hj⟩ : Fin (k + 1)) = Fin.last k then 1 else 0 := by
              simpa [mul_assoc] using hUw_j
            rw [hUw_j']
            have hjp : (⟨j.val, hj⟩ : Fin (k + 1)) = Fin.last k ↔ j = p := by
              simp [p, Fin.ext_iff]
            simp only [hjp]
            split_ifs <;> simp
          have hsum' : (∑ x : Fin (k + 1),
              (if _ : x.castSucc.val < k + 1 then U.1 ⟨j.val, hj⟩ ⟨x.castSucc.val, x.isLt⟩ else 0) *
                A₁.1 x.castSucc (Fin.last (k + 1))) =
              ∑ x : Fin (k + 1), U.1 ⟨j.val, hj⟩ x * A₁.1 x.castSucc (Fin.last (k + 1)) := by
            refine Finset.sum_congr rfl fun x _ => by simp [x.isLt]
          simp only [hj, ↓reduceDIte, Fin.val_last, lt_self_iff_false, zero_mul, add_zero]
          rw [hsum', hsum]
          split_ifs with hjp
          · rfl
          · simp
        · have hjq : j = q := Fin.ext (by
            have hj_lt : j.val < k + 2 := j.isLt
            have hq_val : q.val = k + 1 := by simp [q, Fin.val_last]
            omega)
          rw [hjq]
          have hjp : q ≠ p := hpq.symm
          rw [Finset.sum_eq_zero]
          · simp [hjp, hA₁_last, q]
          · intro x _
            have hnq : ¬ q.val < k + 1 := by simp [q]
            simp [hnq, x.isLt]
      have hcosh : Real.cosh θ = ‖vlast‖ := by
        rw [Real.cosh_arsinh, hs_sq]
        have : 1 + ∑ i : Fin (k + 1), ‖w i‖ ^ 2 = ‖vlast‖ ^ 2 := by linarith
        rw [this, Real.sqrt_sq hvlast_pos.le]
      have hsinh : Real.sinh θ = s := Real.sinh_arsinh s
      rw [mul_assoc]
      change ((boost θ).1 * (P₁ * A₁).1) i (Fin.last (k + 1)) = _
      simp only [Matrix.mul_apply, boost, realToQuatMat, Matrix.map_apply, boostReal,
        Matrix.of_apply, hP₁A, Quaternion.algebraMap_def]
      rw [Finset.sum_eq_add p q hpq]
      · by_cases hip : i = p <;> by_cases hiq : i = q
        · exact absurd (hip.symm.trans hiq) hpq
        · rw [hip]
          simp [hpq.symm, hcosh, hsinh]
          rw [← Quaternion.coe_mul, ← Quaternion.coe_mul, mul_comm ‖vlast‖ s]
          simp
          exact hpq
        · rw [hiq]
          simp [hpq, hpq.symm, hcosh, hsinh, q]
          have hcs : -(s * s) + ‖vlast‖ * ‖vlast‖ = 1 := by
            have : ‖vlast‖ ^ 2 - s ^ 2 = 1 := by linarith [hs_sq, hA₁norm]
            nlinarith
          have hcsq : -((s : ℍ) * (s : ℍ)) + (‖vlast‖ : ℍ) * (‖vlast‖ : ℍ) = 1 := by
            rw [← Quaternion.coe_mul, ← Quaternion.coe_mul, ← Quaternion.coe_neg, ← Quaternion.coe_add,
              hcs, Quaternion.coe_one]
          simpa using hcsq
        · have hiq' : i ≠ Fin.last (k + 1) := hiq
          simp [hip, hiq, hiq', hpq, hpq.symm]
      · rintro x _ ⟨hxp, hxq⟩
        rw [if_neg hxp, if_neg hxq, mul_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
      · intro h; exact absurd (Finset.mem_univ q) h

private instance (n : ℕ) : ConnectedSpace (Sp n) :=
  letI : PathConnectedSpace (Sp n) := ⟨⟨1⟩, fun x y => (sp_joined_one n x).symm.trans (sp_joined_one n y)⟩
  PathConnectedSpace.connectedSpace

/-! ### Module 2: Macbeath's Lemma (`CompactSpace (G ⧸ Γ)` → `Group.FG Γ`) -/

private lemma macbeath_fg {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [ConnectedSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] : Group.FG Γ := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hU_open : IsOpen (interior K) := isOpen_interior
  have h1U : (1 : G) ∈ interior K := mem_interior_iff_mem_nhds.mpr hK_nhds
  have hcov : (Set.univ : Set (G ⧸ Γ)) ⊆
      ⋃ x : G, (QuotientGroup.mk : G → G ⧸ Γ) '' ((x * ·) '' interior K) := by
    rintro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    refine Set.mem_iUnion.mpr ⟨x, x, ⟨1, h1U, mul_one x⟩, rfl⟩
  have hopen_cov : ∀ x : G,
      IsOpen ((QuotientGroup.mk : G → G ⧸ Γ) '' ((x * ·) '' interior K)) := fun x =>
    QuotientGroup.isOpenMap_coe _ ((Homeomorph.mulLeft x).isOpenMap _ hU_open)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover _ hopen_cov hcov
  let K' : Set G := K ∪ ⋃ x ∈ F, (x * ·) '' K
  have hK'_comp : IsCompact K' :=
    hK_comp.union (F.isCompact_biUnion fun x _ => hK_comp.image (continuous_const_mul x))
  let U' : Set G := interior K'
  have hU'_open : IsOpen U' := isOpen_interior
  have hU'_sub : U' ⊆ K' := interior_subset
  have h1U' : (1 : G) ∈ U' := interior_mono Set.subset_union_left h1U
  have hU'_cov : ∀ g : G, ∃ u ∈ U', ∃ γ ∈ Γ, g = u * γ := by
    intro g
    have hg : (g : G ⧸ Γ) ∈
        ⋃ x ∈ F, (QuotientGroup.mk : G → G ⧸ Γ) '' ((x * ·) '' interior K) :=
      hF (Set.mem_univ _)
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hg
    obtain ⟨x, hxF, u, ⟨y, hyU, rfl⟩, hmk⟩ := hg
    have hu_in : x * y ∈ U' := by
      have hsub : (x * ·) '' interior K ⊆ K' :=
        Set.Subset.trans (Set.image_mono interior_subset)
          (Set.Subset.trans (Set.subset_biUnion_of_mem (u := fun x => (x * ·) '' K) hxF)
            Set.subset_union_right)
      exact interior_maximal hsub ((Homeomorph.mulLeft x).isOpenMap _ hU_open) ⟨y, hyU, rfl⟩
    have hmem : (x * y)⁻¹ * g ∈ Γ := QuotientGroup.eq.mp hmk
    refine ⟨x * y, hu_in, (x * y)⁻¹ * g, hmem, by group⟩
  let C : Set G := K'⁻¹ * K'
  have hC_comp : IsCompact C := hK'_comp.inv.mul hK'_comp
  have hΓ_closed : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discrete
  have hΓC_comp : IsCompact ((Γ : Set G) ∩ C) := hC_comp.inter_left hΓ_closed
  have hS_fin : {γ : Γ | (γ : G) ∈ C}.Finite := by
    have himg : ((↑) : Γ → G) '' {γ : Γ | (γ : G) ∈ C} = (Γ : Set G) ∩ C := by
      ext g
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨γ.2, hγ⟩
      · rintro ⟨hgΓ, hgC⟩
        exact ⟨⟨g, hgΓ⟩, hgC, rfl⟩
    have hcomp_sub : IsCompact {γ : Γ | (γ : G) ∈ C} :=
      (Topology.IsInducing.subtypeVal.isCompact_iff).mpr
        (by
          change IsCompact (Subtype.val '' {γ : Γ | (γ : G) ∈ C})
          simpa only [show Subtype.val '' {γ : Γ | (γ : G) ∈ C} = (Γ : Set G) ∩ C from himg]
            using hΓC_comp)
    exact hcomp_sub.finite_of_discrete
  let S : Set Γ := {γ : Γ | (γ : G) ∈ C}
  let H : Subgroup Γ := Subgroup.closure S
  let V : Set G := ⋃ h ∈ (H : Set Γ), (· * (h : G)) '' U'
  let V' : Set G := ⋃ γ ∈ ((Set.univ : Set Γ) \ (H : Set Γ)), (· * (γ : G)) '' U'
  have hV_open : IsOpen V := isOpen_biUnion fun h _ =>
    (Homeomorph.mulRight (h : G)).isOpenMap _ hU'_open
  have hV'_open : IsOpen V' := isOpen_biUnion fun γ _ =>
    (Homeomorph.mulRight (γ : G)).isOpenMap _ hU'_open
  have hdisj : Disjoint V V' := by
    rw [Set.disjoint_left]
    intro g hgV hgV'
    simp only [V, V', Set.mem_iUnion, Set.mem_image, Set.mem_sdiff, Set.mem_univ,
      true_and, exists_prop] at hgV hgV'
    obtain ⟨h, hhH, u₁, hu₁, rfl⟩ := hgV
    obtain ⟨γ, hγnH, u₂, hu₂, hEq⟩ := hgV'
    have hmul : (h * γ⁻¹ : Γ) = u₁⁻¹ * u₂ := by
      change (h : G) * (γ : G)⁻¹ = u₁⁻¹ * u₂
      have : u₁ * (h : G) = u₂ * (γ : G) := hEq.symm
      calc (h : G) * (γ : G)⁻¹
          = u₁⁻¹ * (u₁ * (h : G)) * (γ : G)⁻¹ := by group
        _ = u₁⁻¹ * (u₂ * (γ : G)) * (γ : G)⁻¹ := by rw [this]
        _ = u₁⁻¹ * u₂ := by group
    have hmemC : ((h * γ⁻¹ : Γ) : G) ∈ C := by
      rw [hmul]
      exact Set.mul_mem_mul (Set.inv_mem_inv.mpr (hU'_sub hu₁)) (hU'_sub hu₂)
    have hmemH : h * γ⁻¹ ∈ H := Subgroup.subset_closure hmemC
    have hγH : γ ∈ H := by
      have : γ = (h * γ⁻¹)⁻¹ * h := by group
      rw [this]
      exact H.mul_mem (H.inv_mem hmemH) hhH
    exact hγnH hγH
  have hcov_all : Set.univ ⊆ V ∪ V' := by
    rintro g _
    obtain ⟨u, hu, γ, hγΓ, rfl⟩ := hU'_cov g
    by_cases hmem : (⟨γ, hγΓ⟩ : Γ) ∈ H
    · left
      exact Set.mem_biUnion hmem ⟨u, hu, rfl⟩
    · right
      exact Set.mem_biUnion ⟨Set.mem_univ _, hmem⟩ ⟨u, hu, rfl⟩
  have h1V : (Set.univ ∩ V).Nonempty :=
    ⟨1, Set.mem_univ _, Set.mem_biUnion H.one_mem ⟨1, h1U', by simp⟩⟩
  have hunivV : Set.univ ⊆ V :=
    isPreconnected_univ.subset_left_of_subset_union hV_open hV'_open hdisj hcov_all h1V
  have hHtop : H = ⊤ := by
    rw [eq_top_iff]
    intro γ _
    by_contra hγnH
    have hγV : (γ : G) ∈ V := hunivV (Set.mem_univ _)
    have hγV' : (γ : G) ∈ V' := Set.mem_biUnion ⟨Set.mem_univ _, hγnH⟩ ⟨1, h1U', by simp⟩
    exact Set.disjoint_left.mp hdisj hγV hγV'
  exact Group.fg_iff.mpr ⟨S, hHtop, hS_fin⟩

/-! ### Module 3: Faithful embedding `Sp(n) →* GL (Fin (n + 1) × Fin 4) ℝ` -/

private lemma algebra_lmul_injective : Function.Injective (Algebra.lmul ℝ ℍ) := by
  intro x y hxy
  have h1 : (Algebra.lmul ℝ ℍ x) 1 = (Algebra.lmul ℝ ℍ y) 1 :=
    congrFun (congrArg DFunLike.coe hxy) 1
  simpa using h1

private noncomputable def quatToMat : ℍ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  let b : Module.Basis (Fin 4) ℝ ℍ :=
    Module.Basis.ofEquivFun (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) (0 : ℝ) (-1 : ℝ))
  (LinearMap.toMatrixAlgEquiv b : (ℍ →ₗ[ℝ] ℍ) →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ).comp
    (Algebra.lmul ℝ ℍ)

private lemma quatToMat_injective : Function.Injective quatToMat :=
  (LinearMap.toMatrixAlgEquiv
    (Module.Basis.ofEquivFun (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) (0 : ℝ) (-1 : ℝ)))).injective.comp
    algebra_lmul_injective

private noncomputable def matQuatToReal (m : ℕ) :
    Matrix (Fin m) (Fin m) ℍ →+* Matrix (Fin m × Fin 4) (Fin m × Fin 4) ℝ where
  toFun A := Matrix.of fun p q => quatToMat (A p.1 q.1) p.2 q.2
  map_one' := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply]
    · simp [hij]
  map_mul' A B := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply]
    rw [Fintype.sum_prod_type]
  map_zero' := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp
  map_add' A B := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp

private lemma matQuatToReal_injective (m : ℕ) : Function.Injective (matQuatToReal m) := by
  intro A B hAB
  apply Matrix.ext
  intro i j
  apply quatToMat_injective
  apply Matrix.ext
  intro a b
  exact congrArg (fun M : Matrix (Fin m × Fin 4) (Fin m × Fin 4) ℝ => M (i, a) (j, b)) hAB

private noncomputable def spToUnits (n : ℕ) :
    Sp n →* (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)ˣ where
  toFun A := ⟨A.1, A⁻¹.1,
    congrArg Subtype.val (mul_inv_cancel A),
    congrArg Subtype.val (inv_mul_cancel A)⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

private noncomputable def spToGL (n : ℕ) :
    Sp n →* Matrix.GeneralLinearGroup (Fin (n + 1) × Fin 4) ℝ :=
  (Units.map (matQuatToReal (n + 1)).toMonoidHom).comp (spToUnits n)

private lemma spToGL_injective (n : ℕ) : Function.Injective (spToGL n) := by
  refine (Units.map_injective (matQuatToReal_injective (n + 1))).comp ?_
  intro A B hAB
  exact Subtype.ext (congrArg Units.val hAB)

/-! ### Module 4: Mal'cev's Theorem for finitely generated subgroups of `GL k ℝ` -/

private lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_sInf_maximal]
  intro P hP
  by_cases hbot : P = ⊥
  · subst hbot
    refine ⟨{I : Ideal ℤ | ∃ p : ℕ, Nat.Prime p ∧ I = Ideal.span {(p : ℤ)}}, ?_, ?_⟩
    · rintro I ⟨p, hp, rfl⟩
      left
      exact PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    · refine le_antisymm bot_le fun n hn => ?_
      rw [Ideal.mem_sInf] at hn
      by_contra hn0
      obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
      have hmem := hn ⟨p, hp, rfl⟩
      rw [Ideal.mem_span_singleton] at hmem
      have hdvd : p ∣ n.natAbs := Int.natCast_dvd.mp hmem
      have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn0
      have hle : p ≤ n.natAbs := Nat.le_of_dvd hpos hdvd
      omega
  · refine ⟨{P}, ?_, by simp⟩
    rintro I rfl
    left
    exact Ideal.IsPrime.isMaximal hP hbot

private lemma finite_field_of_finite_int (F : Type*) [Field F] [Module.Finite ℤ F] : Finite F := by
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · have : CharP F (ringChar F) := ringChar.charP F
    have : Fact (ringChar F).Prime := ⟨hp⟩
    let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
    have : Module.Finite (ZMod (ringChar F)) F :=
      Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar F)) F
    exact Module.finite_of_finite (ZMod (ringChar F))
  · exfalso
    have : CharP F 0 := h0 ▸ ringChar.charP F
    have : CharZero F := CharP.charP_to_charZero F
    have hint : IsIntegral ℤ ((2 : F)⁻¹) := Algebra.IsIntegral.isIntegral _
    obtain ⟨P, hPmonic, hPeval⟩ := hint
    have h2ne : (2 : F) ≠ 0 := by norm_num
    set d := P.natDegree
    have hsum : (∑ i ∈ Finset.range (d + 1), (P.coeff i : F) * ((2 : F)⁻¹) ^ i) * (2 : F) ^ d = 0 := by
      have h0' : Polynomial.eval₂ (algebraMap ℤ F) ((2 : F)⁻¹) P = 0 := hPeval
      rw [Polynomial.eval₂_eq_sum_range] at h0'
      simpa [d, h0'] using congrArg (· * (2 : F) ^ d) h0'
    rw [Finset.sum_mul, Finset.sum_range_succ] at hsum
    have hlead : (P.coeff d : F) * ((2 : F)⁻¹) ^ d * (2 : F) ^ d = (1 : ℤ) := by
      rw [show P.coeff d = 1 from hPmonic.leadingCoeff]
      simp
    have htail : (∑ i ∈ Finset.range d, (P.coeff i : F) * ((2 : F)⁻¹) ^ i * (2 : F) ^ d) =
        ((2 * ∑ i ∈ Finset.range d, P.coeff i * (2 : ℤ) ^ (d - 1 - i) : ℤ) : F) := by
      rw [Int.cast_mul, Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i < d := Finset.mem_range.mp hi
      have hpow : ((2 : F)⁻¹) ^ i * (2 : F) ^ d = (2 : F) * ((2 : F) ^ (d - 1 - i)) := by
        conv_lhs => rhs; rw [show d = i + (1 + (d - 1 - i)) by omega]
        rw [pow_add, pow_add, pow_one, ← mul_assoc, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero i h2ne), one_mul]
      rw [mul_assoc, hpow]
      push_cast
      ring
    rw [htail, hlead, ← Int.cast_add, ← Int.cast_zero (R := F)] at hsum
    have hz : 2 * (∑ i ∈ Finset.range d, P.coeff i * (2 : ℤ) ^ (d - 1 - i)) + 1 = 0 :=
      Int.cast_injective hsum
    omega

private lemma finite_quotient_of_finiteType_int {R : Type} [CommRing R] [Algebra ℤ R]
    [hftR : Algebra.FiniteType ℤ R] (m : Ideal R) [m.IsMaximal] : Finite (R ⧸ m) := by
  let _instF : Field (R ⧸ m) := Ideal.Quotient.field m
  have : IsJacobsonRing ℤ := isJacobsonRing_int
  have hftRF : Algebra.FiniteType R (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R m) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType ℤ (R ⧸ m) := Algebra.FiniteType.trans hftR hftRF
  have hmod := finite_of_finite_type_of_isJacobsonRing ℤ (R ⧸ m)
  obtain ⟨S, hS⟩ := @Module.Finite.fg_top ℤ (R ⧸ m) _ _ Algebra.toModule hmod
  have : Module.Finite ℤ (R ⧸ m) := ⟨⟨S, by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ @Submodule.span ℤ (R ⧸ m) _ _ Algebra.toModule (S : Set (R ⧸ m)) := by
      rw [hS]
      trivial
    refine @Submodule.span_induction ℤ (R ⧸ m) _ _ Algebra.toModule (S : Set (R ⧸ m))
      (fun y _ => y ∈ Submodule.span ℤ (S : Set (R ⧸ m))) ?_ ?_ ?_ ?_ x hx
    · intro y hy
      exact Submodule.subset_span hy
    · exact Submodule.zero_mem _
    · intro y z _ _ hy hz
      exact Submodule.add_mem _ hy hz
    · intro c y _ hy
      rw [@Algebra.smul_def ℤ (R ⧸ m) _ _ _ c y, eq_intCast, ← zsmul_eq_mul]
      exact Submodule.smul_mem _ c hy⟩⟩
  exact finite_field_of_finite_int (R ⧸ m)

private lemma malcev_gl {k : Type*} [Fintype k] [DecidableEq k]
    (Γ : Subgroup (GL k ℝ)) [Group.FG Γ] : Group.ResiduallyFinite Γ := by
  classical
  obtain ⟨S0, hS0_gen, hS0_fin⟩ := Group.fg_iff.mp ‹Group.FG Γ›
  let S : Set Γ := S0 ∪ Inv.inv '' S0
  have hS_fin : S.Finite := hS0_fin.union (hS0_fin.image _)
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro g hg
  have hne_mat : (g.1 : Matrix k k ℝ) ≠ 1 := by
    intro h
    apply hg
    ext i j
    exact congrFun (congrFun h i) j
  have hex : ∃ i j : k, ((g.1 : Matrix k k ℝ) - 1) i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hne_mat
    ext i j
    exact sub_eq_zero.mp (h i j)
  obtain ⟨i₀, j₀, ha⟩ := hex
  let a : ℝ := ((g.1 : Matrix k k ℝ) - 1) i₀ j₀
  let genSet : Set ℝ :=
    ({x : ℝ | ∃ s ∈ S, ∃ i j : k, x = (s.1 : Matrix k k ℝ) i j}) ∪ {a⁻¹}
  have hgen_fin : genSet.Finite := by
    refine Set.Finite.union ?_ (Set.finite_singleton _)
    have hprod : (S ×ˢ (Set.univ : Set (k × k))).Finite := hS_fin.prod Set.finite_univ
    refine (hprod.image (fun p : Γ × (k × k) => (p.1.1 : Matrix k k ℝ) p.2.1 p.2.2)).subset ?_
    rintro x ⟨s, hs, i, j, rfl⟩
    exact ⟨(s, (i, j)), ⟨hs, trivial⟩, rfl⟩
  let R := Algebra.adjoin ℤ genSet
  have hftR : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite hgen_fin
  have hmem_of_mem_S : ∀ s ∈ S, ∀ i j : k, (s.1 : Matrix k k ℝ) i j ∈ R := fun s hs i j =>
    Algebra.subset_adjoin (Or.inl ⟨s, hs, i, j, rfl⟩)
  have hmem_all : ∀ x : Γ,
      (∀ i j : k, (x.1 : Matrix k k ℝ) i j ∈ R) ∧
      (∀ i j : k, ((x⁻¹).1 : Matrix k k ℝ) i j ∈ R) := by
    intro x
    have hx : x ∈ Subgroup.closure S0 := hS0_gen.symm ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem s hs =>
      exact ⟨hmem_of_mem_S s (Or.inl hs), hmem_of_mem_S s⁻¹ (Or.inr ⟨s, hs, rfl⟩)⟩
    | one =>
      constructor <;> intro i j <;> by_cases hij : i = j <;> simp [hij]
    | mul u v _ _ ihu ihv =>
      constructor
      · intro i j
        change (∑ r : k, (u.1 : Matrix k k ℝ) i r * (v.1 : Matrix k k ℝ) r j) ∈ R
        exact R.sum_mem fun r _ => R.mul_mem (ihu.1 i r) (ihv.1 r j)
      · intro i j
        rw [mul_inv_rev]
        change (∑ r : k, ((v⁻¹).1 : Matrix k k ℝ) i r * ((u⁻¹).1 : Matrix k k ℝ) r j) ∈ R
        exact R.sum_mem fun r _ => R.mul_mem (ihv.2 i r) (ihu.2 r j)
    | inv u _ ihu =>
      exact ⟨ihu.2, by simpa using ihu.1⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have : m.IsMaximal := hm
  have hF_fin : Finite (R ⧸ m) := finite_quotient_of_finiteType_int m
  let toMatR : Γ → Matrix k k R := fun x => Matrix.of fun i j => ⟨(x.1 : Matrix k k ℝ) i j, (hmem_all x).1 i j⟩
  let invMatR : Γ → Matrix k k R := fun x => Matrix.of fun i j => ⟨((x⁻¹).1 : Matrix k k ℝ) i j, (hmem_all x).2 i j⟩
  let φ_R : Γ →* Matrix.GeneralLinearGroup k R :=
    { toFun := fun x =>
        ⟨toMatR x, invMatR x,
          by
            apply Matrix.ext
            intro i j
            apply Subtype.ext
            have h := congrArg (fun M : Matrix k k ℝ => M i j) (congrArg Units.val (mul_inv_cancel x.1))
            simp only [Units.val_mul, Units.val_one, Matrix.mul_apply, Matrix.one_apply] at h
            have hval : ((toMatR x * invMatR x) i j : ℝ) =
                ∑ r : k, (x.1 : Matrix k k ℝ) i r * ((x.1⁻¹ : GL k ℝ) : Matrix k k ℝ) r j := by
              simp only [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, toMatR, invMatR,
                Matrix.of_apply]
              exact Finset.sum_congr rfl fun _ _ => rfl
            rw [hval, h, Matrix.one_apply]
            split_ifs <;> rfl,
          by
            apply Matrix.ext
            intro i j
            apply Subtype.ext
            have h := congrArg (fun M : Matrix k k ℝ => M i j) (congrArg Units.val (inv_mul_cancel x.1))
            simp only [Units.val_mul, Units.val_one, Matrix.mul_apply, Matrix.one_apply] at h
            have hval : ((invMatR x * toMatR x) i j : ℝ) =
                ∑ r : k, ((x.1⁻¹ : GL k ℝ) : Matrix k k ℝ) i r * (x.1 : Matrix k k ℝ) r j := by
              simp only [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, toMatR, invMatR,
                Matrix.of_apply]
              exact Finset.sum_congr rfl fun _ _ => rfl
            rw [hval, h, Matrix.one_apply]
            split_ifs <;> rfl⟩
      map_one' := by
        ext i j
        by_cases hij : i = j <;> simp [toMatR, hij]
      map_mul' := fun x y => by
        ext i j
        simp [toMatR, Matrix.mul_apply] }
  let q : R →+* (R ⧸ m) := Ideal.Quotient.mk m
  let ψ : Γ →* Matrix.GeneralLinearGroup k (R ⧸ m) :=
    (Matrix.GeneralLinearGroup.map q).comp φ_R
  refine ⟨Matrix.GeneralLinearGroup k (R ⧸ m), inferInstance, inferInstance, ψ, ?_⟩
  intro hψg
  have h1 : (ψ g).val i₀ j₀ = (1 : Matrix k k (R ⧸ m)) i₀ j₀ := by
    rw [hψg]
    rfl
  have h1_mem : (1 : Matrix k k ℝ) i₀ j₀ ∈ R := by
    simp only [Matrix.one_apply]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  have ha_mem : a ∈ R := R.sub_mem ((hmem_all g).1 i₀ j₀) h1_mem
  have hainv_mem : a⁻¹ ∈ R := Algebra.subset_adjoin (Or.inr rfl)
  let aR : R := ⟨a, ha_mem⟩
  let ainvR : R := ⟨a⁻¹, hainv_mem⟩
  have ha_unit : aR * ainvR = 1 := Subtype.ext (mul_inv_cancel₀ ha)
  have hqa : q aR = 0 := by
    have h1_eq : (⟨(1 : Matrix k k ℝ) i₀ j₀, h1_mem⟩ : R) = if i₀ = j₀ then 1 else 0 := by
      ext
      simp only [Matrix.one_apply]
      split_ifs <;> rfl
    have h1' : q (⟨((g.1 : Matrix k k ℝ) i₀ j₀), (hmem_all g).1 i₀ j₀⟩ : R) =
        q (⟨(1 : Matrix k k ℝ) i₀ j₀, h1_mem⟩ : R) := by
      rw [h1_eq]
      by_cases hij : i₀ = j₀ <;>
        simpa [ψ, φ_R, toMatR, Matrix.GeneralLinearGroup.map, Matrix.one_apply, hij] using h1
    have hsub : q aR = q ⟨((g.1 : Matrix k k ℝ) i₀ j₀), (hmem_all g).1 i₀ j₀⟩ -
        q ⟨(1 : Matrix k k ℝ) i₀ j₀, h1_mem⟩ := by
      rw [← map_sub]
      congr 1
    rw [hsub, h1', sub_self]
  have hq1 : (1 : R ⧸ m) = 0 := by
    calc (1 : R ⧸ m) = q 1 := (map_one q).symm
      _ = q (aR * ainvR) := by rw [ha_unit]
      _ = q aR * q ainvR := map_mul q aR ainvR
      _ = 0 * q ainvR := by rw [hqa]
      _ = 0 := zero_mul _
  exact one_ne_zero hq1

theorem OMA.solution : type_of% @OMA.S_mo_375078.main := by
  intro n Γ hdisc hcomp
  have : DiscreteTopology Γ := hdisc
  have : CompactSpace (Sp n ⧸ Γ) := hcomp
  have : Group.FG Γ := macbeath_fg Γ
  let f := (spToGL n).comp Γ.subtype
  have hf_inj : Function.Injective f := (spToGL_injective n).comp Subtype.val_injective
  let e : Γ ≃* f.range := MulEquiv.ofBijective (f.codRestrict f.range fun x => ⟨x, rfl⟩)
    ⟨fun x y h => hf_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have : Group.FG f.range := Group.fg_of_surjective e.surjective
  have : Group.ResiduallyFinite f.range := malcev_gl f.range
  rw [Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup]
  intro g hg
  have heg : e g ≠ 1 := fun h => hg (e.injective (by simpa using h))
  obtain ⟨H, hgH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (e g) heg
  exact ⟨H.comap e.toMonoidHom, hgH⟩
