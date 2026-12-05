import OMAStatements.S_mo_361379

namespace OMA.P_mo_361379

open scoped BigOperators
open MeasureTheory

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Matrix determinant helpers -/

private lemma abs_det_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℝ) (e₁ e₂ : β ≃ α) :
    |(A.submatrix e₁ e₂).det| = |A.det| := by
  have hsub : A.submatrix e₁ e₂ = (A.submatrix (e₂.symm.trans e₁) id).submatrix e₂ e₂ := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute]
  rw [abs_mul]
  have hsign : |(↑↑(Equiv.Perm.sign (e₂.symm.trans e₁)) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (e₂.symm.trans e₁)) with h | h <;> simp [h]
  rw [hsign, one_mul]

private lemma abs_det_le_factorial_mul_pow {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    {C : ℝ} (hM : ∀ i j, |M i j| ≤ C) :
    |M.det| ≤ (k.factorial : ℝ) * C ^ k := by
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i : Fin k, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, |M (σ i) i| := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod]
        have hsign : |(↑↑(Equiv.Perm.sign σ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), ∏ _i : Fin k, C := by
        refine Finset.sum_le_sum fun σ _ => ?_
        exact Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hM (σ i) i)
    _ = (k.factorial : ℝ) * C ^ k := by
        simp [Finset.prod_const, Fintype.card_perm, Fintype.card_fin]

/-! ### Householder reflection sending a nonzero vector to the first coordinate axis -/

private lemma exists_householder {d : ℕ} (w : E (d + 1)) (hw : w ≠ 0) :
    ∃ U : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1),
      U w = ‖w‖ • EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) := by
  let e₀ : E (d + 1) := EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : E (d + 1) := (‖w‖⁻¹) • w
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hw_pos.le)]
    exact inv_mul_cancel₀ hw_pos.ne'
  by_cases hue : u = e₀
  · refine ⟨LinearIsometryEquiv.refl ℝ (E (d + 1)), ?_⟩
    change w = ‖w‖ • e₀
    rw [← hue, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
  · let a : E (d + 1) := u - e₀
    have ha_ne : a ≠ 0 := sub_ne_zero.mpr hue
    have ha_sq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha_ne)
    let c : ℝ := 2 / ‖a‖ ^ 2
    let f : E (d + 1) →ₗ[ℝ] E (d + 1) :=
      { toFun := fun x => x - (c * inner ℝ a x) • a
        map_add' := fun x y => by
          rw [inner_add_right, mul_add, add_smul]
          abel
        map_smul' := fun r x => by
          have hmul : c * (r * inner ℝ a x) = r * (c * inner ℝ a x) := by ring
          rw [real_inner_smul_right, RingHom.id_apply, hmul, mul_smul, ← smul_sub] }
    have hf_invol : ∀ x, f (f x) = x := by
      intro x
      change (x - (c * inner ℝ a x) • a) -
        (c * inner ℝ a (x - (c * inner ℝ a x) • a)) • a = x
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoef : c * (inner ℝ a x - c * inner ℝ a x * ‖a‖ ^ 2) = -(c * inner ℝ a x) := by
        dsimp only [c]
        field_simp [ha_sq_pos.ne']
        ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ x, ‖f x‖ = ‖x‖ := by
      intro x
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        change ‖x - (c * inner ℝ a x) • a‖ ^ 2 = ‖x‖ ^ 2
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right, real_inner_comm x a]
        dsimp only [c]
        field_simp [ha_sq_pos.ne']
        ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    let U : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1) :=
      { toLinearEquiv := LinearEquiv.ofInvolutive f hf_invol
        norm_map' := hf_norm }
    refine ⟨U, ?_⟩
    have ha_sq : ‖a‖ ^ 2 = 2 - 2 * inner ℝ u e₀ := by
      dsimp only [a]
      rw [norm_sub_sq_real, hu_norm, he₀_norm]
      ring
    have hau : inner ℝ a u = ‖a‖ ^ 2 / 2 := by
      have hcomm : inner ℝ e₀ u = inner ℝ u e₀ := real_inner_comm u e₀
      have h1 : inner ℝ a u = 1 - inner ℝ e₀ u := by
        dsimp only [a]
        rw [inner_sub_left, real_inner_self_eq_norm_sq, hu_norm]
        ring
      linarith
    have hUu : U u = e₀ := by
      change u - (c * inner ℝ a u) • a = e₀
      rw [hau]
      have hc : c * (‖a‖ ^ 2 / 2) = 1 := by
        dsimp only [c]
        field_simp [ha_sq_pos.ne']
      rw [hc, one_smul]
      dsimp only [a]
      abel
    have hw_eq : w = ‖w‖ • u := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    calc
      U w = U (‖w‖ • u) := by conv_lhs => rw [hw_eq]
      _ = ‖w‖ • U u := map_smul U ‖w‖ u
      _ = ‖w‖ • e₀ := by rw [hUu]

private lemma linearIsometryEquiv_abs_det_matrix {d : ℕ} (U : E d ≃ₗᵢ[ℝ] E d)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    |(Matrix.of fun i j => U (WithLp.toLp 2 (fun k => M k j)) i).det| = |M.det| := by
  let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => U (EuclideanSpace.single j (1 : ℝ)) i
  have hU_vec : ∀ (x : E d) (i : Fin d), U x i = ∑ k : Fin d, Q i k * x k := by
    intro x i
    have hx : x = ∑ k : Fin d, x k • EuclideanSpace.single k (1 : ℝ) := by
      ext j
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        PiLp.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    conv_lhs => rw [hx, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hQM : (Matrix.of fun i j => U (WithLp.toLp 2 (fun k => M k j)) i) = Q * M := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    exact hU_vec (WithLp.toLp 2 (fun k => M k j)) i
  have hQtQ : Q.transpose * Q = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    have hinner : inner ℝ (U (EuclideanSpace.single j (1 : ℝ)))
        (U (EuclideanSpace.single k (1 : ℝ))) =
        inner ℝ (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) :=
      U.inner_map_map _ _
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [dotProduct, star_trivial, PiLp.single_apply] at hinner
    have hrhs : (∑ x : Fin d, (if x = k then (1 : ℝ) else 0) * (if x = j then 1 else 0)) =
        if j = k then 1 else 0 := by
      rw [Finset.sum_eq_single k]
      · by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, Ne.symm hjk]
      · intro x _ hxk; simp [hxk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hlhs : ∑ x : Fin d, U (EuclideanSpace.single j 1) x * U (EuclideanSpace.single k 1) x =
        ∑ x : Fin d, U (EuclideanSpace.single k 1) x * U (EuclideanSpace.single j 1) x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hlhs, hinner, hrhs]
  have hQdet : |Q.det| = 1 := by
    have h1 : (Q.transpose * Q).det = 1 := by rw [hQtQ, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose] at h1
    have h2 : |Q.det| * |Q.det| = 1 := by rw [← abs_mul, h1, abs_one]
    nlinarith [abs_nonneg Q.det]
  rw [hQM, Matrix.det_mul, abs_mul, hQdet, one_mul]

/-! ### Zonotopes and their volume upper bound -/

private def zono {d m : ℕ} (v : Fin m → E d) : Set (E d) :=
  {x | ∃ t : Fin m → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ x = ∑ j, t j • v j}

private noncomputable def zonoLinMap {d m : ℕ} (v : Fin m → E d) : (Fin m → ℝ) →ₗ[ℝ] E d :=
  { toFun := fun t => ∑ j, t j • v j
    map_add' := fun t₁ t₂ => by simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun r t => by simp [Finset.smul_sum, mul_smul] }

private lemma zono_eq_image {d m : ℕ} (v : Fin m → E d) :
    zono v = zonoLinMap v '' Set.univ.pi (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
  ext x
  simp only [zono, zonoLinMap, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
    forall_true_left, LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩, fun ⟨t, ht, hx⟩ => ⟨t, ht, hx.symm⟩⟩

private lemma isCompact_zono {d m : ℕ} (v : Fin m → E d) : IsCompact (zono v) := by
  rw [zono_eq_image]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image
    (zonoLinMap v).continuous_of_finiteDimensional

private lemma convex_zono {d m : ℕ} (v : Fin m → E d) : Convex ℝ (zono v) := by
  rw [zono_eq_image]
  exact (convex_pi fun _ _ => convex_Icc (0 : ℝ) 1).linear_image (zonoLinMap v)

private noncomputable def subMat {d m : ℕ} (v : Fin m → E d) (S : Finset (Fin m)) (hS : S.card = d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => v (S.orderEmbOfFin hS j) i

private noncomputable def zonoVolBound {d m : ℕ} (v : Fin m → E d) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard d,
    if h : S.card = d then |(subMat v S h).det| else 0

private lemma zonoVolBound_nonneg {d m : ℕ} (v : Fin m → E d) : 0 ≤ zonoVolBound v := by
  unfold zonoVolBound
  refine Finset.sum_nonneg fun S _ => ?_
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

private noncomputable def splitZeroMeasEquiv (d : ℕ) : E (d + 1) ≃ᵐ ℝ × E d :=
  ((MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (d + 1)))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)))

private lemma splitZeroMeasEquiv_apply {d : ℕ} (x : E (d + 1)) :
    splitZeroMeasEquiv d x = (x 0, WithLp.toLp 2 (fun i : Fin d => x i.succ)) := by
  apply Prod.ext
  · rfl
  · ext i
    rfl

private lemma measurePreserving_splitZero (d : ℕ) :
    MeasurePreserving (splitZeroMeasEquiv d) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm volume volume :=
    PiLp.volume_preserving_ofLp (Fin (d + 1))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0)
      volume volume :=
    MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ)) 0
  have h3 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr
      (MeasurableEquiv.toLp 2 (Fin d → ℝ))) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin d))
  exact h3.comp (h2.comp h1)

private lemma measurePreserving_image_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    {s : Set α} (hs : MeasurableSet s) :
    ν (e '' s) = μ s := by
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact (he.symm e).measure_preimage hs.nullMeasurableSet

private lemma isCompact_convex_Icc {s : Set ℝ} (hc : IsCompact s) (hcv : Convex ℝ s)
    (hne : s.Nonempty) :
    s = Set.Icc (sInf s) (sSup s) := by
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨csInf_le hc.bddBelow hx, le_csSup hc.bddAbove hx⟩
  · exact hcv.ordConnected.out (hc.sInf_mem hne) (hc.sSup_mem hne)

private lemma volume_zono_zero_dim {m : ℕ} (v : Fin m → E 0) :
    volume (zono v) = ENNReal.ofReal (zonoVolBound v) := by
  have hz : zono v = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    refine ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    exact Subsingleton.elim _ _
  rw [hz]
  have hvol : (volume : Measure (E 0)) Set.univ = 1 := by
    have he : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).symm volume volume :=
      PiLp.volume_preserving_ofLp (Fin 0)
    have hpre : (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).symm ⁻¹' (Set.univ : Set (Fin 0 → ℝ)) =
        Set.univ := rfl
    rw [← hpre, he.measure_preimage MeasurableSet.univ.nullMeasurableSet]
    have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
    rw [hpi, show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
      Measure.pi_pi]
    simp
  have hbound : zonoVolBound v = 1 := by
    unfold zonoVolBound
    rw [Finset.powersetCard_zero, Finset.sum_singleton]
    simp [subMat]
  rw [hvol, hbound, ENNReal.ofReal_one]

private lemma volume_zono_zero_gens {d : ℕ} (v : Fin 0 → E (d + 1)) :
    volume (zono v) = ENNReal.ofReal (zonoVolBound v) := by
  have hz : zono v = {0} := by
    ext x
    simp [zono]
  have hbound : zonoVolBound v = 0 := by
    unfold zonoVolBound
    have hempty : (Finset.univ : Finset (Fin 0)).powersetCard (d + 1) = ∅ := by
      rw [Finset.powersetCard_eq_empty]
      simp
    rw [hempty, Finset.sum_empty]
  have hvol : volume ({0} : Set (E (d + 1))) = 0 := by
    have he := PiLp.volume_preserving_toLp (Fin (d + 1))
    have himg : ({0} : Set (E (d + 1))) =
        (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)) ''
          Set.univ.pi (fun _ : Fin (d + 1) => Set.Icc (0 : ℝ) 0) := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
        forall_true_left]
      constructor
      · intro hx
        refine ⟨0, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩
        ext i
        simp [hx]
      · rintro ⟨y, hy, rfl⟩
        ext i
        have := hy i
        simp [le_antisymm this.2 this.1]
    rw [himg, measurePreserving_image_eq _ he
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
    rw [show (volume : Measure (Fin (d + 1) → ℝ)) = Measure.pi (fun _ => volume) from rfl,
      Measure.pi_pi]
    simp
  rw [hz, hvol, hbound, ENNReal.ofReal_zero]

private lemma sum_filter_not_last_eq {d m : ℕ} (v : Fin (m + 1) → E (d + 1)) :
    ∑ S ∈ ((Finset.univ : Finset (Fin (m + 1))).powersetCard (d + 1)).filter
        (fun S => Fin.last m ∉ S),
        (if h : S.card = d + 1 then |(subMat v S h).det| else 0) =
      zonoVolBound (fun j : Fin m => v j.castSucc) := by
  unfold zonoVolBound
  symm
  refine Finset.sum_bij (fun T _ => T.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
  · intro T hT
    have hTcard : T.card = d + 1 := (Finset.mem_powersetCard.mp hT).2
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by simp [hTcard]⟩, ?_⟩
    simp [Fin.castSucc_ne_last]
  · intro T₁ _ T₂ _ heq
    ext j
    have hmem : Fin.castSucc j ∈ T₁.map Fin.castSuccEmb ↔
        Fin.castSucc j ∈ T₂.map Fin.castSuccEmb := by rw [heq]
    simpa using hmem
  · intro S hS
    obtain ⟨hSp, hnot⟩ := Finset.mem_filter.mp hS
    have hScard : S.card = d + 1 := (Finset.mem_powersetCard.mp hSp).2
    let T : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => Fin.castSucc j ∈ S)
    have hmap : T.map Fin.castSuccEmb = S := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, T,
        Fin.castSuccEmb_apply]
      refine Fin.lastCases ?_ (fun j => ?_) x
      · constructor
        · rintro ⟨y, _, hy⟩; exact absurd hy (Fin.castSucc_ne_last y)
        · intro h; exact absurd h hnot
      · constructor
        · rintro ⟨y, hy, heq⟩; rwa [← Fin.castSucc_injective m heq]
        · intro hj; exact ⟨j, hj, rfl⟩
    refine ⟨T, ?_, hmap⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hcard : T.card = (T.map Fin.castSuccEmb).card := (Finset.card_map _).symm
    rw [hcard, hmap, hScard]
  · intro T hT
    have hTcard : T.card = d + 1 := (Finset.mem_powersetCard.mp hT).2
    let S : Finset (Fin (m + 1)) := T.map Fin.castSuccEmb
    have hScard : S.card = d + 1 := by simp [S, hTcard]
    rw [dif_pos hTcard, dif_pos hScard]
    let fCol : Fin (d + 1) → S := fun j =>
      ⟨Fin.castSucc (T.orderEmbOfFin hTcard j),
        Finset.mem_map.mpr ⟨T.orderEmbOfFin hTcard j, T.orderEmbOfFin_mem hTcard j, rfl⟩⟩
    have hfCol_inj : Function.Injective fCol := fun a b hab =>
      (T.orderEmbOfFin hTcard).injective (Fin.castSucc_injective m (congrArg Subtype.val hab))
    have hfCol_bij : Function.Bijective fCol := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hfCol_inj, by rw [Fintype.card_fin, Fintype.card_coe, hScard]⟩
    let eCol : Fin (d + 1) ≃ Fin (d + 1) :=
      (Equiv.ofBijective fCol hfCol_bij).trans (S.orderIsoOfFin hScard).toEquiv.symm
    have hmat : subMat (fun j : Fin m => v j.castSucc) T hTcard =
        (subMat v S hScard).submatrix (Equiv.refl _) eCol := by
      ext i j
      simp only [subMat, Matrix.of_apply, Matrix.submatrix_apply, Equiv.refl_apply, eCol,
        Equiv.trans_apply, Equiv.ofBijective_apply, fCol]
      change (v (Fin.castSucc (T.orderEmbOfFin hTcard j))).ofLp i =
        (v (((S.orderIsoOfFin hScard) ((S.orderIsoOfFin hScard).symm _)).1)).ofLp i
      simp
    rw [hmat, abs_det_submatrix_equiv]

private lemma zonoVolBound_snoc_zero {d m : ℕ} (v : Fin (m + 1) → E (d + 1))
    (hw : v (Fin.last m) = 0) :
    zonoVolBound v = zonoVolBound (fun j : Fin m => v j.castSucc) := by
  unfold zonoVolBound
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun S => Fin.last m ∈ S)]
  have hzero : ∑ S ∈ ((Finset.univ : Finset (Fin (m + 1))).powersetCard (d + 1)).filter
      (fun S => Fin.last m ∈ S),
      (if h : S.card = d + 1 then |(subMat v S h).det| else 0) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    obtain ⟨hSp, hlast⟩ := Finset.mem_filter.mp hS
    have hcard : S.card = d + 1 := (Finset.mem_powersetCard.mp hSp).2
    rw [dif_pos hcard]
    let j₀ : Fin (d + 1) := (S.orderIsoOfFin hcard).symm ⟨Fin.last m, hlast⟩
    have hj₀ : S.orderEmbOfFin hcard j₀ = Fin.last m := by
      change ((S.orderIsoOfFin hcard) j₀ : Fin (m + 1)) = Fin.last m
      simp [j₀]
    have hcol : ∀ i : Fin (d + 1), subMat v S hcard i j₀ = 0 := by
      intro i
      simp [subMat, hj₀, hw]
    have hdet : (subMat v S hcard).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero j₀ hcol
    rw [hdet, abs_zero]
  rw [hzero, zero_add]
  exact sum_filter_not_last_eq v

private lemma zonoVolBound_snoc_householder {d m : ℕ} (v : Fin (m + 1) → E (d + 1))
    (U : E (d + 1) ≃ₗᵢ[ℝ] E (d + 1))
    (hUw : U (v (Fin.last m)) = ‖v (Fin.last m)‖ • EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) :
    zonoVolBound v =
      zonoVolBound (fun j : Fin m => v j.castSucc) +
        ‖v (Fin.last m)‖ *
          zonoVolBound (fun j : Fin m => WithLp.toLp 2 (fun i : Fin d => U (v j.castSucc) i.succ)) := by
  let vproj : Fin m → E d := fun j => WithLp.toLp 2 (fun i : Fin d => U (v j.castSucc) i.succ)
  let w : E (d + 1) := v (Fin.last m)
  unfold zonoVolBound
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun S => Fin.last m ∈ S), add_comm]
  congr 1
  · exact sum_filter_not_last_eq v
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun T _ => insert (Fin.last m) (T.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
    · intro T hT
      have hTcard : T.card = d := (Finset.mem_powersetCard.mp hT).2
      have hnot : Fin.last m ∉ T.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hTcard]
    · intro T₁ _ T₂ _ heq
      ext j
      have hmem : Fin.castSucc j ∈ insert (Fin.last m) (T₁.map Fin.castSuccEmb) ↔
          Fin.castSucc j ∈ insert (Fin.last m) (T₂.map Fin.castSuccEmb) := by rw [heq]
      simpa [Fin.castSucc_ne_last] using hmem
    · intro S hS
      obtain ⟨hSp, hlast⟩ := Finset.mem_filter.mp hS
      have hScard : S.card = d + 1 := (Finset.mem_powersetCard.mp hSp).2
      let T : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => Fin.castSucc j ∈ S)
      have hmap : insert (Fin.last m) (T.map Fin.castSuccEmb) = S := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          T, Fin.castSuccEmb_apply]
        refine Fin.lastCases ?_ (fun j => ?_) x
        · simp [hlast]
        · constructor
          · rintro (h | ⟨y, hy, heq⟩)
            · exact absurd h (Fin.castSucc_ne_last j)
            · rwa [← Fin.castSucc_injective m heq]
          · intro hj; exact Or.inr ⟨j, hj, rfl⟩
      have hnot : Fin.last m ∉ T.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      have hTcard : T.card = d := by
        have h1 : (insert (Fin.last m) (T.map Fin.castSuccEmb)).card = d + 1 := by
          rw [hmap, hScard]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at h1
        omega
      refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, hmap⟩
    · intro T hT
      have hTcard : T.card = d := (Finset.mem_powersetCard.mp hT).2
      have hnot : Fin.last m ∉ T.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      let S : Finset (Fin (m + 1)) := insert (Fin.last m) (T.map Fin.castSuccEmb)
      have hScard : S.card = d + 1 := by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hTcard]
      have hlast : Fin.last m ∈ S := Finset.mem_insert_self _ _
      rw [dif_pos hTcard, dif_pos hScard]
      -- Build bijection Fin (d + 1) ≃ S putting Fin.last m at index 0
      let f0 : Fin (d + 1) → S :=
        Fin.cases ⟨Fin.last m, hlast⟩ fun j =>
          ⟨Fin.castSucc (T.orderEmbOfFin hTcard j),
            Finset.mem_insert_of_mem
              (Finset.mem_map.mpr ⟨T.orderEmbOfFin hTcard j, T.orderEmbOfFin_mem hTcard j, rfl⟩)⟩
      have hf0_inj : Function.Injective f0 := by
        intro a b
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
        · intro _; rfl
        · intro h
          have hval := congrArg Subtype.val h
          simp [f0] at hval
          exact absurd hval.symm (Fin.castSucc_ne_last _)
        · intro h
          have hval := congrArg Subtype.val h
          simp [f0] at hval
        · intro h
          have hval := congrArg Subtype.val h
          simp only [f0, Fin.cases_succ] at hval
          congr 1
          exact (T.orderEmbOfFin hTcard).injective (Fin.castSucc_injective m hval)
      have hf0_bij : Function.Bijective f0 := by
        rw [Fintype.bijective_iff_injective_and_card]
        exact ⟨hf0_inj, by rw [Fintype.card_fin, Fintype.card_coe, hScard]⟩
      let eCol : Fin (d + 1) ≃ Fin (d + 1) :=
        (Equiv.ofBijective f0 hf0_bij).trans (S.orderIsoOfFin hScard).toEquiv.symm
      let M₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
        (subMat v S hScard).submatrix (Equiv.refl _) eCol
      have hM₁_det : |M₁.det| = |(subMat v S hScard).det| :=
        abs_det_submatrix_equiv (subMat v S hScard) (Equiv.refl _) eCol
      let M₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
        Matrix.of fun i j => U (WithLp.toLp 2 (fun k => M₁ k j)) i
      have hM₂_det : |M₂.det| = |M₁.det| := linearIsometryEquiv_abs_det_matrix U M₁
      have hM₁_col0 : WithLp.toLp 2 (fun k => M₁ k 0) = w := by
        ext k
        simp only [M₁, Matrix.submatrix_apply, Equiv.refl_apply, subMat, Matrix.of_apply, eCol,
          Equiv.trans_apply, Equiv.ofBijective_apply, f0, Fin.cases_zero]
        change (v (((S.orderIsoOfFin hScard)
          ((S.orderIsoOfFin hScard).symm ⟨Fin.last m, hlast⟩)).1)).ofLp k = w.ofLp k
        simp [w]
      have hM₁_colS : ∀ j : Fin d,
          WithLp.toLp 2 (fun k => M₁ k j.succ) = v (Fin.castSucc (T.orderEmbOfFin hTcard j)) := by
        intro j
        ext k
        simp only [M₁, Matrix.submatrix_apply, Equiv.refl_apply, subMat, Matrix.of_apply, eCol,
          Equiv.trans_apply, Equiv.ofBijective_apply, f0, Fin.cases_succ]
        change (v (((S.orderIsoOfFin hScard)
          ((S.orderIsoOfFin hScard).symm
            ⟨Fin.castSucc (T.orderEmbOfFin hTcard j), _⟩)).1)).ofLp k = _
        simp
      have hM₂_det_eq : M₂.det = ‖w‖ * (subMat vproj T hTcard).det := by
        rw [Matrix.det_succ_column_zero]
        rw [Finset.sum_eq_single (0 : Fin (d + 1))]
        · have h00 : M₂ 0 0 = ‖w‖ := by
            change (U (WithLp.toLp 2 (fun k => M₁ k 0))).ofLp 0 = ‖w‖
            rw [hM₁_col0, hUw]
            simp [w]
          have hsubM : M₂.submatrix (0 : Fin (d + 1)).succAbove Fin.succ = subMat vproj T hTcard := by
            ext i j
            simp only [Matrix.submatrix_apply, Fin.succAbove_zero, M₂, Matrix.of_apply, hM₁_colS,
              subMat, vproj]
          rw [h00, hsubM]
          simp
        · intro i _ hi0
          have hi_zero : M₂ i 0 = 0 := by
            change (U (WithLp.toLp 2 (fun k => M₁ k 0))).ofLp i = 0
            rw [hM₁_col0, hUw]
            simp [hi0]
          simp [hi_zero]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      rw [← hM₁_det, ← hM₂_det, hM₂_det_eq, abs_mul, abs_of_nonneg (norm_nonneg w)]

private theorem volume_zono_le :
    ∀ (m d : ℕ) (v : Fin m → E d), volume (zono v) ≤ ENNReal.ofReal (zonoVolBound v) := by
  intro m
  induction m with
  | zero =>
    intro d v
    cases d with
    | zero => exact (volume_zono_zero_dim v).le
    | succ d => exact (volume_zono_zero_gens v).le
  | succ m ih =>
    intro d v
    cases d with
    | zero => exact (volume_zono_zero_dim v).le
    | succ d =>
      let v' : Fin m → E (d + 1) := fun j => v j.castSucc
      let w : E (d + 1) := v (Fin.last m)
      by_cases hw : w = 0
      · have hz : zono v = zono v' := by
          ext x
          constructor
          · rintro ⟨t, ht, rfl⟩
            refine ⟨fun j => t j.castSucc, fun j => ht j.castSucc, ?_⟩
            rw [Fin.sum_univ_castSucc]
            simp [v', w, hw]
          · rintro ⟨t, ht, rfl⟩
            refine ⟨Fin.snoc t 0, ?_, ?_⟩
            · intro j
              refine Fin.lastCases ?_ (fun k => ?_) j
              · simp [Fin.snoc_last]
              · simpa [Fin.snoc_castSucc] using ht k
            · rw [Fin.sum_univ_castSucc]
              simp [v', w, hw, Fin.snoc_castSucc]
        rw [hz, zonoVolBound_snoc_zero v hw]
        exact ih (d + 1) v'
      · obtain ⟨U, hUw⟩ := exists_householder w hw
        let vproj : Fin m → E d := fun j => WithLp.toLp 2 (fun i : Fin d => U (v j.castSucc) i.succ)
        let φ : E (d + 1) ≃ᵐ ℝ × E d :=
          U.toHomeomorph.toMeasurableEquiv.trans (splitZeroMeasEquiv d)
        have hφ_mp : MeasurePreserving φ volume volume :=
          (measurePreserving_splitZero d).comp U.measurePreserving
        have hφ_apply : ∀ x : E (d + 1),
            φ x = (U x 0, WithLp.toLp 2 (fun i : Fin d => U x i.succ)) := fun x => by
          simpa [φ] using splitZeroMeasEquiv_apply (U x)
        have hφ_cont : Continuous φ := by
          have : (φ : E (d + 1) → ℝ × E d) =
              fun x => (U x 0, WithLp.toLp 2 (fun i : Fin d => U x i.succ)) :=
            funext hφ_apply
          rw [this]
          refine Continuous.prodMk ?_ ?_
          · exact ((EuclideanSpace.proj (0 : Fin (d + 1))).continuous).comp U.continuous
          · exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
              (continuous_pi fun i => ((EuclideanSpace.proj i.succ).continuous).comp U.continuous)
        let φLin : E (d + 1) →ₗ[ℝ] ℝ × E d :=
          { toFun := φ
            map_add' := fun x y => by
              rw [hφ_apply, hφ_apply, hφ_apply]
              ext <;> simp [map_add]
            map_smul' := fun r x => by
              rw [hφ_apply, hφ_apply]
              ext <;> simp [map_smul] }
        let K : Set (ℝ × E d) := φ '' zono v'
        let K' : Set (ℝ × E d) := φ '' zono v
        have hK_compact : IsCompact K := (isCompact_zono v').image hφ_cont
        have hK'_compact : IsCompact K' := (isCompact_zono v).image hφ_cont
        have hK_convex : Convex ℝ K := (convex_zono v').linear_image φLin
        have hK_meas : MeasurableSet K := hK_compact.measurableSet
        have hK'_meas : MeasurableSet K' := hK'_compact.measurableSet
        have hvol_v : volume (zono v) = volume K' :=
          (measurePreserving_image_eq φ hφ_mp (isCompact_zono v).measurableSet).symm
        have hvol_v' : volume (zono v') = volume K :=
          (measurePreserving_image_eq φ hφ_mp (isCompact_zono v').measurableSet).symm
        have hφw : φ w = (‖w‖, 0) := by
          rw [hφ_apply, hUw]
          apply Prod.ext
          · simp
          · ext i
            simp
        have hK'_eq : ∀ y : E d,
            (fun s : ℝ => (s, y)) ⁻¹' K' =
              {s : ℝ | ∃ s₀ ∈ (fun s : ℝ => (s, y)) ⁻¹' K,
                ∃ t ∈ Set.Icc (0 : ℝ) 1, s = s₀ + t * ‖w‖} := by
          intro y
          ext s
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, K', K, Set.mem_image]
          constructor
          · rintro ⟨x, ⟨t, ht, rfl⟩, hx⟩
            let x' : E (d + 1) := ∑ j : Fin m, t j.castSucc • v' j
            have hx_eq : ∑ j : Fin (m + 1), t j • v j = x' + t (Fin.last m) • w := by
              rw [Fin.sum_univ_castSucc]
            rw [hx_eq] at hx
            have hlin : φ (x' + t (Fin.last m) • w) = φ x' + t (Fin.last m) • φ w := by
              change φLin (x' + t (Fin.last m) • w) = φLin x' + t (Fin.last m) • φLin w
              rw [map_add, map_smul]
            rw [hlin, hφw] at hx
            have h1 : (φ x').1 + t (Fin.last m) * ‖w‖ = s := by
              have := congrArg Prod.fst hx
              simpa [smul_eq_mul] using this
            have h2 : (φ x').2 = y := by
              have := congrArg Prod.snd hx
              simpa using this
            refine ⟨(φ x').1, ⟨x', ⟨fun j => t j.castSucc, fun j => ht j.castSucc, rfl⟩,
              Prod.ext rfl h2⟩, t (Fin.last m), ht (Fin.last m), h1.symm⟩
          · rintro ⟨s₀, ⟨x', ⟨t', ht', rfl⟩, hx'⟩, t₀, ht₀, rfl⟩
            refine ⟨(∑ j : Fin m, t' j • v' j) + t₀ • w, ?_, ?_⟩
            · refine ⟨Fin.snoc t' t₀, ?_, ?_⟩
              · intro j
                refine Fin.lastCases ?_ (fun k => ?_) j
                · simpa [Fin.snoc_last] using ht₀
                · simpa [Fin.snoc_castSucc] using ht' k
              · rw [Fin.sum_univ_castSucc]
                simp [v', w, Fin.snoc_castSucc, Fin.snoc_last]
            · have hlin : φ ((∑ j : Fin m, t' j • v' j) + t₀ • w) =
                  φ (∑ j : Fin m, t' j • v' j) + t₀ • φ w := by
                change φLin _ = φLin _ + t₀ • φLin _
                rw [map_add, map_smul]
              rw [hlin, hx', hφw]
              ext <;> simp [smul_eq_mul]
        have hslice_vol : ∀ y : E d,
            volume ((fun s : ℝ => (s, y)) ⁻¹' K') =
              volume ((fun s : ℝ => (s, y)) ⁻¹' K) +
                (Prod.snd '' K).indicator (fun _ => ENNReal.ofReal ‖w‖) y := by
          intro y
          let sl := (fun s : ℝ => (s, y)) ⁻¹' K
          let sl' := (fun s : ℝ => (s, y)) ⁻¹' K'
          have hsl'_eq : sl' = {s : ℝ | ∃ s₀ ∈ sl, ∃ t ∈ Set.Icc (0 : ℝ) 1, s = s₀ + t * ‖w‖} :=
            hK'_eq y
          by_cases hy : y ∈ Prod.snd '' K
          · rw [Set.indicator_of_mem hy]
            have hne : sl.Nonempty := by
              obtain ⟨⟨s₀, y'⟩, hmem, rfl⟩ := hy
              exact ⟨s₀, hmem⟩
            have hsl_compact : IsCompact sl := by
              have hcl : IsClosed sl :=
                hK_compact.isClosed.preimage (continuous_id.prodMk continuous_const)
              have hsub : sl ⊆ Prod.fst '' K := fun s hs => ⟨(s, y), hs, rfl⟩
              exact (hK_compact.image continuous_fst).of_isClosed_subset hcl hsub
            have hsl_convex : Convex ℝ sl := by
              intro a ha b hb u v hu hv huv
              have hmem := hK_convex ha hb hu hv huv
              have h2 : u • y + v • y = y := by rw [← add_smul, huv, one_smul]
              simpa [sl, Set.mem_preimage, Prod.smul_mk, Prod.mk_add_mk, h2] using hmem
            let a : ℝ := sInf sl
            let b : ℝ := sSup sl
            have hsl_Icc : sl = Set.Icc a b :=
              isCompact_convex_Icc hsl_compact hsl_convex hne
            have hab : a ≤ b :=
              csInf_le hsl_compact.bddBelow (hsl_compact.sSup_mem hne)
            have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
            have hsl'_Icc : sl' = Set.Icc a (b + ‖w‖) := by
              rw [hsl'_eq, hsl_Icc]
              ext s
              simp only [Set.mem_ofPred_eq, Set.mem_Icc]
              constructor
              · rintro ⟨s₀, ⟨ha, hb⟩, t, ⟨ht0, ht1⟩, rfl⟩
                exact ⟨by nlinarith, by nlinarith⟩
              · rintro ⟨ha, hb⟩
                by_cases hsb : s ≤ b
                · exact ⟨s, ⟨ha, hsb⟩, 0, ⟨le_rfl, zero_le_one⟩, by ring⟩
                · push Not at hsb
                  refine ⟨b, ⟨hab, le_rfl⟩, (s - b) / ‖w‖, ?_, ?_⟩
                  · exact ⟨div_nonneg (by linarith) hw_pos.le,
                      (div_le_one hw_pos).mpr (by linarith)⟩
                  · field_simp [hw_pos.ne']; ring
            change volume sl' = volume sl + ENNReal.ofReal ‖w‖
            rw [hsl'_Icc, hsl_Icc, Real.volume_Icc, Real.volume_Icc,
              show b + ‖w‖ - a = (b - a) + ‖w‖ by ring,
              ENNReal.ofReal_add (by linarith) hw_pos.le]
          · rw [Set.indicator_of_notMem hy, add_zero]
            have hsl_empty : sl = ∅ := by
              ext s
              simp only [Set.mem_empty_iff_false, iff_false]
              intro hs
              exact hy ⟨(s, y), hs, rfl⟩
            have hsl'_empty : sl' = ∅ := by
              rw [hsl'_eq, hsl_empty]
              ext s
              simp
            change volume sl' = volume sl
            rw [hsl'_empty, hsl_empty]
        have hproj_eq : Prod.snd '' K = zono vproj := by
          let sndLin : (ℝ × E d) →ₗ[ℝ] E d := LinearMap.snd ℝ ℝ (E d)
          let projLin : E (d + 1) →ₗ[ℝ] E d := sndLin.comp φLin
          have hproj_apply : ∀ j : Fin m, projLin (v' j) = vproj j := fun j => by
            change (φ (v' j)).2 = vproj j
            rw [hφ_apply]
          ext y
          simp only [K, Set.mem_image, zono, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨_, ⟨x, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
            refine ⟨t, ht, ?_⟩
            change projLin (∑ j : Fin m, t j • v' j) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, hproj_apply]
          · rintro ⟨t, ht, rfl⟩
            refine ⟨φ (∑ j : Fin m, t j • v' j), ⟨∑ j : Fin m, t j • v' j, ⟨t, ht, rfl⟩, rfl⟩, ?_⟩
            change projLin (∑ j : Fin m, t j • v' j) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, hproj_apply]
        have hproj_meas : MeasurableSet (Prod.snd '' K) :=
          (hK_compact.image continuous_snd).measurableSet
        have hvol_K' : volume K' = volume K + ENNReal.ofReal ‖w‖ * volume (zono vproj) := by
          rw [show (volume : Measure (ℝ × E d)) = volume.prod volume from rfl,
            Measure.prod_apply_symm hK'_meas, Measure.prod_apply_symm hK_meas]
          simp_rw [hslice_vol]
          rw [lintegral_add_right _ (measurable_const.indicator hproj_meas),
            lintegral_indicator_const hproj_meas, hproj_eq]
        rw [hvol_v, hvol_K', ← hvol_v']
        calc
          volume (zono v') + ENNReal.ofReal ‖w‖ * volume (zono vproj)
            ≤ ENNReal.ofReal (zonoVolBound v') +
                ENNReal.ofReal ‖w‖ * ENNReal.ofReal (zonoVolBound vproj) :=
              add_le_add (ih (d + 1) v')
                (mul_le_mul_right (ih d vproj) _)
          _ = ENNReal.ofReal (zonoVolBound v' + ‖w‖ * zonoVolBound vproj) := by
              rw [← ENNReal.ofReal_mul (norm_nonneg w),
                ← ENNReal.ofReal_add (zonoVolBound_nonneg v')
                  (mul_nonneg (norm_nonneg w) (zonoVolBound_nonneg vproj))]
          _ = ENNReal.ofReal (zonoVolBound v) := by
              rw [zonoVolBound_snoc_householder v U hUw]

/-! ### Splitting subsets of `Fin (n + n)` and bounding individual determinants -/

private def leftPart {n : ℕ} (S : Finset (Fin (n + n))) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => Fin.castAdd n j ∈ S)

private def rightPart {n : ℕ} (S : Finset (Fin (n + n))) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => Fin.natAdd n i ∈ S)

private lemma card_leftPart_add_rightPart {n : ℕ} (S : Finset (Fin (n + n))) :
    (leftPart S).card + (rightPart S).card = S.card := by
  have hdisj : Disjoint ((leftPart S).map (Fin.castAddEmb n))
      ((rightPart S).map (Fin.natAddEmb n)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨j, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨i, _, hi⟩
    have := congrArg Fin.val hi
    simp at this
    omega
  have hunion : ((leftPart S).map (Fin.castAddEmb n)) ∪
      ((rightPart S).map (Fin.natAddEmb n)) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      leftPart, rightPart, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    refine Fin.addCases (fun j => ?_) (fun i => ?_) x
    · constructor
      · rintro (⟨j', hj', heq⟩ | ⟨i', _, heq⟩)
        · have := Fin.castAdd_injective n n heq; subst this; exact hj'
        · have := congrArg Fin.val heq; simp at this; omega
      · intro hj; exact Or.inl ⟨j, hj, rfl⟩
    · constructor
      · rintro (⟨j', _, heq⟩ | ⟨i', hi', heq⟩)
        · have := congrArg Fin.val heq; simp at this; omega
        · have := Fin.natAdd_injective n n heq; subst this; exact hi'
      · intro hi; exact Or.inr ⟨i, hi, rfl⟩
  conv_rhs => rw [← hunion]
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma sum_powersetCard_left_factorial_le (n : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin (n + n))).powersetCard n,
      (leftPart S).card.factorial ≤ 2 ^ n * n.factorial := by
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Fin (n + n))).powersetCard n,
      (leftPart S).card ∈ Finset.range (n + 1) := by
    intro S hS
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hcard : S.card = n := (Finset.mem_powersetCard.mp hS).2
    have hsc := card_leftPart_add_rightPart S
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ k ∈ Finset.range (n + 1),
      ∑ S ∈ ((Finset.univ : Finset (Fin (n + n))).powersetCard n).filter
        (fun S => (leftPart S).card = k), (leftPart S).card.factorial =
      n.choose k * n.choose (n - k) * k.factorial := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2]),
      Finset.sum_const, smul_eq_mul]
    congr 1
    have hcard_eq :
        (((Finset.univ : Finset (Fin (n + n))).powersetCard n).filter
          (fun S => (leftPart S).card = k)).card =
        (((Finset.univ : Finset (Fin n)).powersetCard k) ×ˢ
          ((Finset.univ : Finset (Fin n)).powersetCard (n - k))).card := by
      refine Finset.card_bij (fun S _ => (leftPart S, rightPart S)) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSp, hlk⟩ := Finset.mem_filter.mp hS
        have hSc : S.card = n := (Finset.mem_powersetCard.mp hSp).2
        have hsc := card_leftPart_add_rightPart S
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        exact ⟨⟨Finset.subset_univ _, hlk⟩, ⟨Finset.subset_univ _, by dsimp only; omega⟩⟩
      · intro S₁ _ S₂ _ heq
        have hL : leftPart S₁ = leftPart S₂ := congrArg Prod.fst heq
        have hR : rightPart S₁ = rightPart S₂ := congrArg Prod.snd heq
        ext x
        refine Fin.addCases (fun j => ?_) (fun i => ?_) x
        · have : j ∈ leftPart S₁ ↔ j ∈ leftPart S₂ := by rw [hL]
          simpa [leftPart] using this
        · have : i ∈ rightPart S₁ ↔ i ∈ rightPart S₂ := by rw [hR]
          simpa [rightPart] using this
      · intro ⟨J, I⟩ hJI
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hJI
        let S : Finset (Fin (n + n)) := J.map (Fin.castAddEmb n) ∪ I.map (Fin.natAddEmb n)
        have hdisj : Disjoint (J.map (Fin.castAddEmb n)) (I.map (Fin.natAddEmb n)) := by
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          rcases Finset.mem_map.mp hx₁ with ⟨j, _, rfl⟩
          rcases Finset.mem_map.mp hx₂ with ⟨i, _, hi⟩
          have := congrArg Fin.val hi; simp at this; omega
        have hleftS : leftPart S = J := by
          ext j
          simp only [leftPart, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
          constructor
          · rintro (⟨j', hj', heq⟩ | ⟨i', _, heq⟩)
            · have := Fin.castAdd_injective n n heq; subst this; exact hj'
            · have := congrArg Fin.val heq; simp at this; omega
          · intro hj; exact Or.inl ⟨j, hj, rfl⟩
        have hrightS : rightPart S = I := by
          ext i
          simp only [rightPart, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
          constructor
          · rintro (⟨j', _, heq⟩ | ⟨i', hi', heq⟩)
            · have := congrArg Fin.val heq; simp at this; omega
            · have := Fin.natAdd_injective n n heq; subst this; exact hi'
          · intro hi; exact Or.inr ⟨i, hi, rfl⟩
        refine ⟨S, ?_, Prod.ext hleftS hrightS⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, by rw [hleftS, hJI.1.2]⟩
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hJI.1.2, hJI.2.2]
        omega
    rw [hcard_eq, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_fin]
  rw [Finset.sum_congr rfl hfiber]
  calc
    ∑ k ∈ Finset.range (n + 1), n.choose k * n.choose (n - k) * k.factorial
      ≤ ∑ k ∈ Finset.range (n + 1), n.choose k * n.factorial := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Nat.choose_symm hkn, mul_assoc]
        apply Nat.mul_le_mul_left
        have hfact : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
          Nat.choose_mul_factorial_mul_factorial hkn
        have hpos : 1 ≤ (n - k).factorial := Nat.factorial_pos _
        calc
          n.choose k * k.factorial = n.choose k * k.factorial * 1 := (mul_one _).symm
          _ ≤ n.choose k * k.factorial * (n - k).factorial := Nat.mul_le_mul_left _ hpos
          _ = n.factorial := hfact
    _ = (∑ k ∈ Finset.range (n + 1), n.choose k) * n.factorial := by
        rw [Finset.sum_mul]
    _ = 2 ^ n * n.factorial := by
        rw [Nat.sum_range_choose]

private lemma det_subMat_append_std_le {n : ℕ} {M C : ℝ} {N : Fin n → ℝ} {r : Fin n → ℤ}
    {A : Matrix (Fin n) (Fin n) ℤ}
    (hM : 1 ≤ M) (hC_ge : 1 ≤ C)
    (hN : ∀ i, M ≤ N i) (hr : ∀ i, M ≤ (r i : ℝ))
    (hA : ∀ i j, (|A i j| : ℝ) ≤ C)
    (S : Finset (Fin (n + n))) (hcard : S.card = n) :
    let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (A i j : ℝ) * N j / (r i : ℝ)
    let v : Fin (n + n) → E n :=
      Fin.addCases (fun j : Fin n => WithLp.toLp 2 (fun i => T i j))
        (fun i : Fin n => EuclideanSpace.single i (1 : ℝ))
    |(subMat v S hcard).det| ≤
      ((leftPart S).card.factorial : ℝ) * (C ^ n * ∏ i : Fin n, N i / M) := by
  intro T v
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hN_pos : ∀ i, 0 < N i := fun i => lt_of_lt_of_le hM_pos (hN i)
  have hr_pos : ∀ i, (0 : ℝ) < (r i : ℝ) := fun i => lt_of_lt_of_le hM_pos (hr i)
  let J := leftPart S
  let I := rightPart S
  let k := J.card
  have hsplit_card : J.card + I.card = n := (card_leftPart_add_rightPart S).trans hcard
  have hIc_card : Iᶜ.card = k := by
    have := Finset.card_compl I
    rw [Fintype.card_fin] at this
    omega
  have hJ_card : J.card = k := rfl
  have hkn : k ≤ n := by omega
  -- Reindex rows by Fin k ⊕ I (mapping to Iᶜ and I) and columns by Fin k ⊕ I (mapping to J and I in S)
  let fRow : Fin k ⊕ I → Fin n :=
    Sum.elim (fun a => Iᶜ.orderEmbOfFin hIc_card a) (fun i => i.1)
  have hfRow_inj : Function.Injective fRow := by
    intro x y hxy
    rcases x with a | i <;> rcases y with b | j
    · exact congrArg Sum.inl ((Iᶜ.orderEmbOfFin hIc_card).injective hxy)
    · exfalso
      have ha : Iᶜ.orderEmbOfFin hIc_card a ∈ Iᶜ := Iᶜ.orderEmbOfFin_mem hIc_card a
      rw [Finset.mem_compl] at ha
      have heq : Iᶜ.orderEmbOfFin hIc_card a = j.1 := hxy
      exact ha (heq ▸ j.2)
    · exfalso
      have hb : Iᶜ.orderEmbOfFin hIc_card b ∈ Iᶜ := Iᶜ.orderEmbOfFin_mem hIc_card b
      rw [Finset.mem_compl] at hb
      have heq : Iᶜ.orderEmbOfFin hIc_card b = i.1 := hxy.symm
      exact hb (heq ▸ i.2)
    · exact congrArg Sum.inr (Subtype.ext hxy)
  have hfRow_bij : Function.Bijective fRow := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hfRow_inj, by simp [Fintype.card_sum, Fintype.card_coe]; omega⟩
  let eRow : Fin k ⊕ I ≃ Fin n := Equiv.ofBijective fRow hfRow_bij
  let fColS : Fin k ⊕ I → S :=
    Sum.elim
      (fun a => ⟨Fin.castAdd n (J.orderEmbOfFin hJ_card a),
        (Finset.mem_filter.mp (J.orderEmbOfFin_mem hJ_card a)).2⟩)
      (fun i => ⟨Fin.natAdd n i.1, (Finset.mem_filter.mp i.2).2⟩)
  have hfColS_inj : Function.Injective fColS := by
    intro x y hxy
    rcases x with a | i <;> rcases y with b | j
    · have hv := congrArg Subtype.val hxy
      exact congrArg Sum.inl ((J.orderEmbOfFin hJ_card).injective (Fin.castAdd_injective n n hv))
    · exfalso
      have hv := congrArg (fun p => (p.1 : Fin (n + n)).val) hxy
      simp [fColS] at hv
      omega
    · exfalso
      have hv := congrArg (fun p => (p.1 : Fin (n + n)).val) hxy
      simp [fColS] at hv
      omega
    · have hv := congrArg Subtype.val hxy
      exact congrArg Sum.inr (Subtype.ext (Fin.natAdd_injective n n hv))
  have hfColS_bij : Function.Bijective fColS := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hfColS_inj, by simp [Fintype.card_sum, Fintype.card_coe, hcard]; omega⟩
  let eCol : Fin k ⊕ I ≃ Fin n :=
    (Equiv.ofBijective fColS hfColS_bij).trans (S.orderIsoOfFin hcard).toEquiv.symm
  let B : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun a b => T (Iᶜ.orderEmbOfFin hIc_card a) (J.orderEmbOfFin hJ_card b)
  let Cmat : Matrix I (Fin k) ℝ :=
    Matrix.of fun i b => T i.1 (J.orderEmbOfFin hJ_card b)
  have hcol : ∀ col : Fin k ⊕ I, S.orderEmbOfFin hcard (eCol col) = (fColS col).1 := fun col => by
    change ((S.orderIsoOfFin hcard) ((S.orderIsoOfFin hcard).symm (fColS col))).1 = (fColS col).1
    simp
  have hblock : (subMat v S hcard).submatrix eRow eCol = Matrix.fromBlocks B 0 Cmat 1 := by
    ext row col
    rcases row with a | i <;> rcases col with b | j
    · simp only [Matrix.submatrix_apply, subMat, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, B,
        hcol, eRow, Equiv.ofBijective_apply, fRow, fColS, Sum.elim_inl]
      simp [v]
    · simp only [Matrix.submatrix_apply, subMat, Matrix.of_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, hcol, eRow, Equiv.ofBijective_apply, fRow, fColS, Sum.elim_inl,
        Sum.elim_inr]
      have hne : Iᶜ.orderEmbOfFin hIc_card a ≠ j.1 := by
        intro h
        have ha := Finset.mem_compl.mp (Iᶜ.orderEmbOfFin_mem hIc_card a)
        exact ha (h ▸ j.2)
      dsimp only [v]
      rw [Fin.addCases_right]
      simp [hne]
    · simp only [Matrix.submatrix_apply, subMat, Matrix.of_apply, Matrix.fromBlocks_apply₂₁,
        Cmat, hcol, eRow, Equiv.ofBijective_apply, fRow, fColS, Sum.elim_inl, Sum.elim_inr]
      simp [v]
    · simp only [Matrix.submatrix_apply, subMat, Matrix.of_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, hcol, eRow, Equiv.ofBijective_apply, fRow, fColS, Sum.elim_inr]
      dsimp only [v]
      rw [Fin.addCases_right]
      by_cases hij : i = j
      · subst hij; simp
      · have hval : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        simp [hij, hval]
  have hdet_eq : |(subMat v S hcard).det| = |B.det| := by
    rw [← abs_det_submatrix_equiv (subMat v S hcard) eRow eCol, hblock,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [hdet_eq]
  let A_sub : Matrix (Fin k) (Fin k) ℝ :=
    Matrix.of fun a b => (A (Iᶜ.orderEmbOfFin hIc_card a) (J.orderEmbOfFin hJ_card b) : ℝ)
  have hB_fac : B = Matrix.diagonal (fun a => (r (Iᶜ.orderEmbOfFin hIc_card a) : ℝ)⁻¹) *
      A_sub * Matrix.diagonal (fun b => N (J.orderEmbOfFin hJ_card b)) := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [B, A_sub, T, Matrix.of_apply]
    ring
  have hB_det : |B.det| =
      ((∏ b : Fin k, N (J.orderEmbOfFin hJ_card b)) /
        (∏ a : Fin k, (r (Iᶜ.orderEmbOfFin hIc_card a) : ℝ))) * |A_sub.det| := by
    rw [hB_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
    have h1 : ∏ a : Fin k, |(r (Iᶜ.orderEmbOfFin hIc_card a) : ℝ)⁻¹| =
        (∏ a : Fin k, (r (Iᶜ.orderEmbOfFin hIc_card a) : ℝ))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun a _ => abs_of_pos (inv_pos.mpr (hr_pos _))
    have h2 : ∏ b : Fin k, |N (J.orderEmbOfFin hJ_card b)| =
        ∏ b : Fin k, N (J.orderEmbOfFin hJ_card b) :=
      Finset.prod_congr rfl fun b _ => abs_of_pos (hN_pos _)
    rw [h1, h2]
    ring
  rw [hB_det]
  have hAsub_det : |A_sub.det| ≤ (k.factorial : ℝ) * C ^ k := by
    refine abs_det_le_factorial_mul_pow A_sub fun a b => ?_
    simpa [A_sub, Int.cast_abs] using hA (Iᶜ.orderEmbOfFin hIc_card a) (J.orderEmbOfFin hJ_card b)
  have hCk : C ^ k ≤ C ^ n := pow_le_pow_right₀ hC_ge hkn
  have hprodJ : ∏ b : Fin k, N (J.orderEmbOfFin hJ_card b) = ∏ j ∈ J, N j := by
    refine Finset.prod_bij (fun b _ => J.orderEmbOfFin hJ_card b)
      (fun b _ => J.orderEmbOfFin_mem hJ_card b)
      (fun _ _ _ _ h => (J.orderEmbOfFin hJ_card).injective h)
      (fun j hj => ⟨(J.orderIsoOfFin hJ_card).symm ⟨j, hj⟩, Finset.mem_univ _, by
        change ((J.orderIsoOfFin hJ_card) ((J.orderIsoOfFin hJ_card).symm ⟨j, hj⟩)).1 = j
        simp⟩)
      (fun _ _ => rfl)
  have hprodIc : ∏ a : Fin k, (r (Iᶜ.orderEmbOfFin hIc_card a) : ℝ) = ∏ i ∈ Iᶜ, (r i : ℝ) := by
    refine Finset.prod_bij (fun a _ => Iᶜ.orderEmbOfFin hIc_card a)
      (fun a _ => Iᶜ.orderEmbOfFin_mem hIc_card a)
      (fun _ _ _ _ h => (Iᶜ.orderEmbOfFin hIc_card).injective h)
      (fun i hi => ⟨(Iᶜ.orderIsoOfFin hIc_card).symm ⟨i, hi⟩, Finset.mem_univ _, by
        change ((Iᶜ.orderIsoOfFin hIc_card) ((Iᶜ.orderIsoOfFin hIc_card).symm ⟨i, hi⟩)).1 = i
        simp⟩)
      (fun _ _ => rfl)
  have hratio :
      (∏ j ∈ J, N j) / (∏ i ∈ Iᶜ, (r i : ℝ)) ≤ ∏ i : Fin n, N i / M := by
    have hr_prod_pos : 0 < ∏ i ∈ Iᶜ, (r i : ℝ) :=
      Finset.prod_pos fun i _ => hr_pos i
    have hMn_pos : 0 < M ^ n := pow_pos hM_pos n
    have hJc_ge : M ^ Jᶜ.card ≤ ∏ j ∈ Jᶜ, N j := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hM_pos.le) (fun j _ => hN j)
    have hIc_ge : M ^ Iᶜ.card ≤ ∏ i ∈ Iᶜ, (r i : ℝ) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hM_pos.le) (fun i _ => hr i)
    have hJ_prod_nonneg : 0 ≤ ∏ j ∈ J, N j :=
      Finset.prod_nonneg fun j _ => (hN_pos j).le
    have hJc_card : Jᶜ.card + Iᶜ.card = n := by
      have := Finset.card_compl J
      rw [Fintype.card_fin] at this
      omega
    have hprod_div : (∏ i : Fin n, N i / M) = (∏ i : Fin n, N i) / M ^ n := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    rw [hprod_div]
    have hmul : (∏ j ∈ J, N j) * M ^ n ≤ (∏ i : Fin n, N i) * (∏ i ∈ Iᶜ, (r i : ℝ)) := by
      calc
        (∏ j ∈ J, N j) * M ^ n
          = (∏ j ∈ J, N j) * (M ^ Jᶜ.card * M ^ Iᶜ.card) := by rw [← pow_add, hJc_card]
        _ ≤ (∏ j ∈ J, N j) * ((∏ j ∈ Jᶜ, N j) * (∏ i ∈ Iᶜ, (r i : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hJ_prod_nonneg
            exact mul_le_mul hJc_ge hIc_ge (pow_nonneg hM_pos.le _)
              (Finset.prod_nonneg fun j _ => (hN_pos j).le)
        _ = ((∏ j ∈ J, N j) * (∏ j ∈ Jᶜ, N j)) * (∏ i ∈ Iᶜ, (r i : ℝ)) := by ring
        _ = (∏ i : Fin n, N i) * (∏ i ∈ Iᶜ, (r i : ℝ)) := by
            rw [Finset.prod_mul_prod_compl]
    exact (div_le_div_iff₀ hr_prod_pos hMn_pos).mpr hmul
  rw [hprodJ, hprodIc]
  have hC_nonneg : 0 ≤ C := le_trans zero_le_one hC_ge
  have hratio_nonneg : 0 ≤ (∏ j ∈ J, N j) / (∏ i ∈ Iᶜ, (r i : ℝ)) :=
    div_nonneg (Finset.prod_nonneg fun j _ => (hN_pos j).le)
      (Finset.prod_nonneg fun i _ => (hr_pos i).le)
  have hprod_nonneg : 0 ≤ ∏ i : Fin n, N i / M :=
    Finset.prod_nonneg fun i _ => div_nonneg (hN_pos i).le hM_pos.le
  calc
    ((∏ j ∈ J, N j) / (∏ i ∈ Iᶜ, (r i : ℝ))) * |A_sub.det|
      ≤ ((∏ j ∈ J, N j) / (∏ i ∈ Iᶜ, (r i : ℝ))) * ((k.factorial : ℝ) * C ^ k) :=
        mul_le_mul_of_nonneg_left hAsub_det hratio_nonneg
    _ ≤ (∏ i : Fin n, N i / M) * ((k.factorial : ℝ) * C ^ n) := by
        refine mul_le_mul hratio ?_
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC_nonneg _)) hprod_nonneg
        exact mul_le_mul_of_nonneg_left hCk (Nat.cast_nonneg _)
    _ = (k.factorial : ℝ) * (C ^ n * ∏ i : Fin n, N i / M) := by ring

/-! ### Main proof -/

theorem main_proof : type_of% @OMA.S_mo_361379.main := by
  intro n M C N r A b hn hM hN hr hA hdet
  -- Step 1: Positivity and 1 ≤ C
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hN_pos : ∀ i, 0 < N i := fun i => lt_of_lt_of_le hM_pos (hN i)
  have hr_pos : ∀ i, (0 : ℝ) < (r i : ℝ) := fun i => lt_of_lt_of_le hM_pos (hr i)
  have hC_ge : 1 ≤ C := by
    have hAne : ∃ i j : Fin n, A i j ≠ 0 := by
      by_contra h
      push Not at h
      have hA0 : A = 0 := by ext i j; exact h i j
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact hdet (by rw [hA0, Matrix.det_zero])
    obtain ⟨i, j, hij⟩ := hAne
    have h1 : (1 : ℤ) ≤ |A i j| := Int.one_le_abs hij
    have h1r : (1 : ℝ) ≤ (|A i j| : ℝ) := by exact_mod_cast h1
    exact le_trans h1r (hA i j)
  have hC_nonneg : 0 ≤ C := le_trans zero_le_one hC_ge
  -- Step 2: Reduce S ∩ L to lattice points Z_pts inside a parallelotope P
  let A_R : Matrix (Fin n) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (A i j : ℝ) * N j / (r i : ℝ)
  let c : Fin n → ℝ := fun i => (A_R.mulVec N + b) i / (r i : ℝ)
  let SL : Set (Fin n → ℝ) :=
    {v : Fin n → ℝ | (∀ i, N i < v i ∧ v i ≤ 2 * N i) ∧
      ∀ i, ∃ z : ℤ, (A_R.mulVec v + b) i = r i * z}
  let P : Set (Fin n → ℝ) :=
    {x : Fin n → ℝ | ∃ t : Fin n → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ x = T.mulVec t + c}
  let Zpts : Set (Fin n → ℤ) := {z : Fin n → ℤ | (fun i => (z i : ℝ)) ∈ P}
  have hZpts_fin : Zpts.Finite := by
    let B : Fin n → ℤ := fun i => ⌈|c i| + ∑ j : Fin n, |T i j|⌉
    have hsub : Zpts ⊆ Set.univ.pi (fun i => Set.Icc (-B i) (B i)) := by
      intro z hz
      obtain ⟨t, ht, hxt⟩ := hz
      intro i _
      have hxi : (z i : ℝ) = (∑ j : Fin n, T i j * t j) + c i := by
        have := congrFun hxt i
        simpa [Matrix.mulVec, dotProduct] using this
      have habs : |(z i : ℝ)| ≤ |c i| + ∑ j : Fin n, |T i j| := by
        rw [hxi, add_comm]
        calc
          |c i + ∑ j : Fin n, T i j * t j|
            ≤ |c i| + |∑ j : Fin n, T i j * t j| := abs_add_le _ _
          _ ≤ |c i| + ∑ j : Fin n, |T i j * t j| :=
              add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
          _ ≤ |c i| + ∑ j : Fin n, |T i j| := by
              refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
              rw [abs_mul, abs_of_nonneg (ht j).1]
              exact mul_le_of_le_one_right (abs_nonneg _) (ht j).2
      have hle : |(z i : ℝ)| ≤ (B i : ℝ) := le_trans habs (Int.le_ceil _)
      have hlr := abs_le.mp hle
      exact ⟨by exact_mod_cast hlr.1, by exact_mod_cast hlr.2⟩
    have hfin_pi : (Set.univ.pi (fun i => Set.Icc (-B i) (B i))).Finite :=
      Set.Finite.pi fun i => Set.finite_Icc (-B i) (B i)
    exact hfin_pi.subset hsub
  have hA_R_det : A_R.det ≠ 0 := by
    have hmap : A_R.det = ((A.det : ℤ) : ℝ) :=
      ((Int.castRingHom ℝ).map_det A).symm
    rw [hmap]
    exact Int.cast_ne_zero.mpr hdet
  have hA_R_inj : Function.Injective A_R.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    exact IsUnit.mk0 _ hA_R_det
  -- Map SL injectively into Zpts
  have hncard_le : SL.ncard ≤ Zpts.ncard := by
    classical
    let f : (Fin n → ℝ) → (Fin n → ℤ) := fun v i =>
      if h : ∃ z : ℤ, (A_R.mulVec v + b) i = (r i : ℝ) * (z : ℝ) then h.choose else 0
    have hf_spec : ∀ v ∈ SL, ∀ i, (A_R.mulVec v + b) i = (r i : ℝ) * (f v i : ℝ) := by
      intro v hv i
      have hi : ∃ z : ℤ, (A_R.mulVec v + b) i = (r i : ℝ) * (z : ℝ) := hv.2 i
      dsimp only [f]
      rw [dif_pos hi]
      exact hi.choose_spec
    have hf_mem : ∀ v ∈ SL, f v ∈ Zpts := by
      intro v hv
      refine ⟨fun j => (v j - N j) / N j, fun j => ?_, ?_⟩
      · have hNj := hN_pos j
        have hvj := hv.1 j
        exact ⟨div_nonneg (by linarith) hNj.le, (div_le_one hNj).mpr (by linarith)⟩
      · ext i
        have hri := (hr_pos i).ne'
        have hfeq := hf_spec v hv i
        have hzi : (f v i : ℝ) = (A_R.mulVec v + b) i / (r i : ℝ) := by
          field_simp [hri]; linarith
        rw [hzi]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, T, c, Matrix.of_apply, A_R,
          Matrix.map_apply]
        have hsum : ∑ j : Fin n, (A i j : ℝ) * v j =
            (∑ j : Fin n, (A i j : ℝ) * N j * ((v j - N j) / N j)) +
            ∑ j : Fin n, (A i j : ℝ) * N j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hNj := (hN_pos j).ne'
          field_simp [hNj]
          ring
        rw [hsum, add_assoc, add_div, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
    have hf_inj : Set.InjOn f SL := by
      intro v₁ hv₁ v₂ hv₂ heq
      apply hA_R_inj
      ext i
      have h1 := hf_spec v₁ hv₁ i
      have h2 := hf_spec v₂ hv₂ i
      rw [heq] at h1
      have h3 : (A_R.mulVec v₁ + b) i = (A_R.mulVec v₂ + b) i := h1.trans h2.symm
      simpa [Pi.add_apply] using h3
    exact Set.ncard_le_ncard_of_injOn f hf_mem hf_inj hZpts_fin
  -- Step 3: Blichfeldt unit-cube packing in Fin n → ℝ, then transfer to E n
  let v : Fin (n + n) → E n :=
    Fin.addCases (fun j : Fin n => WithLp.toLp 2 (fun i => T i j))
      (fun i : Fin n => EuclideanSpace.single i (1 : ℝ))
  let zonoPi : Set (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm '' zono v
  let cube : (Fin n → ℤ) → Set (Fin n → ℝ) :=
    fun z => Set.univ.pi (fun i => Set.Ico (z i : ℝ) ((z i : ℝ) + 1))
  have hcube_disj : Set.PairwiseDisjoint (hZpts_fin.toFinset : Set (Fin n → ℤ)) cube := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    ext i
    have h1 := hx₁ i (Set.mem_univ i)
    have h2 := hx₂ i (Set.mem_univ i)
    have hlt1 : z₁ i < z₂ i + 1 := by exact_mod_cast (lt_of_le_of_lt h1.1 h2.2)
    have hlt2 : z₂ i < z₁ i + 1 := by exact_mod_cast (lt_of_le_of_lt h2.1 h1.2)
    omega
  have hcube_vol : ∀ z : Fin n → ℤ, volume (cube z) = 1 := by
    intro z
    rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ => volume) from rfl,
      Measure.pi_pi]
    simp [Real.volume_Ico]
  have hcube_sub : ∀ z ∈ hZpts_fin.toFinset, cube z ⊆ (fun y => c + y) '' zonoPi := by
    intro z hz x hx
    have hzP : (fun i => (z i : ℝ)) ∈ P := hZpts_fin.mem_toFinset.mp hz
    obtain ⟨t, ht, hxt⟩ := hzP
    let u : Fin n → ℝ := fun i => x i - (z i : ℝ)
    have hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
      have hxi := hx i (Set.mem_univ i)
      exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
    refine ⟨T.mulVec t + u, ?_, ?_⟩
    · refine ⟨WithLp.toLp 2 (T.mulVec t + u), ?_, rfl⟩
      refine ⟨Fin.addCases t u, ?_, ?_⟩
      · intro idx
        refine Fin.addCases (fun j => ?_) (fun i => ?_) idx
        · dsimp only; rw [Fin.addCases_left]; exact ht j
        · dsimp only; rw [Fin.addCases_right]; exact hu i
      · ext i
        rw [Fin.sum_univ_add, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_sum]
        simp only [Pi.add_apply, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          v, Fin.addCases_left, Fin.addCases_right, Matrix.mulVec, dotProduct,
          PiLp.single_apply]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
    · ext i
      have hzi : (z i : ℝ) = (T.mulVec t) i + c i := by
        simpa [Pi.add_apply] using congrFun hxt i
      simp only [Pi.add_apply, u]
      linarith
  have hZpts_vol : (Zpts.ncard : ENNReal) ≤ volume (zono v) := by
    have hcard_eq : Zpts.ncard = hZpts_fin.toFinset.card :=
      Set.ncard_eq_toFinset_card Zpts hZpts_fin
    rw [hcard_eq]
    have hsum : (hZpts_fin.toFinset.card : ENNReal) =
        volume (⋃ z ∈ hZpts_fin.toFinset, cube z) := by
      rw [measure_biUnion_finset hcube_disj (fun z _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
      simp [hcube_vol]
    rw [hsum]
    have hunion_sub : (⋃ z ∈ hZpts_fin.toFinset, cube z) ⊆ (fun y => c + y) '' zonoPi :=
      Set.iUnion₂_subset hcube_sub
    have htrans : volume ((fun y => c + y) '' zonoPi) = volume zonoPi := by
      have himg : (fun y => c + y) '' zonoPi = (fun y => (-c) + y) ⁻¹' zonoPi := by
        ext x
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa using hy
        · intro hx; exact ⟨(-c) + x, hx, by simp⟩
      rw [himg, MeasureTheory.measure_preimage_add]
    have htoLp : volume zonoPi = volume (zono v) :=
      measurePreserving_image_eq (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
        (PiLp.volume_preserving_ofLp (Fin n)) (isCompact_zono v).measurableSet
    calc
      volume (⋃ z ∈ hZpts_fin.toFinset, cube z)
        ≤ volume ((fun y => c + y) '' zonoPi) := measure_mono hunion_sub
      _ = volume zonoPi := htrans
      _ = volume (zono v) := htoLp
  -- Step 4: Apply the zonotope volume upper bound
  have hZpts_bound : (Zpts.ncard : ℝ) ≤ zonoVolBound v := by
    have hle : ENNReal.ofReal (Zpts.ncard : ℝ) ≤ ENNReal.ofReal (zonoVolBound v) := by
      rw [ENNReal.ofReal_natCast]
      exact le_trans hZpts_vol (volume_zono_le (n + n) n v)
    exact (ENNReal.ofReal_le_ofReal_iff (zonoVolBound_nonneg v)).mp hle
  -- Step 5: Bound zonoVolBound v term-by-term and sum
  have hzono_le : zonoVolBound v ≤ 2 ^ n * n.factorial * C ^ n * ∏ i : Fin n, N i / M := by
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin (n + n))).powersetCard n,
        (if h : S.card = n then |(subMat v S h).det| else 0) ≤
          ((leftPart S).card.factorial : ℝ) * (C ^ n * ∏ i : Fin n, N i / M) := by
      intro S hS
      have hcard : S.card = n := (Finset.mem_powersetCard.mp hS).2
      rw [dif_pos hcard]
      exact det_subMat_append_std_le hM hC_ge hN hr hA S hcard
    have hfact_sum :
        (∑ S ∈ (Finset.univ : Finset (Fin (n + n))).powersetCard n,
          ((leftPart S).card.factorial : ℝ)) ≤ (2 ^ n * n.factorial : ℝ) := by
      have hnat := sum_powersetCard_left_factorial_le n
      exact_mod_cast hnat
    have hpos_factor : 0 ≤ C ^ n * ∏ i : Fin n, N i / M :=
      mul_nonneg (pow_nonneg hC_nonneg _)
        (Finset.prod_nonneg fun i _ => div_nonneg (hN_pos i).le hM_pos.le)
    calc
      zonoVolBound v
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin (n + n))).powersetCard n,
            ((leftPart S).card.factorial : ℝ) * (C ^ n * ∏ i : Fin n, N i / M) :=
          Finset.sum_le_sum hterm
      _ = (∑ S ∈ (Finset.univ : Finset (Fin (n + n))).powersetCard n,
            ((leftPart S).card.factorial : ℝ)) * (C ^ n * ∏ i : Fin n, N i / M) := by
          rw [Finset.sum_mul]
      _ ≤ (2 ^ n * n.factorial : ℝ) * (C ^ n * ∏ i : Fin n, N i / M) :=
          mul_le_mul_of_nonneg_right hfact_sum hpos_factor
      _ = 2 ^ n * n.factorial * C ^ n * ∏ i : Fin n, N i / M := by ring
  calc
    ((SL.ncard : ℕ) : ℝ) ≤ (Zpts.ncard : ℝ) := by exact_mod_cast hncard_le
    _ ≤ zonoVolBound v := hZpts_bound
    _ ≤ 2 ^ n * n.factorial * C ^ n * ∏ i : Fin n, N i / M := hzono_le

end OMA.P_mo_361379

theorem OMA.solution : type_of% @OMA.S_mo_361379.main :=
  OMA.P_mo_361379.main_proof
