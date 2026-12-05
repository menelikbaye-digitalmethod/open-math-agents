import OMAStatements.S_mo_249207

open OMA.S_mo_249207
open Filter Topology MeasureTheory
open scoped ZeroAtInfty

noncomputable section

private abbrev I01 : Type := Set.Icc (0 : ℝ) 1
private abbrev Cantor : Type := ℕ → Bool

/-! ### Section 1: Complemented subspaces and Pełczyński decomposition -/

private def BanachComplemented (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Prop :=
  ∃ (i : A →L[ℝ] B) (r : B →L[ℝ] A), r.comp i = ContinuousLinearMap.id ℝ A

private lemma BanachComplemented.trans {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (h1 : BanachComplemented A B) (h2 : BanachComplemented B C) : BanachComplemented A C := by
  rcases h1 with ⟨i1, r1, hr1⟩
  rcases h2 with ⟨i2, r2, hr2⟩
  refine ⟨i2.comp i1, r1.comp r2, ?_⟩
  ext a
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  have h2' : r2 (i2 (i1 a)) = i1 a := DFunLike.congr_fun hr2 (i1 a)
  rw [h2']
  exact DFunLike.congr_fun hr1 a

private lemma BanachComplemented.of_equiv {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃L[ℝ] B) : BanachComplemented A B :=
  ⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap, by ext a; simp⟩

private def continuousMapEquivOfHomeomorph {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (h : X ≃ₜ Y) : C(X, ℝ) ≃L[ℝ] C(Y, ℝ) :=
  let hsymmC : C(Y, X) := ⟨h.symm, h.symm.continuous⟩
  let hC : C(X, Y) := ⟨h, h.continuous⟩
  let toLin : C(X, ℝ) →ₗ[ℝ] C(Y, ℝ) :=
    { toFun := fun f => f.comp hsymmC
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  let invLin : C(Y, ℝ) →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun g => g.comp hC
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  { toFun := toLin
    invFun := invLin
    map_add' := toLin.map_add
    map_smul' := toLin.map_smul
    left_inv := fun f => by ext x; simp [toLin, invLin, hsymmC, hC]
    right_inv := fun g => by ext y; simp [toLin, invLin, hsymmC, hC]
    continuous_toFun := (toLin.mkContinuous 1 fun f => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro y
      exact ContinuousMap.norm_coe_le_norm f (h.symm y)).continuous
    continuous_invFun := (invLin.mkContinuous 1 fun g => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
      intro x
      exact ContinuousMap.norm_coe_le_norm g (h x)).continuous }

private def complementedEquivProd {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (i : A →L[ℝ] B) (r : B →L[ℝ] A) (hri : r.comp i = ContinuousLinearMap.id ℝ A) :
    B ≃L[ℝ] (A × LinearMap.ker r.toLinearMap) :=
  have hri' : ∀ a, r (i a) = a := fun a => DFunLike.congr_fun hri a
  { toFun := fun b =>
      (r b, ⟨b - i (r b), by
        change r (b - i (r b)) = 0
        rw [map_sub, hri' (r b), sub_self]⟩)
    invFun := fun p => i p.1 + p.2.1
    map_add' := fun b₁ b₂ => by
      apply Prod.ext
      · exact map_add r b₁ b₂
      · apply Subtype.ext
        change b₁ + b₂ - i (r (b₁ + b₂)) = (b₁ - i (r b₁)) + (b₂ - i (r b₂))
        rw [map_add, map_add]
        abel
    map_smul' := fun c b => by
      apply Prod.ext
      · exact map_smul r c b
      · apply Subtype.ext
        change c • b - i (r (c • b)) = c • (b - i (r b))
        rw [map_smul, map_smul, smul_sub]
    left_inv := fun b => by
      change i (r b) + (b - i (r b)) = b
      abel
    right_inv := fun ⟨a, ⟨k, hk⟩⟩ => by
      have hrk : r k = 0 := hk
      apply Prod.ext
      · change r (i a + k) = a
        rw [map_add, hri' a, hrk, add_zero]
      · apply Subtype.ext
        change i a + k - i (r (i a + k)) = k
        rw [map_add, hri' a, hrk, add_zero]
        abel
    continuous_toFun := by
      refine Continuous.prodMk r.continuous ?_
      exact (continuous_id.sub (i.continuous.comp r.continuous)).subtype_mk _
    continuous_invFun :=
      (i.continuous.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd) }

private lemma cocompact_nat_eq_atTop : (cocompact ℕ : Filter ℕ) = atTop := by
  apply le_antisymm
  · intro s hs
    rw [mem_atTop_sets] at hs
    rcases hs with ⟨n, hn⟩
    rw [mem_cocompact]
    refine ⟨Set.Iio n, (Set.finite_lt_nat n).isCompact, ?_⟩
    intro k hk
    exact hn k (by simpa [Set.mem_Iio] using hk)
  · intro s hs
    rw [mem_cocompact] at hs
    rcases hs with ⟨K, hK, hKs⟩
    have hKfin : K.Finite := hK.finite_of_discrete
    by_cases hne : K.Nonempty
    · obtain ⟨M, hM⟩ := hKfin.bddAbove
      rw [mem_atTop_sets]
      refine ⟨M + 1, fun n hn => hKs ?_⟩
      intro hnK
      have := hM hnK
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Set.compl_empty] at hKs
      exact Filter.univ_mem' fun a => hKs (Set.mem_univ a)

private lemma zeroAtInfty_norm_apply_le {E : Type*} [NormedAddCommGroup E]
    (f : C₀(ℕ, E)) (n : ℕ) : ‖f n‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_coe_le_norm f.toBCF n

private lemma zeroAtInfty_norm_le {E : Type*} [NormedAddCommGroup E]
    {f : C₀(ℕ, E)} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, ‖f n‖ ≤ C) : ‖f‖ ≤ C :=
  (BoundedContinuousFunction.norm_le hC).mpr h

private def c0Congr {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃L[ℝ] B) :
    C₀(ℕ, A) ≃L[ℝ] C₀(ℕ, B) :=
  let toLin : C₀(ℕ, A) →ₗ[ℝ] C₀(ℕ, B) :=
    { toFun := fun f =>
        { toFun := fun n => e (f n)
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            have h := (e.continuous.tendsto 0).comp f.zero_at_infty'
            rw [map_zero] at h
            exact h }
      map_add' := fun f₁ f₂ => by ext n; exact map_add e (f₁ n) (f₂ n)
      map_smul' := fun c f => by ext n; exact map_smul e c (f n) }
  let invLin : C₀(ℕ, B) →ₗ[ℝ] C₀(ℕ, A) :=
    { toFun := fun g =>
        { toFun := fun n => e.symm (g n)
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            have h := (e.symm.continuous.tendsto 0).comp g.zero_at_infty'
            rw [map_zero] at h
            exact h }
      map_add' := fun g₁ g₂ => by ext n; exact map_add e.symm (g₁ n) (g₂ n)
      map_smul' := fun c g => by ext n; exact map_smul e.symm c (g n) }
  { toFun := toLin
    invFun := invLin
    map_add' := toLin.map_add
    map_smul' := toLin.map_smul
    left_inv := fun f => by ext n; exact e.symm_apply_apply (f n)
    right_inv := fun g => by ext n; exact e.apply_symm_apply (g n)
    continuous_toFun := (toLin.mkContinuous ‖e.toContinuousLinearMap‖ fun f =>
      zeroAtInfty_norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun n =>
        (e.toContinuousLinearMap.le_opNorm (f n)).trans
          (mul_le_mul_of_nonneg_left (zeroAtInfty_norm_apply_le f n) (norm_nonneg _))).continuous
    continuous_invFun := (invLin.mkContinuous ‖e.symm.toContinuousLinearMap‖ fun g =>
      zeroAtInfty_norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun n =>
        (e.symm.toContinuousLinearMap.le_opNorm (g n)).trans
          (mul_le_mul_of_nonneg_left (zeroAtInfty_norm_apply_le g n) (norm_nonneg _))).continuous }

private def c0Prod (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    C₀(ℕ, A × B) ≃L[ℝ] (C₀(ℕ, A) × C₀(ℕ, B)) :=
  let toLin : C₀(ℕ, A × B) →ₗ[ℝ] (C₀(ℕ, A) × C₀(ℕ, B)) :=
    { toFun := fun f =>
        ( { toFun := fun n => (f n).1
            continuous_toFun := continuous_of_discreteTopology
            zero_at_infty' := (continuous_fst.tendsto 0).comp f.zero_at_infty' },
          { toFun := fun n => (f n).2
            continuous_toFun := continuous_of_discreteTopology
            zero_at_infty' := (continuous_snd.tendsto 0).comp f.zero_at_infty' } )
      map_add' := fun _ _ => by apply Prod.ext <;> ext n <;> rfl
      map_smul' := fun _ _ => by apply Prod.ext <;> ext n <;> rfl }
  let invLin : (C₀(ℕ, A) × C₀(ℕ, B)) →ₗ[ℝ] C₀(ℕ, A × B) :=
    { toFun := fun p =>
        { toFun := fun n => (p.1 n, p.2 n)
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := p.1.zero_at_infty'.prodMk_nhds p.2.zero_at_infty' }
      map_add' := fun _ _ => by ext n <;> rfl
      map_smul' := fun _ _ => by ext n <;> rfl }
  { toFun := toLin
    invFun := invLin
    map_add' := toLin.map_add
    map_smul' := toLin.map_smul
    left_inv := fun _ => by ext n <;> rfl
    right_inv := fun _ => by apply Prod.ext <;> ext n <;> rfl
    continuous_toFun := (toLin.mkContinuous 1 fun f => by
      rw [one_mul, Prod.norm_def, max_le_iff]
      exact ⟨zeroAtInfty_norm_le (norm_nonneg f) fun n =>
          (le_max_left _ _).trans (zeroAtInfty_norm_apply_le f n),
        zeroAtInfty_norm_le (norm_nonneg f) fun n =>
          (le_max_right _ _).trans (zeroAtInfty_norm_apply_le f n)⟩).continuous
    continuous_invFun := (invLin.mkContinuous 1 fun p => by
      rw [one_mul]
      refine zeroAtInfty_norm_le (norm_nonneg p) fun n => ?_
      rw [Prod.norm_def, Prod.norm_def, max_le_iff]
      exact ⟨(zeroAtInfty_norm_apply_le p.1 n).trans (le_max_left _ _),
        (zeroAtInfty_norm_apply_le p.2 n).trans (le_max_right _ _)⟩).continuous }

private def c0Shift (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] :
    (A × C₀(ℕ, A)) ≃L[ℝ] C₀(ℕ, A) :=
  let toLin : (A × C₀(ℕ, A)) →ₗ[ℝ] C₀(ℕ, A) :=
    { toFun := fun p =>
        { toFun := fun n => Nat.casesOn n p.1 (fun k => p.2 k)
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            rw [cocompact_nat_eq_atTop]
            have h := p.2.zero_at_infty'
            rw [cocompact_nat_eq_atTop] at h
            rw [← tendsto_add_atTop_iff_nat 1]
            exact h }
      map_add' := fun _ _ => by ext n; cases n <;> rfl
      map_smul' := fun _ _ => by ext n; cases n <;> rfl }
  let invLin : C₀(ℕ, A) →ₗ[ℝ] (A × C₀(ℕ, A)) :=
    { toFun := fun f =>
        (f 0,
          { toFun := fun k => f (k + 1)
            continuous_toFun := continuous_of_discreteTopology
            zero_at_infty' := by
              rw [cocompact_nat_eq_atTop]
              have h := f.zero_at_infty'
              rw [cocompact_nat_eq_atTop] at h
              exact (tendsto_add_atTop_iff_nat 1).mpr h })
      map_add' := fun _ _ => by apply Prod.ext <;> [rfl; (ext k; rfl)]
      map_smul' := fun _ _ => by apply Prod.ext <;> [rfl; (ext k; rfl)] }
  { toFun := toLin
    invFun := invLin
    map_add' := toLin.map_add
    map_smul' := toLin.map_smul
    left_inv := fun _ => by apply Prod.ext <;> [rfl; (ext k; rfl)]
    right_inv := fun _ => by ext n; cases n <;> rfl
    continuous_toFun := (toLin.mkContinuous 1 fun p => by
      rw [one_mul]
      refine zeroAtInfty_norm_le (norm_nonneg p) fun n => ?_
      cases n with
      | zero => exact le_max_left _ _
      | succ k => exact (zeroAtInfty_norm_apply_le p.2 k).trans (le_max_right _ _)).continuous
    continuous_invFun := (invLin.mkContinuous 1 fun f => by
      rw [one_mul, Prod.norm_def, max_le_iff]
      exact ⟨zeroAtInfty_norm_apply_le f 0,
        zeroAtInfty_norm_le (norm_nonneg f) fun k =>
          zeroAtInfty_norm_apply_le f (k + 1)⟩).continuous }

private def prodAssoc (A B C : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] :
    ((A × B) × C) ≃L[ℝ] (A × (B × C)) :=
  { toFun := fun p => (p.1.1, (p.1.2, p.2))
    invFun := fun p => ((p.1, p.2.1), p.2.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    continuous_invFun :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd) }

private lemma pelczynski_absorb {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hYX : BanachComplemented Y X) (hc0X : BanachComplemented C₀(ℕ, X) X) :
    Nonempty (X ≃L[ℝ] (Y × X)) := by
  rcases hYX with ⟨iY, rY, hrY⟩
  rcases hc0X with ⟨i0, r0, hr0⟩
  let e1 : X ≃L[ℝ] (Y × LinearMap.ker rY.toLinearMap) := complementedEquivProd iY rY hrY
  let e2 : X ≃L[ℝ] (C₀(ℕ, X) × LinearMap.ker r0.toLinearMap) := complementedEquivProd i0 r0 hr0
  let B := LinearMap.ker rY.toLinearMap
  let W := LinearMap.ker r0.toLinearMap
  let step1 : X ≃L[ℝ] ((C₀(ℕ, Y) × C₀(ℕ, B)) × W) :=
    e2.trans ((c0Congr e1 |>.trans (c0Prod Y B)).prodCongr (ContinuousLinearEquiv.refl ℝ W))
  let step2 : ((C₀(ℕ, Y) × C₀(ℕ, B)) × W) ≃L[ℝ] (((Y × C₀(ℕ, Y)) × C₀(ℕ, B)) × W) :=
    (((c0Shift Y).symm.prodCongr (ContinuousLinearEquiv.refl ℝ C₀(ℕ, B))).prodCongr
      (ContinuousLinearEquiv.refl ℝ W))
  let step3 : (((Y × C₀(ℕ, Y)) × C₀(ℕ, B)) × W) ≃L[ℝ] (Y × ((C₀(ℕ, Y) × C₀(ℕ, B)) × W)) :=
    ((prodAssoc Y C₀(ℕ, Y) C₀(ℕ, B)).prodCongr (ContinuousLinearEquiv.refl ℝ W)).trans
      (prodAssoc Y (C₀(ℕ, Y) × C₀(ℕ, B)) W)
  let step4 : (Y × ((C₀(ℕ, Y) × C₀(ℕ, B)) × W)) ≃L[ℝ] (Y × X) :=
    (ContinuousLinearEquiv.refl ℝ Y).prodCongr step1.symm
  exact ⟨step1.trans (step2.trans (step3.trans step4))⟩

private lemma pelczynski_iso {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hXY : BanachComplemented X Y) (hYX : BanachComplemented Y X)
    (hc0X : BanachComplemented C₀(ℕ, X) X) (hc0Y : BanachComplemented C₀(ℕ, Y) Y) :
    Nonempty (X ≃L[ℝ] Y) := by
  obtain ⟨eX⟩ := pelczynski_absorb hYX hc0X
  obtain ⟨eY⟩ := pelczynski_absorb hXY hc0Y
  exact ⟨eX.trans ((ContinuousLinearEquiv.prodComm ℝ Y X).trans eY.symm)⟩

/-! ### Section 2: `C₀(ℕ, C(I × K, ℝ))` is complemented in `C(I × K, ℝ)` -/

private def clampI (t : ℝ) : I01 :=
  ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

private lemma continuous_clampI : Continuous clampI :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private lemma clampI_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (clampI t).1 = t := by
  simp [clampI, min_eq_right h1, max_eq_right h0]

private def blkL (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)
private def blkR (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
private def blkC (n : ℕ) : ℝ := (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
private def blkD (n : ℕ) : ℝ := (5 / 3 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)

private lemma blk_pos (n : ℕ) : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity

private lemma blk_order (n : ℕ) :
    0 < blkL n ∧ blkL n < blkC n ∧ blkC n < blkD n ∧ blkD n < blkR n ∧ blkR n ≤ 1 := by
  have hp : 0 < (1 / 2 : ℝ) ^ (n + 1) := blk_pos n
  have hR : blkR n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by
    simp [blkR, pow_succ]
    ring
  have hR1 : blkR n ≤ 1 := by
    simpa [blkR] using pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  refine ⟨hp, ?_, ?_, ?_, hR1⟩
  · simp only [blkL, blkC]; linarith
  · simp only [blkC, blkD]; linarith
  · simp only [blkD, hR]; linarith

private def blkAffine (n : ℕ) (t : I01) : I01 :=
  ⟨blkC n + t.1 * (blkD n - blkC n), by
    have ho := blk_order n
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : t.1 ≤ 1 := t.2.2
    constructor <;> nlinarith⟩

private lemma continuous_blkAffine (n : ℕ) : Continuous (blkAffine n) := by
  unfold blkAffine
  fun_prop

private def blkRamp (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - blkL n) / (blkC n - blkL n)) ((blkR n - x) / (blkR n - blkD n))))

private lemma continuous_blkRamp (n : ℕ) : Continuous (blkRamp n) := by
  unfold blkRamp
  fun_prop

private lemma blkRamp_nonneg (n : ℕ) (x : ℝ) : 0 ≤ blkRamp n x := le_max_left _ _

private lemma blkRamp_le_one (n : ℕ) (x : ℝ) : blkRamp n x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma blkRamp_eq_zero_of_le (n : ℕ) {x : ℝ} (hx : x ≤ blkL n) : blkRamp n x = 0 := by
  have hpos : 0 < blkC n - blkL n := sub_pos.mpr (blk_order n).2.1
  have h1 : (x - blkL n) / (blkC n - blkL n) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hpos.le
  have h2 : min ((x - blkL n) / (blkC n - blkL n)) ((blkR n - x) / (blkR n - blkD n)) ≤ 0 :=
    (min_le_left _ _).trans h1
  have h3 : min 1 (min ((x - blkL n) / (blkC n - blkL n)) ((blkR n - x) / (blkR n - blkD n))) ≤ 0 :=
    (min_le_right _ _).trans h2
  exact max_eq_left h3

private lemma blkRamp_eq_zero_of_ge (n : ℕ) {x : ℝ} (hx : blkR n ≤ x) : blkRamp n x = 0 := by
  have hpos : 0 < blkR n - blkD n := sub_pos.mpr (blk_order n).2.2.2.1
  have h1 : (blkR n - x) / (blkR n - blkD n) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hpos.le
  have h2 : min ((x - blkL n) / (blkC n - blkL n)) ((blkR n - x) / (blkR n - blkD n)) ≤ 0 :=
    (min_le_right _ _).trans h1
  have h3 : min 1 (min ((x - blkL n) / (blkC n - blkL n)) ((blkR n - x) / (blkR n - blkD n))) ≤ 0 :=
    (min_le_right _ _).trans h2
  exact max_eq_left h3

private lemma blkRamp_eq_one_of_mem (n : ℕ) {x : ℝ} (hc : blkC n ≤ x) (hd : x ≤ blkD n) :
    blkRamp n x = 1 := by
  have ho := blk_order n
  have h1 : 1 ≤ (x - blkL n) / (blkC n - blkL n) := by
    rw [one_le_div (sub_pos.mpr ho.2.1)]
    linarith
  have h2 : 1 ≤ (blkR n - x) / (blkR n - blkD n) := by
    rw [one_le_div (sub_pos.mpr ho.2.2.2.1)]
    linarith
  have h3 : 1 ≤ min ((x - blkL n) / (blkC n - blkL n)) ((blkR n - x) / (blkR n - blkD n)) :=
    le_min h1 h2
  simp [blkRamp, min_eq_left h3]

private lemma blk_disjoint {m n : ℕ} (hmn : m ≠ n) {x : ℝ}
    (hm1 : blkL m < x) (hm2 : x < blkR m) : x ≤ blkL n ∨ blkR n ≤ x := by
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hgt
  · right
    have hle : blkR n ≤ blkL m := by
      simp only [blkR, blkL]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
    linarith
  · left
    have hle : blkR m ≤ blkL n := by
      simp only [blkR, blkL]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hgt
    linarith

private def blkPiece {K : Type*} [TopologicalSpace K] (n : ℕ) (f : C(I01 × K, ℝ)) :
    C(I01 × K, ℝ) where
  toFun p := blkRamp n p.1.1 * f (clampI ((p.1.1 - blkC n) / (blkD n - blkC n)), p.2)
  continuous_toFun := by
    have hc1 : Continuous (fun p : I01 × K => blkRamp n p.1.1) :=
      (continuous_blkRamp n).comp (continuous_subtype_val.comp continuous_fst)
    have hc2 : Continuous (fun p : I01 × K =>
        (clampI ((p.1.1 - blkC n) / (blkD n - blkC n)), p.2)) :=
      (continuous_clampI.comp
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).div_const _)).prodMk
        continuous_snd
    exact hc1.mul (f.continuous.comp hc2)

private lemma blkPiece_eq_zero_of_le {K : Type*} [TopologicalSpace K] (n : ℕ)
    (f : C(I01 × K, ℝ)) (p : I01 × K) (hx : p.1.1 ≤ blkL n) : blkPiece n f p = 0 := by
  simp [blkPiece, blkRamp_eq_zero_of_le n hx]

private lemma blkPiece_eq_zero_of_ge {K : Type*} [TopologicalSpace K] (n : ℕ)
    (f : C(I01 × K, ℝ)) (p : I01 × K) (hx : blkR n ≤ p.1.1) : blkPiece n f p = 0 := by
  simp [blkPiece, blkRamp_eq_zero_of_ge n hx]

private lemma blkPiece_norm_le {K : Type*} [TopologicalSpace K] [CompactSpace K] (n : ℕ)
    (f : C(I01 × K, ℝ)) (p : I01 × K) : ‖blkPiece n f p‖ ≤ ‖f‖ := by
  simp only [blkPiece, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_mul]
  have h1 : |blkRamp n p.1.1| ≤ 1 := by
    rw [abs_of_nonneg (blkRamp_nonneg n p.1.1)]
    exact blkRamp_le_one n p.1.1
  have h2 : |f (clampI ((p.1.1 - blkC n) / (blkD n - blkC n)), p.2)| ≤ ‖f‖ :=
    ContinuousMap.norm_coe_le_norm f _
  calc |blkRamp n p.1.1| * |f (clampI ((p.1.1 - blkC n) / (blkD n - blkC n)), p.2)|
      ≤ 1 * ‖f‖ := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = ‖f‖ := one_mul _

private lemma blkPiece_at_affine {K : Type*} [TopologicalSpace K] (n : ℕ)
    (f : C(I01 × K, ℝ)) (t : I01) (k : K) :
    blkPiece n f (blkAffine n t, k) = f (t, k) := by
  have ho := blk_order n
  have hpos : 0 < blkD n - blkC n := sub_pos.mpr ho.2.2.1
  have hc : blkC n ≤ (blkAffine n t).1 := by
    change blkC n ≤ blkC n + t.1 * (blkD n - blkC n)
    nlinarith [t.2.1]
  have hd : (blkAffine n t).1 ≤ blkD n := by
    change blkC n + t.1 * (blkD n - blkC n) ≤ blkD n
    nlinarith [t.2.2]
  have hdiv : ((blkAffine n t).1 - blkC n) / (blkD n - blkC n) = t.1 := by
    change (blkC n + t.1 * (blkD n - blkC n) - blkC n) / (blkD n - blkC n) = t.1
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hpos.ne']
  have hcl : clampI (((blkAffine n t).1 - blkC n) / (blkD n - blkC n)) = t := by
    apply Subtype.ext
    rw [hdiv, clampI_of_mem t.2.1 t.2.2]
  simp [blkPiece, blkRamp_eq_one_of_mem n hc hd, hcl]

private lemma blkSum_eq_single {K : Type*} [TopologicalSpace K]
    (F : C₀(ℕ, C(I01 × K, ℝ))) (p : I01 × K) {m : ℕ}
    (hm1 : blkL m < p.1.1) (hm2 : p.1.1 < blkR m) :
    (∑' n, blkPiece n (F n) p) = blkPiece m (F m) p := by
  apply tsum_eq_single m
  intro n hnm
  rcases blk_disjoint hnm.symm hm1 hm2 with hle | hge
  · exact blkPiece_eq_zero_of_le n (F n) p hle
  · exact blkPiece_eq_zero_of_ge n (F n) p hge

private lemma blkSum_eq_zero_of_zero {K : Type*} [TopologicalSpace K]
    (F : C₀(ℕ, C(I01 × K, ℝ))) (k : K) :
    (∑' n, blkPiece n (F n) (⟨0, le_rfl, zero_le_one⟩, k)) = 0 := by
  have h0 : ∀ n, blkPiece n (F n) (⟨0, le_rfl, zero_le_one⟩, k) = 0 := fun n =>
    blkPiece_eq_zero_of_le n (F n) _ (blk_order n).1.le
  simp [h0]

private lemma blkSum_norm_le {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (F : C₀(ℕ, C(I01 × K, ℝ))) (p : I01 × K) :
    ‖∑' n, blkPiece n (F n) p‖ ≤ ‖F‖ := by
  by_cases hex : ∃ m, blkL m < p.1.1 ∧ p.1.1 < blkR m
  · rcases hex with ⟨m, hm1, hm2⟩
    rw [blkSum_eq_single F p hm1 hm2]
    exact (blkPiece_norm_le m (F m) p).trans (zeroAtInfty_norm_apply_le F m)
  · have hzero : ∀ n, blkPiece n (F n) p = 0 := by
      intro n
      by_cases h1 : p.1.1 ≤ blkL n
      · exact blkPiece_eq_zero_of_le n (F n) p h1
      · push Not at h1
        have h2 : blkR n ≤ p.1.1 := by
          by_contra hlt
          push Not at hlt
          exact hex ⟨n, h1, hlt⟩
        exact blkPiece_eq_zero_of_ge n (F n) p h2
    simp only [hzero, tsum_zero, norm_zero]
    exact norm_nonneg F

private lemma continuous_blkSum {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (F : C₀(ℕ, C(I01 × K, ℝ))) :
    Continuous (fun p : I01 × K => ∑' n, blkPiece n (F n) p) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp0 : p.1.1 = 0
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hpval : (∑' n, blkPiece n (F n) p) = 0 := by
      have hp_eq : p = (⟨0, le_rfl, zero_le_one⟩, p.2) := Prod.ext (Subtype.ext hp0) rfl
      rw [hp_eq]
      exact blkSum_eq_zero_of_zero F p.2
    have hF0 : Tendsto (fun n => F n) atTop (𝓝 0) := by
      simpa [cocompact_nat_eq_atTop] using F.zero_at_infty'
    rw [Metric.tendsto_atTop] at hF0
    obtain ⟨N, hN⟩ := hF0 ε hε
    have hopen : IsOpen { q : I01 × K | q.1.1 < blkL N } :=
      isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
    filter_upwards [hopen.mem_nhds (by simpa [hp0] using (blk_order N).1)] with q hqlt
    rw [hpval, dist_zero_right]
    by_cases hex : ∃ m, blkL m < q.1.1 ∧ q.1.1 < blkR m
    · rcases hex with ⟨m, hm1, hm2⟩
      rw [blkSum_eq_single F q hm1 hm2]
      have hmN : N ≤ m := by
        by_contra hlt
        push Not at hlt
        have hle : blkL N ≤ blkL m := by
          simp only [blkL]
          exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hlt.le 1)
        linarith
      calc ‖blkPiece m (F m) q‖ ≤ ‖F m‖ := blkPiece_norm_le m (F m) q
        _ < ε := by simpa [dist_zero_right] using hN m hmN
    · have hzero : ∀ n, blkPiece n (F n) q = 0 := by
        intro n
        by_cases h1 : q.1.1 ≤ blkL n
        · exact blkPiece_eq_zero_of_le n (F n) q h1
        · push Not at h1
          have h2 : blkR n ≤ q.1.1 := by
            by_contra hlt; push Not at hlt; exact hex ⟨n, h1, hlt⟩
          exact blkPiece_eq_zero_of_ge n (F n) q h2
      simpa [hzero] using hε
  · have hp_pos : 0 < p.1.1 := lt_of_le_of_ne p.1.2.1 (Ne.symm hp0)
    have hpow : Tendsto (fun n : ℕ => blkL n) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      exact this.comp (tendsto_add_atTop_nat 1)
    obtain ⟨N, hN⟩ := (hpow.eventually (gt_mem_nhds hp_pos)).exists
    have hopen : IsOpen { q : I01 × K | blkL N < q.1.1 } :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
    have hev : (fun q : I01 × K => ∑' n, blkPiece n (F n) q) =ᶠ[𝓝 p]
        (fun q : I01 × K => ∑ n ∈ Finset.range (N + 1), blkPiece n (F n) q) := by
      filter_upwards [hopen.mem_nhds hN] with q hq
      apply tsum_eq_sum
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hR : blkR n ≤ blkL N := by
        simp only [blkR, blkL]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) hn
      exact blkPiece_eq_zero_of_ge n (F n) q (hR.trans hq.le)
    exact (continuous_finsetSum _ fun n _ => (blkPiece n (F n)).continuous).continuousAt.congr
      hev.symm

private lemma blkSum_add {K : Type*} [TopologicalSpace K]
    (F₁ F₂ : C₀(ℕ, C(I01 × K, ℝ))) (p : I01 × K) :
    (∑' n, blkPiece n ((F₁ + F₂) n) p) =
      (∑' n, blkPiece n (F₁ n) p) + (∑' n, blkPiece n (F₂ n) p) := by
  by_cases hex : ∃ m, blkL m < p.1.1 ∧ p.1.1 < blkR m
  · rcases hex with ⟨m, hm1, hm2⟩
    rw [blkSum_eq_single (F₁ + F₂) p hm1 hm2, blkSum_eq_single F₁ p hm1 hm2,
      blkSum_eq_single F₂ p hm1 hm2]
    simp [blkPiece, mul_add]
  · have hz : ∀ (g : C(I01 × K, ℝ)) n, blkPiece n g p = 0 := by
      intro g n
      by_cases h1 : p.1.1 ≤ blkL n
      · exact blkPiece_eq_zero_of_le n g p h1
      · push Not at h1
        have h2 : blkR n ≤ p.1.1 := by
          by_contra hlt; push Not at hlt; exact hex ⟨n, h1, hlt⟩
        exact blkPiece_eq_zero_of_ge n g p h2
    simp [hz]

private lemma blkSum_smul {K : Type*} [TopologicalSpace K]
    (c : ℝ) (F : C₀(ℕ, C(I01 × K, ℝ))) (p : I01 × K) :
    (∑' n, blkPiece n ((c • F) n) p) = c * (∑' n, blkPiece n (F n) p) := by
  by_cases hex : ∃ m, blkL m < p.1.1 ∧ p.1.1 < blkR m
  · rcases hex with ⟨m, hm1, hm2⟩
    rw [blkSum_eq_single (c • F) p hm1 hm2, blkSum_eq_single F p hm1 hm2]
    simp [blkPiece]; ring
  · have hz : ∀ (g : C(I01 × K, ℝ)) n, blkPiece n g p = 0 := by
      intro g n
      by_cases h1 : p.1.1 ≤ blkL n
      · exact blkPiece_eq_zero_of_le n g p h1
      · push Not at h1
        have h2 : blkR n ≤ p.1.1 := by
          by_contra hlt; push Not at hlt; exact hex ⟨n, h1, hlt⟩
        exact blkPiece_eq_zero_of_ge n g p h2
    simp [hz]

private lemma isComplemented_c0_C_I_prod (K : Type*) [TopologicalSpace K] [CompactSpace K] :
    BanachComplemented C₀(ℕ, C(I01 × K, ℝ)) C(I01 × K, ℝ) := by
  let iLin : C₀(ℕ, C(I01 × K, ℝ)) →ₗ[ℝ] C(I01 × K, ℝ) :=
    { toFun := fun F => ⟨fun p => ∑' n, blkPiece n (F n) p, continuous_blkSum F⟩
      map_add' := fun F₁ F₂ => by ext p; exact blkSum_add F₁ F₂ p
      map_smul' := fun c F => by ext p; exact blkSum_smul c F p }
  have hi_bound : ∀ F : C₀(ℕ, C(I01 × K, ℝ)), ‖iLin F‖ ≤ 1 * ‖F‖ := by
    intro F
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg F)]
    intro p
    exact blkSum_norm_le F p
  have hdist_c0 : ∀ a b : C₀(ℕ, C(I01 × K, ℝ)), dist a b = ‖a - b‖ := by
    intro a b
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, BoundedContinuousFunction.dist_eq,
      ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_eq]
    congr 1; ext C
    simp only [Set.mem_setOf_eq]
    refine and_congr_right fun _ => forall_congr' fun n => ?_
    change dist (a n) (b n) ≤ C ↔ ‖(a - b) n‖ ≤ C
    rw [ZeroAtInftyContinuousMap.sub_apply, dist_eq_norm]
  have hi_cont : Continuous iLin := by
    rw [Metric.continuous_iff]
    intro F ε hε
    refine ⟨ε, hε, fun G hG => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    calc ‖iLin (G - F)‖ ≤ 1 * ‖G - F‖ := hi_bound (G - F)
      _ = dist G F := by rw [one_mul, hdist_c0 G F]
      _ < ε := hG
  let i : C₀(ℕ, C(I01 × K, ℝ)) →L[ℝ] C(I01 × K, ℝ) := ⟨iLin, hi_cont⟩
  have hret_tendsto : ∀ (g : C(I01 × K, ℝ)),
      Tendsto (fun n : ℕ =>
        (⟨fun p => g (blkAffine n p.1, p.2) - g (⟨0, le_rfl, zero_le_one⟩, p.2),
          (g.continuous.comp ((continuous_blkAffine n).prodMap continuous_id)).sub
            (g.continuous.comp (continuous_const.prodMk continuous_snd))⟩ : C(I01 × K, ℝ)))
        (cocompact ℕ) (𝓝 0) := by
    intro g
    rw [cocompact_nat_eq_atTop, Metric.tendsto_atTop]
    intro ε hε
    have hunif : ∀ k : K, ∃ δ > 0, ∃ U ∈ 𝓝 k, ∀ x : I01, ∀ k' ∈ U,
        x.1 < δ → |g (x, k') - g (⟨0, le_rfl, zero_le_one⟩, k')| < ε / 2 := by
      intro k
      let z0 : I01 := ⟨0, le_rfl, zero_le_one⟩
      have hcont := g.continuous.continuousAt (x := (z0, k))
      rw [Metric.continuousAt_iff'] at hcont
      have hnhds : { p : I01 × K | dist (g p) (g (z0, k)) < ε / 4 } ∈ 𝓝 z0 ×ˢ 𝓝 k := by
        rw [← nhds_prod_eq]
        exact hcont (ε / 4) (by linarith)
      rcases Filter.mem_prod_iff.mp hnhds with ⟨V, hV, U, hU, hVU⟩
      rw [Metric.mem_nhds_iff] at hV
      rcases hV with ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, U, hU, fun x k' hk' hx => ?_⟩
      have hxV : x ∈ V := hball (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg x.2.1]
        exact hx)
      have h0V : z0 ∈ V := hball (Metric.mem_ball_self hδ)
      have h1 : dist (g (x, k')) (g (z0, k)) < ε / 4 := hVU ⟨hxV, hk'⟩
      have h2 : dist (g (z0, k')) (g (z0, k)) < ε / 4 := hVU ⟨h0V, hk'⟩
      have h3 : dist (g (x, k')) (g (z0, k')) < ε / 2 := by
        calc dist (g (x, k')) (g (z0, k'))
            ≤ dist (g (x, k')) (g (z0, k)) + dist (g (z0, k)) (g (z0, k')) := dist_triangle _ _ _
          _ < ε / 4 + ε / 4 := add_lt_add h1 (by rwa [dist_comm])
          _ = ε / 2 := by ring
      simpa [Real.dist_eq, z0] using h3
    choose δ hδ U hU hUU using hunif
    have hcov : (Set.univ : Set K) ⊆ ⋃ k : K, interior (U k) := fun k _ =>
      Set.mem_iUnion.mpr ⟨k, mem_interior_iff_mem_nhds.mpr (hU k)⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun k => interior (U k))
      (fun k => isOpen_interior) hcov
    let δ₀ : ℝ := if hne : s.Nonempty then s.inf' hne δ else 1
    have hδ₀ : 0 < δ₀ := by
      by_cases hne : s.Nonempty
      · simp only [δ₀, hne, ↓reduceDIte]
        exact (Finset.lt_inf'_iff hne).mpr fun k _ => hδ k
      · simp [δ₀, hne]
    have hpow : Tendsto (fun n : ℕ => blkR n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    obtain ⟨N, hN⟩ := (hpow.eventually (gt_mem_nhds hδ₀)).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    have hle : ‖(⟨fun p => g (blkAffine n p.1, p.2) - g (⟨0, le_rfl, zero_le_one⟩, p.2),
        (g.continuous.comp ((continuous_blkAffine n).prodMap continuous_id)).sub
          (g.continuous.comp (continuous_const.prodMk continuous_snd))⟩ : C(I01 × K, ℝ))‖ ≤ ε / 2 := by
      rw [ContinuousMap.norm_le _ (by linarith)]
      rintro ⟨t, k'⟩
      have hk'mem := hs (Set.mem_univ k')
      simp only [Set.mem_iUnion] at hk'mem
      rcases hk'mem with ⟨k, hks, hk'int⟩
      have hne : s.Nonempty := ⟨k, hks⟩
      have hδle : δ₀ ≤ δ k := by
        simp only [δ₀, hne, ↓reduceDIte]
        exact Finset.inf'_le δ hks
      have haff_lt : (blkAffine n t).1 < δ k := by
        have ho := blk_order n
        have h1 : (blkAffine n t).1 ≤ blkD n := by
          change blkC n + t.1 * (blkD n - blkC n) ≤ blkD n
          nlinarith [ho.2.2.1, t.2.2]
        have h2 : blkR n < δ₀ := hN n hn
        linarith [ho.2.2.2.1]
      exact (hUU k (blkAffine n t) k' (interior_subset hk'int) haff_lt).le
    linarith
  let rLin : C(I01 × K, ℝ) →ₗ[ℝ] C₀(ℕ, C(I01 × K, ℝ)) :=
    { toFun := fun g =>
        { toFun := fun n =>
            ⟨fun p => g (blkAffine n p.1, p.2) - g (⟨0, le_rfl, zero_le_one⟩, p.2),
              (g.continuous.comp ((continuous_blkAffine n).prodMap continuous_id)).sub
                (g.continuous.comp (continuous_const.prodMk continuous_snd))⟩
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := hret_tendsto g }
      map_add' := fun g₁ g₂ => by
        ext n p; simp; ring
      map_smul' := fun c g => by
        ext n p; simp; ring }
  have hr_bound : ∀ g : C(I01 × K, ℝ), ‖rLin g‖ ≤ 2 * ‖g‖ := by
    intro g
    refine zeroAtInfty_norm_le (by positivity) fun n => ?_
    rw [ContinuousMap.norm_le _ (by positivity)]
    rintro ⟨t, k⟩
    calc ‖g (blkAffine n t, k) - g (⟨0, le_rfl, zero_le_one⟩, k)‖
        ≤ ‖g (blkAffine n t, k)‖ + ‖g (⟨0, le_rfl, zero_le_one⟩, k)‖ := norm_sub_le _ _
      _ ≤ ‖g‖ + ‖g‖ := add_le_add (ContinuousMap.norm_coe_le_norm g _)
          (ContinuousMap.norm_coe_le_norm g _)
      _ = 2 * ‖g‖ := by ring
  have hr_cont : Continuous rLin := by
    rw [Metric.continuous_iff]
    intro g₁ ε hε
    refine ⟨ε / 2, by linarith, fun g₂ hg => ?_⟩
    have hdist : dist (rLin g₂) (rLin g₁) = ‖rLin g₂ - rLin g₁‖ := hdist_c0 _ _
    rw [hdist, ← map_sub]
    calc ‖rLin (g₂ - g₁)‖ ≤ 2 * ‖g₂ - g₁‖ := hr_bound (g₂ - g₁)
      _ = 2 * dist g₂ g₁ := by rw [dist_eq_norm]
      _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hg (by norm_num)
      _ = ε := by ring
  let r : C(I01 × K, ℝ) →L[ℝ] C₀(ℕ, C(I01 × K, ℝ)) := ⟨rLin, hr_cont⟩
  refine ⟨i, r, ?_⟩
  ext F n p
  change (∑' m, blkPiece m (F m) (blkAffine n p.1, p.2)) -
      (∑' m, blkPiece m (F m) (⟨0, le_rfl, zero_le_one⟩, p.2)) = F n p
  rw [blkSum_eq_zero_of_zero, sub_zero]
  have ho := blk_order n
  have hm1 : blkL n < (blkAffine n p.1).1 := by
    change blkL n < blkC n + p.1.1 * (blkD n - blkC n)
    nlinarith [p.1.2.1]
  have hm2 : (blkAffine n p.1).1 < blkR n := by
    change blkC n + p.1.1 * (blkD n - blkC n) < blkR n
    nlinarith [p.1.2.2]
  rw [blkSum_eq_single F _ hm1 hm2, blkPiece_at_affine]

/-! ### Section 3: `C(Cantor, ℝ)` is complemented in `C(I01, ℝ)` via middle-thirds Cantor set -/

private def cantorVal (ω : Cantor) : ℝ :=
  ∑' n : ℕ, (if ω n then (2 : ℝ) else 0) * (1 / 3 : ℝ) ^ (n + 1)

private lemma cantor_bound_summable :
    Summable (fun n : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) := by
  have h1 : (fun n : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) =
      fun n => (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := by
    ext n; rw [pow_succ]; ring
  rw [h1]
  exact (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 3) (by norm_num)).mul_left _

private lemma cantor_summable (ω : Cantor) :
    Summable (fun n : ℕ => (if ω n then (2 : ℝ) else 0) * (1 / 3 : ℝ) ^ (n + 1)) := by
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
    cantor_bound_summable
  split_ifs
  · exact le_rfl
  · rw [zero_mul]; positivity

private lemma cantor_tsum_one : (∑' n : ℕ, (2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) = 1 := by
  have h1 : (fun n : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) =
      fun n => (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := by
    ext n; rw [pow_succ]; ring
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

private lemma cantorVal_mem_Icc (ω : Cantor) : cantorVal ω ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact tsum_nonneg fun n => by split_ifs <;> positivity
  · rw [← cantor_tsum_one]
    refine (cantor_summable ω).tsum_le_tsum (fun n => ?_) cantor_bound_summable
    split_ifs
    · exact le_rfl
    · rw [zero_mul]; positivity

private lemma continuous_cantorVal : Continuous cantorVal := by
  refine continuous_tsum (fun n => ?_) cantor_bound_summable (fun n ω => ?_)
  · have h : Continuous (fun b : Bool => (if b then (2 : ℝ) else 0) * (1 / 3 : ℝ) ^ (n + 1)) :=
      continuous_of_discreteTopology
    exact h.comp (continuous_apply n)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs
    · exact le_rfl
    · rw [zero_mul]; positivity

private lemma cantorVal_injective : Function.Injective cantorVal := by
  intro ω₁ ω₂ heq
  by_contra hne
  have hex : ∃ n, ω₁ n ≠ ω₂ n := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  classical
  let k := Nat.find hex
  have hk_ne : ω₁ k ≠ ω₂ k := Nat.find_spec hex
  have hk_lt : ∀ n < k, ω₁ n = ω₂ n := fun n hn => by
    by_contra h; exact Nat.find_min hex hn h
  have hdiff : ∀ (u v : Cantor), (∀ n < k, u n = v n) → u k = false → v k = true →
      cantorVal u < cantorVal v := by
    intro u v hlt huk hvk
    have hsub : cantorVal v - cantorVal u =
        ∑' n, ((if v n then (2 : ℝ) else 0) - (if u n then (2 : ℝ) else 0)) *
          (1 / 3 : ℝ) ^ (n + 1) := by
      unfold cantorVal
      rw [← (cantor_summable v).tsum_sub (cantor_summable u)]
      congr 1; ext n; ring
    have hsum : Summable (fun n => ((if v n then (2 : ℝ) else 0) - (if u n then (2 : ℝ) else 0)) *
        (1 / 3 : ℝ) ^ (n + 1)) := by
      have := (cantor_summable v).sub (cantor_summable u)
      simpa [sub_mul] using this
    rw [sub_pos.symm, hsub]
    rw [← hsum.sum_add_tsum_nat_add (k + 1)]
    have hhead : (∑ n ∈ Finset.range (k + 1),
        ((if v n then (2 : ℝ) else 0) - (if u n then (2 : ℝ) else 0)) *
          (1 / 3 : ℝ) ^ (n + 1)) = 2 * (1 / 3 : ℝ) ^ (k + 1) := by
      rw [Finset.sum_range_succ]
      have hz : (∑ n ∈ Finset.range k,
          ((if v n then (2 : ℝ) else 0) - (if u n then (2 : ℝ) else 0)) *
            (1 / 3 : ℝ) ^ (n + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        rw [Finset.mem_range] at hn
        rw [hlt n hn, sub_self, zero_mul]
      rw [hz, zero_add, hvk, huk]
      simp
    have htail_bound : -(1 / 3 : ℝ) ^ (k + 1) ≤
        ∑' n, ((if v (n + (k + 1)) then (2 : ℝ) else 0) -
          (if u (n + (k + 1)) then (2 : ℝ) else 0)) * (1 / 3 : ℝ) ^ (n + (k + 1) + 1) := by
      have hgeom : (∑' n : ℕ, (-2 : ℝ) * (1 / 3 : ℝ) ^ (n + (k + 1) + 1)) =
          -(1 / 3 : ℝ) ^ (k + 1) := by
        have h1 : (fun n : ℕ => (-2 : ℝ) * (1 / 3 : ℝ) ^ (n + (k + 1) + 1)) =
            fun n => ((-2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1)) * (1 / 3 : ℝ) ^ n := by
          ext n; rw [pow_add, pow_add, pow_one]; ring
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        ring
      have hsg : Summable (fun n : ℕ => (-2 : ℝ) * (1 / 3 : ℝ) ^ (n + (k + 1) + 1)) := by
        have h0 := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 3) (by norm_num)
        have h1 : (fun n : ℕ => (-2 : ℝ) * (1 / 3 : ℝ) ^ (n + (k + 1) + 1)) =
            fun n => ((-2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 1)) * (1 / 3 : ℝ) ^ n := by
          ext n; rw [pow_add, pow_add, pow_one]; ring
        rw [h1]; exact h0.mul_left _
      rw [← hgeom]
      refine hsg.tsum_le_tsum (fun n => ?_) (hsum.comp_injective (add_left_injective (k + 1)))
      have hp : 0 ≤ (1 / 3 : ℝ) ^ (n + (k + 1) + 1) := by positivity
      have hcoef : (-2 : ℝ) ≤ (if v (n + (k + 1)) then (2 : ℝ) else 0) -
          (if u (n + (k + 1)) then (2 : ℝ) else 0) := by
        split_ifs <;> norm_num
      exact mul_le_mul_of_nonneg_right hcoef hp
    have hpos : 0 < (1 / 3 : ℝ) ^ (k + 1) := by positivity
    linarith
  cases h1 : ω₁ k <;> cases h2 : ω₂ k
  · exact hk_ne (h1.trans h2.symm)
  · exact (hdiff ω₁ ω₂ hk_lt h1 h2).ne heq
  · exact (hdiff ω₂ ω₁ (fun n hn => (hk_lt n hn).symm) h2 h1).ne heq.symm
  · exact hk_ne (h1.trans h2.symm)

private lemma isComplemented_closed_subset_I01 (S : Set ℝ) [CompactSpace S]
    (hS_closed : IsClosed S) (hS_sub : S ⊆ Set.Icc (0 : ℝ) 1) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S) :
    BanachComplemented C(S, ℝ) C(I01, ℝ) := by
  let leftPt (x : I01) : ℝ := sSup (S ∩ Set.Iic x.1)
  let rightPt (x : I01) : ℝ := sInf (S ∩ Set.Ici x.1)
  have hleft_ne : ∀ x : I01, (S ∩ Set.Iic x.1).Nonempty := fun x => ⟨0, h0, x.2.1⟩
  have hright_ne : ∀ x : I01, (S ∩ Set.Ici x.1).Nonempty := fun x => ⟨1, h1, x.2.2⟩
  have hleft_bdd : ∀ x : I01, BddAbove (S ∩ Set.Iic x.1) := fun x => ⟨x.1, fun _ h => h.2⟩
  have hright_bdd : ∀ x : I01, BddBelow (S ∩ Set.Ici x.1) := fun x => ⟨x.1, fun _ h => h.2⟩
  have hleft_mem : ∀ x : I01, leftPt x ∈ S := fun x =>
    ((hS_closed.inter isClosed_Iic).csSup_mem (hleft_ne x) (hleft_bdd x)).1
  have hright_mem : ∀ x : I01, rightPt x ∈ S := fun x =>
    ((hS_closed.inter isClosed_Ici).csInf_mem (hright_ne x) (hright_bdd x)).1
  have hleft_le : ∀ x : I01, leftPt x ≤ x.1 := fun x =>
    ((hS_closed.inter isClosed_Iic).csSup_mem (hleft_ne x) (hleft_bdd x)).2
  have hright_ge : ∀ x : I01, x.1 ≤ rightPt x := fun x =>
    ((hS_closed.inter isClosed_Ici).csInf_mem (hright_ne x) (hright_bdd x)).2
  have hleft_eq : ∀ {x : I01}, x.1 ∈ S → leftPt x = x.1 := fun {x} hx =>
    le_antisymm (hleft_le x) (le_csSup (hleft_bdd x) ⟨hx, Set.mem_Iic.mpr le_rfl⟩)
  have hright_eq : ∀ {x : I01}, x.1 ∈ S → rightPt x = x.1 := fun {x} hx =>
    le_antisymm (csInf_le (hright_bdd x) ⟨hx, Set.mem_Ici.mpr le_rfl⟩) (hright_ge x)
  have hgap_empty : ∀ {x : I01} {s : ℝ}, s ∈ S → ¬ (leftPt x < s ∧ s < rightPt x) := by
    intro x s hs ⟨h1, h2⟩
    rcases le_or_gt s x.1 with hle | hgt
    · exact not_lt_of_ge (le_csSup (hleft_bdd x) ⟨hs, hle⟩) h1
    · exact not_lt_of_ge (csInf_le (hright_bdd x) ⟨hs, hgt.le⟩) h2
  have hconst_on_gap : ∀ {x y : I01}, leftPt x < y.1 → y.1 < rightPt x →
      leftPt y = leftPt x ∧ rightPt y = rightPt x := by
    intro x y hy1 hy2
    constructor
    · apply le_antisymm
      · apply csSup_le (hleft_ne y)
        rintro s ⟨hs, hsy⟩
        by_contra hgt
        push Not at hgt
        exact hgap_empty hs ⟨hgt, hsy.trans_lt hy2⟩
      · exact le_csSup (hleft_bdd y) ⟨hleft_mem x, hy1.le⟩
    · apply le_antisymm
      · exact csInf_le (hright_bdd y) ⟨hright_mem x, hy2.le⟩
      · apply le_csInf (hright_ne y)
        rintro s ⟨hs, hys⟩
        by_contra hlt
        push Not at hlt
        exact hgap_empty hs ⟨hy1.trans_le hys, hlt⟩
  let extVal (f : C(S, ℝ)) (x : I01) : ℝ :=
    if leftPt x = rightPt x then f ⟨leftPt x, hleft_mem x⟩
    else ((rightPt x - x.1) / (rightPt x - leftPt x)) * f ⟨leftPt x, hleft_mem x⟩ +
      ((x.1 - leftPt x) / (rightPt x - leftPt x)) * f ⟨rightPt x, hright_mem x⟩
  have hextVal_mem : ∀ (f : C(S, ℝ)) (x : I01) (hx : x.1 ∈ S), extVal f x = f ⟨x.1, hx⟩ := by
    intro f x hx
    have h1 := hleft_eq hx
    have h2 := hright_eq hx
    simp only [extVal, h1, h2, ↓reduceIte]
  have hextVal_convex_bound : ∀ (f : C(S, ℝ)) (x : I01) (c M : ℝ),
      |f ⟨leftPt x, hleft_mem x⟩ - c| ≤ M → |f ⟨rightPt x, hright_mem x⟩ - c| ≤ M →
      |extVal f x - c| ≤ M := by
    intro f x c M hL hR
    by_cases heq : leftPt x = rightPt x
    · simp only [extVal, heq, ↓reduceIte]; exact hR
    · simp only [extVal, heq, ↓reduceIte]
      have hlt : leftPt x < rightPt x := lt_of_le_of_ne ((hleft_le x).trans (hright_ge x)) heq
      have hden : 0 < rightPt x - leftPt x := sub_pos.mpr hlt
      have hw1 : 0 ≤ (rightPt x - x.1) / (rightPt x - leftPt x) :=
        div_nonneg (sub_nonneg.mpr (hright_ge x)) hden.le
      have hw2 : 0 ≤ (x.1 - leftPt x) / (rightPt x - leftPt x) :=
        div_nonneg (sub_nonneg.mpr (hleft_le x)) hden.le
      have hsum : (rightPt x - x.1) / (rightPt x - leftPt x) +
          (x.1 - leftPt x) / (rightPt x - leftPt x) = 1 := by
        rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
      have hrew : ((rightPt x - x.1) / (rightPt x - leftPt x)) * f ⟨leftPt x, hleft_mem x⟩ +
          ((x.1 - leftPt x) / (rightPt x - leftPt x)) * f ⟨rightPt x, hright_mem x⟩ - c =
          ((rightPt x - x.1) / (rightPt x - leftPt x)) * (f ⟨leftPt x, hleft_mem x⟩ - c) +
          ((x.1 - leftPt x) / (rightPt x - leftPt x)) * (f ⟨rightPt x, hright_mem x⟩ - c) := by
        calc _ = ((rightPt x - x.1) / (rightPt x - leftPt x)) * f ⟨leftPt x, hleft_mem x⟩ +
              ((x.1 - leftPt x) / (rightPt x - leftPt x)) * f ⟨rightPt x, hright_mem x⟩ -
              (((rightPt x - x.1) / (rightPt x - leftPt x)) +
                ((x.1 - leftPt x) / (rightPt x - leftPt x))) * c := by rw [hsum, one_mul]
          _ = _ := by ring
      rw [hrew]
      calc |((rightPt x - x.1) / (rightPt x - leftPt x)) * (f ⟨leftPt x, hleft_mem x⟩ - c) +
            ((x.1 - leftPt x) / (rightPt x - leftPt x)) * (f ⟨rightPt x, hright_mem x⟩ - c)|
          ≤ |((rightPt x - x.1) / (rightPt x - leftPt x)) * (f ⟨leftPt x, hleft_mem x⟩ - c)| +
            |((x.1 - leftPt x) / (rightPt x - leftPt x)) * (f ⟨rightPt x, hright_mem x⟩ - c)| :=
            abs_add_le _ _
        _ = ((rightPt x - x.1) / (rightPt x - leftPt x)) * |f ⟨leftPt x, hleft_mem x⟩ - c| +
            ((x.1 - leftPt x) / (rightPt x - leftPt x)) * |f ⟨rightPt x, hright_mem x⟩ - c| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
        _ ≤ ((rightPt x - x.1) / (rightPt x - leftPt x)) * M +
            ((x.1 - leftPt x) / (rightPt x - leftPt x)) * M :=
            add_le_add (mul_le_mul_of_nonneg_left hL hw1) (mul_le_mul_of_nonneg_left hR hw2)
        _ = M := by rw [← add_mul, hsum, one_mul]
  have hcont_ext : ∀ f : C(S, ℝ), Continuous (extVal f) := by
    intro f
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x.1 ∈ S
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hfcont := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := ⟨x.1, hx⟩))
        (ε / 2) (by linarith)
      rcases hfcont with ⟨δ, hδ, hδf⟩
      -- Handle right side: either there is s ∈ S in (x, x + δ), or x is left endpoint of a gap
      have hright_side : ∃ ηR > 0, ∀ y : I01, x.1 ≤ y.1 → y.1 < x.1 + ηR →
          |extVal f y - f ⟨x.1, hx⟩| < ε := by
        by_cases hacc : ∃ s ∈ S, x.1 < s ∧ s < x.1 + δ
        · rcases hacc with ⟨s, hs, hxs, hsδ⟩
          refine ⟨s - x.1, sub_pos.mpr hxs, fun y hxy hys => ?_⟩
          have hly1 : x.1 ≤ leftPt y := le_csSup (hleft_bdd y) ⟨hx, hxy⟩
          have hly2 : leftPt y < x.1 + δ := (hleft_le y).trans_lt (by linarith)
          have hry1 : x.1 ≤ rightPt y := hxy.trans (hright_ge y)
          have hry2 : rightPt y ≤ s := csInf_le (hright_bdd y) ⟨hs, (by linarith : y.1 ≤ s)⟩
          have hL : |f ⟨leftPt y, hleft_mem y⟩ - f ⟨x.1, hx⟩| ≤ ε / 2 := by
            have := @hδf ⟨leftPt y, hleft_mem y⟩ (by
              rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hly1)]; linarith)
            simpa [Real.dist_eq] using this.le
          have hR : |f ⟨rightPt y, hright_mem y⟩ - f ⟨x.1, hx⟩| ≤ ε / 2 := by
            have := @hδf ⟨rightPt y, hright_mem y⟩ (by
              rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hry1)]; linarith)
            simpa [Real.dist_eq] using this.le
          exact (hextVal_convex_bound f y (f ⟨x.1, hx⟩) (ε / 2) hL hR).trans_lt (by linarith)
        · push Not at hacc
          by_cases hx1 : x.1 = 1
          · refine ⟨1, zero_lt_one, fun y hxy _ => ?_⟩
            have hyx : y = x := Subtype.ext (le_antisymm (y.2.2.trans_eq hx1.symm) hxy)
            rw [hyx, hextVal_mem f x hx, sub_self, abs_zero]; exact hε
          · have hlt1 : x.1 < 1 := lt_of_le_of_ne x.2.2 hx1
            let m : I01 := ⟨min 1 (x.1 + δ / 2), by
              constructor <;> [exact le_min zero_le_one (by linarith [x.2.1]); exact min_le_left _ _]⟩
            have hxm : x.1 < m.1 := lt_min hlt1 (by linarith)
            have hlm : leftPt m = x.1 := by
              apply le_antisymm
              · apply csSup_le (hleft_ne m)
                rintro s ⟨hs, hsm⟩
                by_contra hgt; push Not at hgt
                have hsδ : s < x.1 + δ := hsm.trans_lt ((min_le_right _ _).trans_lt (by linarith))
                exact not_lt_of_ge (hacc s hs hgt) hsδ
              · exact le_csSup (hleft_bdd m) ⟨hx, hxm.le⟩
            have hrm : m.1 < rightPt m := by
              have hmS : m.1 ∉ S := fun hm =>
                not_lt_of_ge (hacc m.1 hm hxm) ((min_le_right _ _).trans_lt (by linarith))
              exact lt_of_le_of_ne (hright_ge m) (fun h => hmS (h ▸ hright_mem m))
            let b := rightPt m
            have hxb : x.1 < b := hxm.trans hrm
            let M := |f ⟨b, hright_mem m⟩ - f ⟨x.1, hx⟩| + 1
            have hMpos : 0 < M := by positivity
            let ηR := min (m.1 - x.1) ((ε / (2 * M)) * (b - x.1))
            have hηR : 0 < ηR := lt_min (sub_pos.mpr hxm) (by positivity)
            refine ⟨ηR, hηR, fun y hxy hyη => ?_⟩
            rcases eq_or_lt_of_le hxy with heq | hxy'
            · have hyx : y = x := Subtype.ext heq.symm
              rw [hyx, hextVal_mem f x hx, sub_self, abs_zero]; exact hε
            · have hy1 : leftPt m < y.1 := by rw [hlm]; exact hxy'
              have hy2 : y.1 < rightPt m := by
                have : y.1 < m.1 := lt_of_lt_of_le hyη (by linarith [min_le_left (m.1 - x.1) ((ε / (2 * M)) * (b - x.1))])
                exact this.trans hrm
              have ⟨hly, hry⟩ := hconst_on_gap hy1 hy2
              have hly' : leftPt y = x.1 := hly.trans hlm
              have hne : leftPt y ≠ rightPt y := by rw [hly', hry]; exact hxb.ne
              simp only [extVal, hne, ↓reduceIte]
              have h1 : f ⟨leftPt y, hleft_mem y⟩ = f ⟨x.1, hx⟩ := by congr 1; exact Subtype.ext hly'
              have h2 : f ⟨rightPt y, hright_mem y⟩ = f ⟨b, hright_mem m⟩ := by congr 1; exact Subtype.ext hry
              rw [h1, h2, hly', hry]
              have hden : b - x.1 ≠ 0 := (sub_pos.mpr hxb).ne'
              have hsimp : (b - y.1) / (b - x.1) * f ⟨x.1, hx⟩ +
                  (y.1 - x.1) / (b - x.1) * f ⟨b, hright_mem m⟩ - f ⟨x.1, hx⟩ =
                  ((y.1 - x.1) / (b - x.1)) * (f ⟨b, hright_mem m⟩ - f ⟨x.1, hx⟩) := by
                field_simp; ring
              rw [hsimp, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hxy'.le) (sub_pos.mpr hxb).le)]
              have hfrac : (y.1 - x.1) / (b - x.1) < ε / (2 * M) := by
                rw [div_lt_iff₀ (sub_pos.mpr hxb)]
                have := min_le_right (m.1 - x.1) ((ε / (2 * M)) * (b - x.1))
                linarith
              calc (y.1 - x.1) / (b - x.1) * |f ⟨b, hright_mem m⟩ - f ⟨x.1, hx⟩|
                  ≤ (y.1 - x.1) / (b - x.1) * M :=
                    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_nonneg.mpr hxy'.le) (sub_pos.mpr hxb).le)
                _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hfrac hMpos
                _ = ε / 2 := by field_simp
                _ < ε := by linarith
      -- Handle left side symmetrically
      have hleft_side : ∃ ηL > 0, ∀ y : I01, y.1 ≤ x.1 → x.1 - ηL < y.1 →
          |extVal f y - f ⟨x.1, hx⟩| < ε := by
        by_cases hacc : ∃ s ∈ S, x.1 - δ < s ∧ s < x.1
        · rcases hacc with ⟨s, hs, hsδ, hsx⟩
          refine ⟨x.1 - s, sub_pos.mpr hsx, fun y hyx hsy => ?_⟩
          have hly1 : s ≤ leftPt y := le_csSup (hleft_bdd y) ⟨hs, (by linarith : s ≤ y.1)⟩
          have hly2 : leftPt y ≤ x.1 := (hleft_le y).trans hyx
          have hry1 : x.1 - δ < rightPt y := by linarith [hright_ge y]
          have hry2 : rightPt y ≤ x.1 := csInf_le (hright_bdd y) ⟨hx, hyx⟩
          have hL : |f ⟨leftPt y, hleft_mem y⟩ - f ⟨x.1, hx⟩| ≤ ε / 2 := by
            have := @hδf ⟨leftPt y, hleft_mem y⟩ (by
              rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hly2)]
              linarith)
            simpa [Real.dist_eq] using this.le
          have hR : |f ⟨rightPt y, hright_mem y⟩ - f ⟨x.1, hx⟩| ≤ ε / 2 := by
            have := @hδf ⟨rightPt y, hright_mem y⟩ (by
              rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hry2)]
              linarith)
            simpa [Real.dist_eq] using this.le
          exact (hextVal_convex_bound f y (f ⟨x.1, hx⟩) (ε / 2) hL hR).trans_lt (by linarith)
        · push Not at hacc
          by_cases hx0 : x.1 = 0
          · refine ⟨1, zero_lt_one, fun y hyx _ => ?_⟩
            have hyx' : y = x := Subtype.ext (le_antisymm hyx (by rw [hx0]; exact y.2.1))
            rw [hyx', hextVal_mem f x hx, sub_self, abs_zero]; exact hε
          · have hgt0 : 0 < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
            let m : I01 := ⟨max 0 (x.1 - δ / 2), by
              constructor <;> [exact le_max_left _ _; exact max_le zero_le_one (by linarith [x.2.2])]⟩
            have hmx : m.1 < x.1 := max_lt hgt0 (by linarith)
            have hrm : rightPt m = x.1 := by
              apply le_antisymm
              · exact csInf_le (hright_bdd m) ⟨hx, hmx.le⟩
              · apply le_csInf (hright_ne m)
                rintro s ⟨hs, hms⟩
                by_contra hlt; push Not at hlt
                have hsδ : x.1 - δ < s := (lt_of_lt_of_le (by linarith) (le_max_right 0 _)).trans_le hms
                exact not_lt_of_ge (hacc s hs hsδ) hlt
            have hlm : leftPt m < m.1 := by
              have hmS : m.1 ∉ S := fun hm =>
                not_lt_of_ge (hacc m.1 hm (lt_of_lt_of_le (by linarith) (le_max_right 0 _))) hmx
              exact lt_of_le_of_ne (hleft_le m) (fun h => hmS (h ▸ hleft_mem m))
            let a := leftPt m
            have hax : a < x.1 := hlm.trans hmx
            let M := |f ⟨a, hleft_mem m⟩ - f ⟨x.1, hx⟩| + 1
            have hMpos : 0 < M := by positivity
            let ηL := min (x.1 - m.1) ((ε / (2 * M)) * (x.1 - a))
            have hηL : 0 < ηL := lt_min (sub_pos.mpr hmx) (by positivity)
            refine ⟨ηL, hηL, fun y hyx hyη => ?_⟩
            rcases eq_or_lt_of_le hyx with heq | hyx'
            · have hyx' : y = x := Subtype.ext heq
              rw [hyx', hextVal_mem f x hx, sub_self, abs_zero]; exact hε
            · have hy1 : leftPt m < y.1 := by
                have : m.1 < y.1 := by linarith [min_le_left (x.1 - m.1) ((ε / (2 * M)) * (x.1 - a))]
                exact hlm.trans this
              have hy2 : y.1 < rightPt m := by rw [hrm]; exact hyx'
              have ⟨hly, hry⟩ := hconst_on_gap hy1 hy2
              have hry' : rightPt y = x.1 := hry.trans hrm
              have hne : leftPt y ≠ rightPt y := by rw [hly, hry']; exact hax.ne
              simp only [extVal, hne, ↓reduceIte]
              have h1 : f ⟨leftPt y, hleft_mem y⟩ = f ⟨a, hleft_mem m⟩ := by congr 1; exact Subtype.ext hly
              have h2 : f ⟨rightPt y, hright_mem y⟩ = f ⟨x.1, hx⟩ := by congr 1; exact Subtype.ext hry'
              rw [h1, h2, hly, hry']
              have hden : x.1 - a ≠ 0 := (sub_pos.mpr hax).ne'
              have hsimp : (x.1 - y.1) / (x.1 - a) * f ⟨a, hleft_mem m⟩ +
                  (y.1 - a) / (x.1 - a) * f ⟨x.1, hx⟩ - f ⟨x.1, hx⟩ =
                  ((x.1 - y.1) / (x.1 - a)) * (f ⟨a, hleft_mem m⟩ - f ⟨x.1, hx⟩) := by
                field_simp; ring
              rw [hsimp, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hyx'.le) (sub_pos.mpr hax).le)]
              have hfrac : (x.1 - y.1) / (x.1 - a) < ε / (2 * M) := by
                rw [div_lt_iff₀ (sub_pos.mpr hax)]
                have := min_le_right (x.1 - m.1) ((ε / (2 * M)) * (x.1 - a))
                linarith
              calc (x.1 - y.1) / (x.1 - a) * |f ⟨a, hleft_mem m⟩ - f ⟨x.1, hx⟩|
                  ≤ (x.1 - y.1) / (x.1 - a) * M :=
                    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_nonneg.mpr hyx'.le) (sub_pos.mpr hax).le)
                _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hfrac hMpos
                _ = ε / 2 := by field_simp
                _ < ε := by linarith
      rcases hright_side with ⟨ηR, hηR, hR⟩
      rcases hleft_side with ⟨ηL, hηL, hL⟩
      refine ⟨min ηR ηL, lt_min hηR hηL, fun y hy => ?_⟩
      rw [hextVal_mem f x hx, Real.dist_eq]
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hy
      rcases le_or_gt x.1 y.1 with hle | hgt
      · exact hR y hle (by linarith [min_le_left ηR ηL])
      · exact hL y hgt.le (by linarith [min_le_right ηR ηL])
    · -- x ∉ S: extVal f is affine on the open interval (leftPt x, rightPt x)
      have hlx : leftPt x < x.1 := lt_of_le_of_ne (hleft_le x) (fun h => hx (h ▸ hleft_mem x))
      have hrx : x.1 < rightPt x := lt_of_le_of_ne (hright_ge x) (fun h => hx (h ▸ hright_mem x))
      have hopen : IsOpen { y : I01 | leftPt x < y.1 ∧ y.1 < rightPt x } :=
        (isOpen_lt continuous_const continuous_subtype_val).inter
          (isOpen_lt continuous_subtype_val continuous_const)
      have hev : extVal f =ᶠ[𝓝 x] fun y : I01 =>
          ((rightPt x - y.1) / (rightPt x - leftPt x)) * f ⟨leftPt x, hleft_mem x⟩ +
          ((y.1 - leftPt x) / (rightPt x - leftPt x)) * f ⟨rightPt x, hright_mem x⟩ := by
        filter_upwards [hopen.mem_nhds ⟨hlx, hrx⟩] with y ⟨hy1, hy2⟩
        have ⟨hly, hry⟩ := hconst_on_gap hy1 hy2
        have hne : leftPt y ≠ rightPt y := by rw [hly, hry]; linarith
        simp only [extVal, hne, ↓reduceIte]
        have h1 : f ⟨leftPt y, hleft_mem y⟩ = f ⟨leftPt x, hleft_mem x⟩ := by
          congr 1; exact Subtype.ext hly
        have h2 : f ⟨rightPt y, hright_mem y⟩ = f ⟨rightPt x, hright_mem x⟩ := by
          congr 1; exact Subtype.ext hry
        rw [h1, h2, hly, hry]
      have haff : Continuous fun y : I01 =>
          ((rightPt x - y.1) / (rightPt x - leftPt x)) * f ⟨leftPt x, hleft_mem x⟩ +
          ((y.1 - leftPt x) / (rightPt x - leftPt x)) * f ⟨rightPt x, hright_mem x⟩ := by
        fun_prop
      exact haff.continuousAt.congr hev.symm
  let iLin : C(S, ℝ) →ₗ[ℝ] C(I01, ℝ) :=
    { toFun := fun f => ⟨extVal f, hcont_ext f⟩
      map_add' := fun f₁ f₂ => by
        ext x
        change extVal (f₁ + f₂) x = extVal f₁ x + extVal f₂ x
        simp only [extVal, ContinuousMap.add_apply]
        split_ifs <;> ring
      map_smul' := fun c f => by
        ext x
        change extVal (c • f) x = c * extVal f x
        simp only [extVal, ContinuousMap.smul_apply, smul_eq_mul]
        split_ifs <;> ring }
  let i : C(S, ℝ) →L[ℝ] C(I01, ℝ) :=
    iLin.mkContinuous 1 (fun f => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      change |extVal f x| ≤ ‖f‖
      have h := hextVal_convex_bound f x 0 ‖f‖
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨leftPt x, hleft_mem x⟩)
        (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨rightPt x, hright_mem x⟩)
      simpa using h)
  let rLin : C(I01, ℝ) →ₗ[ℝ] C(S, ℝ) :=
    { toFun := fun g => ⟨fun s => g ⟨s.1, hS_sub s.2⟩,
        g.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  let r : C(I01, ℝ) →L[ℝ] C(S, ℝ) :=
    rLin.mkContinuous 1 (fun g => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
      intro s
      exact ContinuousMap.norm_coe_le_norm g ⟨s.1, hS_sub s.2⟩)
  refine ⟨i, r, ?_⟩
  ext f s
  exact hextVal_mem f ⟨s.1, hS_sub s.2⟩ s.2

private lemma isComplemented_cantor_I01 : BanachComplemented C(Cantor, ℝ) C(I01, ℝ) := by
  let S : Set ℝ := Set.range cantorVal
  have hS_compact : IsCompact S := by
    simpa [S, Set.image_univ] using isCompact_univ.image continuous_cantorVal
  have hS_closed : IsClosed S := hS_compact.isClosed
  have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨ω, rfl⟩; exact cantorVal_mem_Icc ω
  have h0 : (0 : ℝ) ∈ S := ⟨fun _ => false, by simp [cantorVal]⟩
  have h1 : (1 : ℝ) ∈ S := ⟨fun _ => true, by simpa [cantorVal] using cantor_tsum_one⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
  let eEquiv : Cantor ≃ S := Equiv.ofBijective (fun ω => ⟨cantorVal ω, ⟨ω, rfl⟩⟩)
    ⟨fun _ _ h => cantorVal_injective (congrArg Subtype.val h), fun ⟨_, ω, h⟩ => ⟨ω, Subtype.ext h⟩⟩
  let hHomeo : Cantor ≃ₜ S :=
    Continuous.homeoOfEquivCompactToT2 (f := eEquiv) (continuous_cantorVal.subtype_mk _)
  exact (BanachComplemented.of_equiv (continuousMapEquivOfHomeomorph hHomeo)).trans
    (isComplemented_closed_subset_I01 S hS_closed hS_sub h0 h1)

/-! ### Section 4: Milutin averaging operator on `(Cantor × Cantor) × (Cantor × Cantor) → I01 × I01` -/

private def foldI (t : ℝ) : I01 :=
  ⟨(1 - Real.cos (2 * Real.pi * t)) / 2, by
    have h1 := Real.neg_one_le_cos (2 * Real.pi * t)
    have h2 := Real.cos_le_one (2 * Real.pi * t)
    constructor <;> linarith⟩

private lemma continuous_foldI : Continuous foldI := by
  unfold foldI; fun_prop

private lemma foldI_add_int (t : ℝ) (k : ℤ) : foldI (t + k) = foldI t := by
  apply Subtype.ext
  change (1 - Real.cos (2 * Real.pi * (t + k))) / 2 = (1 - Real.cos (2 * Real.pi * t)) / 2
  have : 2 * Real.pi * (t + k) = 2 * Real.pi * t + k * (2 * Real.pi) := by ring
  rw [this, Real.cos_add_int_mul_two_pi]

private def unfoldI (x : I01) : ℝ :=
  Real.arccos (1 - 2 * x.1) / (2 * Real.pi)

private lemma continuous_unfoldI : Continuous unfoldI := by
  unfold unfoldI; fun_prop

private lemma foldI_unfoldI (x : I01) : foldI (unfoldI x) = x := by
  apply Subtype.ext
  change (1 - Real.cos (2 * Real.pi * (Real.arccos (1 - 2 * x.1) / (2 * Real.pi)))) / 2 = x.1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpi, Real.cos_arccos (by linarith [x.2.2]) (by linarith [x.2.1])]
  ring

private def binTheta (ω : Cantor) : ℝ :=
  ∑' n : ℕ, (if ω n then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (n + 1)

private lemma binTheta_summable (ω : Cantor) :
    Summable (fun n : ℕ => (if ω n then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (n + 1)) := by
  have hs : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
    have h0 := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [pow_succ] using h0.mul_right (1 / 2 : ℝ)
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) hs
  split_ifs
  · rw [one_mul]
  · rw [zero_mul]; positivity

private lemma continuous_binTheta : Continuous binTheta := by
  have hs : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) := by
    have h0 := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [pow_succ] using h0.mul_right (1 / 2 : ℝ)
  refine continuous_tsum (fun n => ?_) hs (fun n ω => ?_)
  · have h : Continuous (fun b : Bool => (if b then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (n + 1)) :=
      continuous_of_discreteTopology
    exact h.comp (continuous_apply n)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]; positivity

private def binSigma (x : ℝ) : Cantor :=
  fun n => decide (Nat.floor (Int.fract x * (2 : ℝ) ^ (n + 1)) % 2 = 1)

private lemma binTheta_binSigma (x : ℝ) : binTheta (binSigma x) = Int.fract x := by
  let y := Int.fract x
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (if binSigma x n then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ (n + 1)) =
      (Nat.floor (y * (2 : ℝ) ^ N) : ℝ) / (2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_one, div_one]
      have hfl : Nat.floor y = 0 := Nat.floor_eq_zero.mpr (Int.fract_lt_one x)
      simp [hfl]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hmul : y * (2 : ℝ) ^ (N + 1) = 2 * (y * (2 : ℝ) ^ N) := by rw [pow_succ]; ring
      have hfl_div : Nat.floor (y * (2 : ℝ) ^ (N + 1)) / 2 = Nat.floor (y * (2 : ℝ) ^ N) := by
        have hyN : 0 ≤ y * (2 : ℝ) ^ N := by positivity
        apply Nat.div_eq_of_lt_le
        · rw [Nat.le_floor_iff (by positivity), hmul]
          push_cast
          linarith [Nat.floor_le hyN]
        · rw [Nat.floor_lt (by positivity), hmul]
          push_cast
          linarith [Nat.lt_floor_add_one (y * (2 : ℝ) ^ N)]
      have hmod_eq : (if binSigma x N then (1 : ℝ) else 0) =
          ((Nat.floor (y * (2 : ℝ) ^ (N + 1)) % 2 : ℕ) : ℝ) := by
        rcases Nat.mod_two_eq_zero_or_one (Nat.floor (y * (2 : ℝ) ^ (N + 1))) with h0 | h1
        · simp [binSigma, y, h0]
        · simp [binSigma, y, h1]
      have hdivmod : (Nat.floor (y * (2 : ℝ) ^ (N + 1)) : ℝ) =
          2 * (Nat.floor (y * (2 : ℝ) ^ N) : ℝ) +
          ((Nat.floor (y * (2 : ℝ) ^ (N + 1)) % 2 : ℕ) : ℝ) := by
        have h := (Nat.div_add_mod (Nat.floor (y * (2 : ℝ) ^ (N + 1))) 2).symm
        rw [hfl_div] at h
        exact_mod_cast h
      rw [hmod_eq, hdivmod, one_div_pow, pow_succ]
      field_simp
  have htend : Tendsto (fun N : ℕ => (Nat.floor (y * (2 : ℝ) ^ N) : ℝ) / (2 : ℝ) ^ N)
      atTop (𝓝 y) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun N : ℕ => y - (1 / 2 : ℝ) ^ N) (h := fun _ => y) ?_ tendsto_const_nhds ?_ ?_
    · have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa using tendsto_const_nhds.sub h0
    · intro N
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      rw [le_div_iff₀ h2pos, sub_mul, one_div_pow, div_mul_cancel₀ (1 : ℝ) h2pos.ne']
      linarith [Nat.lt_floor_add_one (y * (2 : ℝ) ^ N)]
    · intro N
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      rw [div_le_iff₀ h2pos]
      exact Nat.floor_le (by positivity)
  have hsum := (binTheta_summable (binSigma x)).hasSum.tendsto_sum_nat
  simp_rw [hpartial] at hsum
  exact tendsto_nhds_unique hsum htend

private lemma measurable_binSigma : Measurable binSigma := by
  rw [measurable_pi_iff]
  intro n
  have h1 : Measurable (fun x : ℝ => Int.fract x * (2 : ℝ) ^ (n + 1)) :=
    measurable_fract.mul measurable_const
  have h2 : Measurable (fun x : ℝ => Nat.floor (Int.fract x * (2 : ℝ) ^ (n + 1))) :=
    Nat.measurable_floor.comp h1
  exact (measurable_of_countable (fun k : ℕ => decide (k % 2 = 1))).comp h2

private def dyadicSet : Set ℝ :=
  ⋃ (k : ℕ) (m : ℤ), {(m : ℝ) / (2 : ℝ) ^ k}

private lemma countable_dyadicSet : dyadicSet.Countable :=
  Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_singleton _

private lemma continuousAt_binSigma_of_not_dyadic {x : ℝ} (hx : x ∉ dyadicSet) :
    ContinuousAt binSigma x := by
  rw [continuousAt_pi]
  intro n
  have hnotint : ∀ m : ℤ, x * (2 : ℝ) ^ (n + 1) ≠ (m : ℝ) := by
    intro m hm
    apply hx
    simp only [dyadicSet, Set.mem_iUnion, Set.mem_singleton_iff]
    refine ⟨n + 1, m, ?_⟩
    have hpos : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    exact (eq_div_iff hpos).mpr hm
  have hnotint0 : ∀ m : ℤ, x ≠ (m : ℝ) := by
    intro m hm
    apply hx
    simp only [dyadicSet, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨0, m, by simpa using hm⟩
  have hfl_const : (fun y : ℝ => Int.floor y) =ᶠ[𝓝 x] fun _ => Int.floor x := by
    have h1 : (Int.floor x : ℝ) < x :=
      lt_of_le_of_ne (Int.floor_le x) (Ne.symm (hnotint0 (Int.floor x)))
    have h2 : x < (Int.floor x : ℝ) + 1 := Int.lt_floor_add_one x
    filter_upwards [Ioo_mem_nhds h1 h2] with y ⟨hy1, hy2⟩
    exact Int.floor_eq_iff.mpr ⟨hy1.le, hy2⟩
  have hval_not_nat : ∀ k : ℕ, Int.fract x * (2 : ℝ) ^ (n + 1) ≠ (k : ℝ) := by
    intro k hk
    have hpow : ((2 : ℕ) ^ (n + 1) : ℝ) = (2 : ℝ) ^ (n + 1) := by norm_cast
    apply hnotint (k + Int.floor x * (2 : ℤ) ^ (n + 1))
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    have hfr : Int.fract x = x - Int.floor x := rfl
    rw [hfr, sub_mul] at hk
    linarith
  let c := Nat.floor (Int.fract x * (2 : ℝ) ^ (n + 1))
  have hc1 : (c : ℝ) < Int.fract x * (2 : ℝ) ^ (n + 1) :=
    lt_of_le_of_ne (Nat.floor_le (by positivity)) (Ne.symm (hval_not_nat c))
  have hc2 : Int.fract x * (2 : ℝ) ^ (n + 1) < (c : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcont_lin : ContinuousAt (fun y : ℝ => (y - (Int.floor x : ℝ)) * (2 : ℝ) ^ (n + 1)) x :=
    ((continuous_id.sub continuous_const).mul continuous_const).continuousAt
  have hmem_lin : (fun y : ℝ => (y - (Int.floor x : ℝ)) * (2 : ℝ) ^ (n + 1)) ⁻¹'
      Set.Ioo (c : ℝ) ((c : ℝ) + 1) ∈ 𝓝 x :=
    hcont_lin.preimage_mem_nhds (Ioo_mem_nhds hc1 hc2)
  have hev : (fun y : ℝ => binSigma y n) =ᶠ[𝓝 x] fun _ => binSigma x n := by
    filter_upwards [hfl_const, hmem_lin] with y hyfl ⟨hyl, hyu⟩
    have hyfr : Int.fract y * (2 : ℝ) ^ (n + 1) = (y - (Int.floor x : ℝ)) * (2 : ℝ) ^ (n + 1) := by
      simp only [Int.fract, hyfl]
    have hnfl : Nat.floor (Int.fract y * (2 : ℝ) ^ (n + 1)) = c := by
      rw [hyfr]
      exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg c) hyl.le)).mpr ⟨hyl.le, hyu⟩
    simp only [binSigma, hnfl, c]
  exact continuousAt_const.congr hev.symm

private lemma isComplemented_I01sq_cantor4 :
    BanachComplemented C(I01 × I01, ℝ) C((Cantor × Cantor) × (Cantor × Cantor), ℝ) := by
  let Φ : (Cantor × Cantor) × (Cantor × Cantor) → I01 × I01 :=
    fun p => (foldI (binTheta p.1.1 + binTheta p.1.2), foldI (binTheta p.2.1 + binTheta p.2.2))
  have hΦ_cont : Continuous Φ :=
    (continuous_foldI.comp ((continuous_binTheta.comp (continuous_fst.comp continuous_fst)).add
      (continuous_binTheta.comp (continuous_snd.comp continuous_fst)))).prodMk
    (continuous_foldI.comp ((continuous_binTheta.comp (continuous_fst.comp continuous_snd)).add
      (continuous_binTheta.comp (continuous_snd.comp continuous_snd))))
  let iLin : C(I01 × I01, ℝ) →ₗ[ℝ] C((Cantor × Cantor) × (Cantor × Cantor), ℝ) :=
    { toFun := fun f => ⟨fun p => f (Φ p), f.continuous.comp hΦ_cont⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  let i : C(I01 × I01, ℝ) →L[ℝ] C((Cantor × Cantor) × (Cantor × Cantor), ℝ) :=
    iLin.mkContinuous 1 (fun f => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro p
      exact ContinuousMap.norm_coe_le_norm f (Φ p))
  -- Product Lebesgue probability measure on (0, 1) × (0, 1)
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μ₂ : Measure (ℝ × ℝ) := μ₁.prod μ₁
  have hμ₁_prob : IsProbabilityMeasure μ₁ := by
    constructor
    simp [μ₁, Real.volume_Ioo]
  have hμ₂_prob : IsProbabilityMeasure μ₂ := inferInstance
  let avgArg (xy : I01 × I01) (st : ℝ × ℝ) : (Cantor × Cantor) × (Cantor × Cantor) :=
    ((binSigma (unfoldI xy.1 - st.1), binSigma st.1),
      (binSigma (unfoldI xy.2 - st.2), binSigma st.2))
  have hmeas_arg : ∀ xy : I01 × I01, Measurable (avgArg xy) := by
    intro xy
    have h1 : Measurable (fun st : ℝ × ℝ => binSigma (unfoldI xy.1 - st.1)) :=
      measurable_binSigma.comp (measurable_const.sub measurable_fst)
    have h2 : Measurable (fun st : ℝ × ℝ => binSigma st.1) :=
      measurable_binSigma.comp measurable_fst
    have h3 : Measurable (fun st : ℝ × ℝ => binSigma (unfoldI xy.2 - st.2)) :=
      measurable_binSigma.comp (measurable_const.sub measurable_snd)
    have h4 : Measurable (fun st : ℝ × ℝ => binSigma st.2) :=
      measurable_binSigma.comp measurable_snd
    exact (h1.prodMk h2).prodMk (h3.prodMk h4)
  have hint_arg : ∀ (F : C((Cantor × Cantor) × (Cantor × Cantor), ℝ)) (xy : I01 × I01),
      Integrable (fun st : ℝ × ℝ => F (avgArg xy st)) μ₂ := by
    intro F xy
    refine Integrable.of_bound (F.continuous.measurable.comp (hmeas_arg xy)).aestronglyMeasurable
      ‖F‖ (ae_of_all _ fun st => ContinuousMap.norm_coe_le_norm F (avgArg xy st))
  let rFun (F : C((Cantor × Cantor) × (Cantor × Cantor), ℝ)) (xy : I01 × I01) : ℝ :=
    ∫ st, F (avgArg xy st) ∂μ₂
  have hr_cont : ∀ F : C((Cantor × Cantor) × (Cantor × Cantor), ℝ), Continuous (rFun F) := by
    intro F
    rw [continuous_iff_seqContinuous]
    intro u xy hu
    have hu1 : Tendsto (fun k => unfoldI (u k).1) atTop (𝓝 (unfoldI xy.1)) :=
      (continuous_unfoldI.tendsto xy.1).comp (continuous_fst.tendsto xy |>.comp hu)
    have hu2 : Tendsto (fun k => unfoldI (u k).2) atTop (𝓝 (unfoldI xy.2)) :=
      (continuous_unfoldI.tendsto xy.2).comp (continuous_snd.tendsto xy |>.comp hu)
    let bad1 : Set ℝ := (fun d => unfoldI xy.1 - d) '' dyadicSet
    let bad2 : Set ℝ := (fun d => unfoldI xy.2 - d) '' dyadicSet
    have hbad1_zero : μ₁ bad1 = 0 := by
      have hc : bad1.Countable := countable_dyadicSet.image _
      exact le_antisymm
        ((Measure.restrict_apply_le (Set.Ioo (0 : ℝ) 1) bad1).trans (hc.measure_zero volume).le)
        bot_le
    have hbad2_zero : μ₁ bad2 = 0 := by
      have hc : bad2.Countable := countable_dyadicSet.image _
      exact le_antisymm
        ((Measure.restrict_apply_le (Set.Ioo (0 : ℝ) 1) bad2).trans (hc.measure_zero volume).le)
        bot_le
    have hae1 : ∀ᵐ st ∂μ₂, unfoldI xy.1 - st.1 ∉ dyadicSet := by
      rw [ae_iff]
      have hm0 : μ₂ (bad1 ×ˢ Set.univ) = 0 := by
        rw [Measure.prod_prod, hbad1_zero, zero_mul]
      refine measure_mono_null (fun st hs => ?_) hm0
      simp only [Set.mem_ofPred_eq, not_not] at hs
      exact ⟨⟨unfoldI xy.1 - st.1, hs, by ring⟩, Set.mem_univ _⟩
    have hae2 : ∀ᵐ st ∂μ₂, unfoldI xy.2 - st.2 ∉ dyadicSet := by
      rw [ae_iff]
      have hm0 : μ₂ (Set.univ ×ˢ bad2) = 0 := by
        rw [Measure.prod_prod, hbad2_zero, mul_zero]
      refine measure_mono_null (fun st hs => ?_) hm0
      simp only [Set.mem_ofPred_eq, not_not] at hs
      exact ⟨Set.mem_univ _, ⟨unfoldI xy.2 - st.2, hs, by ring⟩⟩
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun k => (F.continuous.measurable.comp (hmeas_arg (u k))).aestronglyMeasurable)
      (integrable_const ‖F‖)
      (fun k => ae_of_all _ fun st => ContinuousMap.norm_coe_le_norm F (avgArg (u k) st)) ?_
    filter_upwards [hae1, hae2] with st hst1 hst2
    have hc1 : Tendsto (fun k => binSigma (unfoldI (u k).1 - st.1)) atTop
        (𝓝 (binSigma (unfoldI xy.1 - st.1))) :=
      (continuousAt_binSigma_of_not_dyadic hst1).tendsto.comp (hu1.sub tendsto_const_nhds)
    have hc2 : Tendsto (fun k => binSigma (unfoldI (u k).2 - st.2)) atTop
        (𝓝 (binSigma (unfoldI xy.2 - st.2))) :=
      (continuousAt_binSigma_of_not_dyadic hst2).tendsto.comp (hu2.sub tendsto_const_nhds)
    have harg : Tendsto (fun k => avgArg (u k) st) atTop (𝓝 (avgArg xy st)) :=
      (hc1.prodMk_nhds tendsto_const_nhds).prodMk_nhds (hc2.prodMk_nhds tendsto_const_nhds)
    exact (F.continuous.tendsto (avgArg xy st)).comp harg
  let rLin : C((Cantor × Cantor) × (Cantor × Cantor), ℝ) →ₗ[ℝ] C(I01 × I01, ℝ) :=
    { toFun := fun F => ⟨rFun F, hr_cont F⟩
      map_add' := fun F₁ F₂ => by
        ext xy
        exact integral_add (hint_arg F₁ xy) (hint_arg F₂ xy)
      map_smul' := fun c F => by
        ext xy
        exact integral_const_mul c _ }
  let r : C((Cantor × Cantor) × (Cantor × Cantor), ℝ) →L[ℝ] C(I01 × I01, ℝ) :=
    rLin.mkContinuous 1 (fun F => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg F)]
      intro xy
      change ‖∫ st, F (avgArg xy st) ∂μ₂‖ ≤ ‖F‖
      have h := norm_integral_le_of_norm_le_const (μ := μ₂)
        (ae_of_all _ fun st => ContinuousMap.norm_coe_le_norm F (avgArg xy st))
      simpa using h)
  refine ⟨i, r, ?_⟩
  ext f xy
  change ∫ st, f (Φ (avgArg xy st)) ∂μ₂ = f xy
  have hconst : ∀ st : ℝ × ℝ, f (Φ (avgArg xy st)) = f xy := by
    intro st
    congr 1
    apply Prod.ext
    · change foldI (binTheta (binSigma (unfoldI xy.1 - st.1)) + binTheta (binSigma st.1)) = xy.1
      rw [binTheta_binSigma, binTheta_binSigma]
      have hdiff : Int.fract (unfoldI xy.1 - st.1) + Int.fract st.1 =
          unfoldI xy.1 + ((-Int.floor (unfoldI xy.1 - st.1) - Int.floor st.1 : ℤ) : ℝ) := by
        simp only [Int.fract, Int.cast_sub, Int.cast_neg]
        ring
      rw [hdiff, foldI_add_int, foldI_unfoldI]
    · change foldI (binTheta (binSigma (unfoldI xy.2 - st.2)) + binTheta (binSigma st.2)) = xy.2
      rw [binTheta_binSigma, binTheta_binSigma]
      have hdiff : Int.fract (unfoldI xy.2 - st.2) + Int.fract st.2 =
          unfoldI xy.2 + ((-Int.floor (unfoldI xy.2 - st.2) - Int.floor st.2 : ℤ) : ℝ) := by
        simp only [Int.fract, Int.cast_sub, Int.cast_neg]
        ring
      rw [hdiff, foldI_add_int, foldI_unfoldI]
  simp [hconst]

/-! ### Section 5: Final assembly -/

private def cantor4HomeoCantor : (Cantor × Cantor) × (Cantor × Cantor) ≃ₜ Cantor :=
  { toFun := fun p n =>
      match n % 4 with
      | 0 => p.1.1 (n / 4)
      | 1 => p.1.2 (n / 4)
      | 2 => p.2.1 (n / 4)
      | _ => p.2.2 (n / 4)
    invFun := fun ω =>
      ((fun k => ω (4 * k), fun k => ω (4 * k + 1)),
        (fun k => ω (4 * k + 2), fun k => ω (4 * k + 3)))
    left_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by
      apply Prod.ext <;> apply Prod.ext <;> ext k
      · have h1 : (4 * k) % 4 = 0 := by omega
        have h2 : (4 * k) / 4 = k := by omega
        simp [h1, h2]
      · have h1 : (4 * k + 1) % 4 = 1 := by omega
        have h2 : (4 * k + 1) / 4 = k := by omega
        simp [h1, h2]
      · have h1 : (4 * k + 2) % 4 = 2 := by omega
        have h2 : (4 * k + 2) / 4 = k := by omega
        simp [h1, h2]
      · have h1 : (4 * k + 3) % 4 = 3 := by omega
        have h2 : (4 * k + 3) / 4 = k := by omega
        simp [h1, h2]
    right_inv := fun ω => by
      ext n
      have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
      have hdm : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
      interval_cases h : n % 4
      · simp only [h]; exact congrArg ω (by omega)
      · simp only [h]; exact congrArg ω (by omega)
      · simp only [h]; exact congrArg ω (by omega)
      · simp only [h]; exact congrArg ω (by omega)
    continuous_toFun := by
      rw [continuous_pi_iff]
      intro n
      have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
      interval_cases h : n % 4 <;> simp
      · exact (continuous_apply _).comp (continuous_fst.comp continuous_fst)
      · exact (continuous_apply _).comp (continuous_snd.comp continuous_fst)
      · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
      · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
    continuous_invFun :=
      ((continuous_pi fun _ => continuous_apply _).prodMk
        (continuous_pi fun _ => continuous_apply _)).prodMk
      ((continuous_pi fun _ => continuous_apply _).prodMk
        (continuous_pi fun _ => continuous_apply _)) }

private lemma isComplemented_I01_I01sq : BanachComplemented C(I01, ℝ) C(I01 × I01, ℝ) := by
  let iLin : C(I01, ℝ) →ₗ[ℝ] C(I01 × I01, ℝ) :=
    { toFun := fun f => ⟨fun p => f p.1, f.continuous.comp continuous_fst⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  let i : C(I01, ℝ) →L[ℝ] C(I01 × I01, ℝ) :=
    iLin.mkContinuous 1 (fun f => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro p; exact ContinuousMap.norm_coe_le_norm f p.1)
  let rLin : C(I01 × I01, ℝ) →ₗ[ℝ] C(I01, ℝ) :=
    { toFun := fun g => ⟨fun x => g (x, ⟨0, le_rfl, zero_le_one⟩),
        g.continuous.comp (continuous_id.prodMk continuous_const)⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
  let r : C(I01 × I01, ℝ) →L[ℝ] C(I01, ℝ) :=
    rLin.mkContinuous 1 (fun g => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
      intro x; exact ContinuousMap.norm_coe_le_norm g (x, ⟨0, le_rfl, zero_le_one⟩))
  exact ⟨i, r, by ext f x; rfl⟩

private lemma isComplemented_I01sq_I01 : BanachComplemented C(I01 × I01, ℝ) C(I01, ℝ) :=
  isComplemented_I01sq_cantor4.trans
    ((BanachComplemented.of_equiv (continuousMapEquivOfHomeomorph cantor4HomeoCantor)).trans
      isComplemented_cantor_I01)

private lemma isComplemented_c0_I01 : BanachComplemented C₀(ℕ, C(I01, ℝ)) C(I01, ℝ) := by
  let hP : I01 ≃ₜ I01 × Unit :=
    { toFun := fun x => (x, ())
      invFun := fun p => p.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ()⟩ => rfl
      continuous_toFun := continuous_id.prodMk continuous_const
      continuous_invFun := continuous_fst }
  let e : C(I01, ℝ) ≃L[ℝ] C(I01 × Unit, ℝ) := continuousMapEquivOfHomeomorph hP
  exact (BanachComplemented.of_equiv (c0Congr e)).trans
    ((isComplemented_c0_C_I_prod Unit).trans (BanachComplemented.of_equiv e.symm))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249207.main) := by
  rw [not_isEmpty_iff]
  obtain ⟨e⟩ := pelczynski_iso isComplemented_I01_I01sq isComplemented_I01sq_I01
    isComplemented_c0_I01 (isComplemented_c0_C_I_prod I01)
  exact ⟨e.toHomeomorph⟩

end
