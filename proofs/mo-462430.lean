import OMAStatements.S_mo_462430
import Mathlib

namespace OMA.Mo462430Proof

open Filter MeasureTheory ProbabilityTheory

open scoped Topology ENNReal ProbabilityTheory

private noncomputable def μ0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma μ0_univ : μ0 Set.univ = 1 := by
  simp [μ0, Real.volume_Icc]

private instance : IsProbabilityMeasure μ0 := ⟨μ0_univ⟩

private lemma μ0_Iic {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    μ0 (Set.Iic p) = ENNReal.ofReal p := by
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic p = Set.Icc 0 p := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hp1⟩, h2⟩⟩
  rw [μ0, Measure.restrict_apply measurableSet_Iic, Set.inter_comm, hinter, Real.volume_Icc, sub_zero]

private lemma μ0_Ioi {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    μ0 (Set.Ioi p) = ENNReal.ofReal (1 - p) := by
  have hcompl : Set.Ioi p = (Set.Iic p)ᶜ := by ext x; simp
  rw [hcompl, measure_compl measurableSet_Iic (measure_ne_top μ0 _), measure_univ, μ0_Iic hp0 hp1,
    ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp0]

private lemma integral_piecewise_Iic_μ0 {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ u, (if u ≤ p then a else b) ∂μ0 = p * a + (1 - p) * b := by
  have hfun : (fun u => if u ≤ p then a else b) =
      Set.piecewise (Set.Iic p) (fun _ => a) (fun _ => b) := by
    ext u; rfl
  rw [hfun, integral_piecewise measurableSet_Iic (integrableOn_const) (integrableOn_const),
    setIntegral_const, setIntegral_const]
  have hcompl : (Set.Iic p)ᶜ = Set.Ioi p := by ext x; simp
  rw [Measure.real_def, μ0_Iic hp0 hp1, ENNReal.toReal_ofReal hp0,
    Measure.real_def, hcompl, μ0_Ioi hp0 hp1, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul, smul_eq_mul]

private noncomputable def P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ => μ0)

private instance isProb_P : IsProbabilityMeasure P := by
  unfold P
  infer_instance

private noncomputable def ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq n := Filtration.piFinset (X := fun _ : ℕ => ℝ) (Finset.Iic n)
  mono' _ _ h := (Filtration.piFinset (X := fun _ : ℕ => ℝ)).mono (Finset.Iic_subset_Iic.mpr h)
  le' n := (Filtration.piFinset (X := fun _ : ℕ => ℝ)).le (Finset.Iic n)

private lemma measurable_eval_ℱ {i n : ℕ} (hin : i ≤ n) :
    Measurable[ℱ n] (fun ω : ℕ → ℝ => ω i) := by
  have hcomp : (fun ω : ℕ → ℝ => ω i) =
      (fun f : (j : Finset.Iic n) → ℝ => f ⟨i, Finset.mem_Iic.mpr hin⟩) ∘
        (Finset.Iic n : Set ℕ).domRestrict := rfl
  rw [hcomp]
  exact (measurable_pi_apply _).comp (measurable_iff_comap_le.mpr le_rfl)

private noncomputable def XS : ℕ → (ℕ → ℝ) → ℝ × ℝ
  | 0, _ => (1, 1)
  | n + 1, ω =>
    let prev := (XS n ω).2
    let x := if ω (n + 1) ≤ prev ^ (-3 / 2 : ℝ) then Real.sqrt prev else 1 / Real.sqrt (n + 2)
    (x, prev + x ^ 2)

private noncomputable def X (n : ℕ) (ω : ℕ → ℝ) : ℝ := (XS n ω).1
private noncomputable def S (n : ℕ) (ω : ℕ → ℝ) : ℝ := (XS n ω).2

private lemma one_le_S (n : ℕ) (ω : ℕ → ℝ) : 1 ≤ S n ω := by
  induction n with
  | zero => simp [S, XS]
  | succ n ih =>
    simp only [S, XS]
    have hsq : 0 ≤ (if ω (n + 1) ≤ (XS n ω).2 ^ (-3 / 2 : ℝ) then
        Real.sqrt (XS n ω).2 else 1 / Real.sqrt (n + 2)) ^ 2 := sq_nonneg _
    change 1 ≤ S n ω + _ at *
    linarith

private lemma S_le_two_pow (n : ℕ) (ω : ℕ → ℝ) : S n ω ≤ 2 ^ n := by
  induction n with
  | zero => simp [S, XS]
  | succ n ih =>
    have h1 : 1 ≤ (XS n ω).2 := one_le_S n ω
    have hX2 : (X (n + 1) ω) ^ 2 ≤ S n ω := by
      simp only [X, S, XS]
      split_ifs
      · rw [Real.sq_sqrt (by linarith)]
      · rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
        have hpos : (1 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
        have hle1 : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
    have hS : S (n + 1) ω = S n ω + (X (n + 1) ω) ^ 2 := rfl
    have hp : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := pow_succ' 2 n
    linarith

private lemma X_pos (n : ℕ) (ω : ℕ → ℝ) : 0 < X n ω := by
  cases n with
  | zero => simp [X, XS]
  | succ n =>
    have h1 : 1 ≤ (XS n ω).2 := one_le_S n ω
    simp only [X, XS]
    split_ifs
    · exact Real.sqrt_pos.mpr (by linarith)
    · positivity

private lemma X_sq_ge_inv (n : ℕ) (ω : ℕ → ℝ) (hn : 1 ≤ n) :
    1 / (n + 1 : ℝ) ≤ (X n ω) ^ 2 := by
  cases n with
  | zero => omega
  | succ n =>
    have h1 : 1 ≤ (XS n ω).2 := one_le_S n ω
    simp only [X, XS]
    split_ifs
    · rw [Real.sq_sqrt (by linarith)]
      have hpos : (1 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      have hinv : 1 / ((n + 1 : ℕ) + 1 : ℝ) ≤ 1 := by
        push_cast; exact div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    · rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      push_cast
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1 + 1) = 1 / ((n : ℝ) + 2) := by ring
      linarith

private lemma S_eq_one_add_sum (n : ℕ) (ω : ℕ → ℝ) :
    S n ω = 1 + ∑ k ∈ Finset.Icc 1 n, (X k ω) ^ 2 := by
  induction n with
  | zero => simp [S, XS]
  | succ n ih =>
    have hS : S (n + 1) ω = S n ω + (X (n + 1) ω) ^ 2 := rfl
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hS, ih, hIcc, Finset.sum_insert (by simp)]
    ring

private lemma measurable_XS (n : ℕ) : Measurable[ℱ n] (XS n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hS : Measurable[ℱ (n + 1)] (fun ω => (XS n ω).2) :=
      (measurable_snd.comp ih).mono (ℱ.mono (Nat.le_succ n)) le_rfl
    have hω : Measurable[ℱ (n + 1)] (fun ω : ℕ → ℝ => ω (n + 1)) :=
      measurable_eval_ℱ le_rfl
    have hp : Measurable[ℱ (n + 1)] (fun ω => (XS n ω).2 ^ (-3 / 2 : ℝ)) :=
      hS.pow_const _
    have hset : MeasurableSet[ℱ (n + 1)]
        {ω : ℕ → ℝ | ω (n + 1) ≤ (XS n ω).2 ^ (-3 / 2 : ℝ)} :=
      measurableSet_le hω hp
    have hx : Measurable[ℱ (n + 1)] (fun ω => X (n + 1) ω) :=
      Measurable.ite hset hS.sqrt measurable_const
    exact hx.prodMk (hS.add (hx.pow_const 2))

private lemma adapted_X : Adapted ℱ X :=
  fun n => measurable_fst.comp (measurable_XS n)

private lemma measurable_S (n : ℕ) : Measurable[ℱ n] (S n) :=
  measurable_snd.comp (measurable_XS n)

private lemma le_ℱ_piFinset (n : ℕ) : ℱ n ≤ MeasurableSpace.pi := ℱ.le n

private lemma pi_Iic_split_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : (ℕ → ℝ) → E)
    (hf : StronglyMeasurable[ℱ n] f) (hf_int : Integrable f P) :
    ∫ ω, f ω ∂P =
      ∫ y : (i : {i : Finset.Iic n // i.1 ≠ n}) → ℝ,
        ∫ u : ℝ,
          f (Function.updateFinset 0 (Finset.Iic n)
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Finset.Iic n => ℝ)
              (fun i => i.1 = n)).symm
              (fun _ => u, y)))
          ∂μ0
        ∂Measure.pi (fun _ => μ0) := by
  let s := Finset.Iic n
  let μs : Measure ((i : s) → ℝ) := Measure.pi (fun _ => μ0)
  have h1 := integral_infinitePi_of_piFinset (μ := fun _ : ℕ => μ0) (s := s) hf 0
  change ∫ ω, f ω ∂(Measure.infinitePi fun _ => μ0) = _
  rw [h1]
  let p : s → Prop := fun i => i.1 = n
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : s => ℝ) p
  have hmp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : s => μ0) p
  let μb : Measure ((i : {i : s // ¬ p i}) → ℝ) := Measure.pi (fun _ => μ0)
  have : Unique {i : s // p i} :=
    { default := ⟨⟨n, Finset.mem_Iic.mpr le_rfl⟩, rfl⟩
      uniq := fun ⟨⟨_, _⟩, hkn⟩ => Subtype.ext (Subtype.ext hkn) }
  let e2 := MeasurableEquiv.piUnique (fun _ : {i : s // p i} => ℝ)
  have hmp2 := measurePreserving_piUnique (fun _ : {i : s // p i} => μ0)
  let e_prod : (ℝ × ((i : {i : s // ¬ p i}) → ℝ)) ≃ᵐ ((i : s) → ℝ) :=
    (e2.symm.prodCongr (MeasurableEquiv.refl _)).trans e1.symm
  have hprod : MeasurePreserving e_prod (μ0.prod μb) μs := by
    have hcomp : (e_prod : ℝ × ((i : {i : s // ¬ p i}) → ℝ) → ((i : s) → ℝ)) =
        e1.symm ∘ (Prod.map e2.symm id) := by
      ext ⟨u, y⟩ i
      rfl
    rw [hcomp]
    exact hmp1.symm.comp (hmp2.symm.prod (MeasurePreserving.id μb))
  have hm_upd : Measurable (Function.updateFinset (0 : ℕ → ℝ) s : ((i : s) → ℝ) → (ℕ → ℝ)) :=
    measurable_updateFinset
  have hf_pi : StronglyMeasurable[MeasurableSpace.pi] f := hf.mono (ℱ.le n)
  have hm_res : Measurable (s.restrict : (ℕ → ℝ) → ((i : s) → ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.1
  have hmp_full : MeasurePreserving (s.restrict : (ℕ → ℝ) → ((i : s) → ℝ)) P μs :=
    ⟨hm_res, Measure.infinitePi_map_restrict (μ := fun _ => μ0) (I := s)⟩
  have h_int_s : Integrable (fun y : (i : s) → ℝ => f (Function.updateFinset (0 : ℕ → ℝ) s y)) μs := by
    have hdep : ∀ ω, f (Function.updateFinset (0 : ℕ → ℝ) s (s.restrict ω)) = f ω :=
      fun ω => hf.dependsOn_of_piFinset fun i hi => by
        have his : i ∈ s := hi
        simp [Function.updateFinset, his]
    rw [← hmp_full.map_eq]
    change Integrable (f ∘ Function.updateFinset (0 : ℕ → ℝ) s) (Measure.map s.restrict P)
    rw [integrable_map_measure (hf_pi.comp_measurable hm_upd).aestronglyMeasurable hm_res.aemeasurable]
    simpa [Function.comp_def, hdep] using hf_int
  have h_int : Integrable (fun z : ℝ × ((i : {i : s // ¬ p i}) → ℝ) =>
      f (Function.updateFinset (0 : ℕ → ℝ) s (e_prod z))) (μ0.prod μb) :=
    hprod.integrable_comp_of_integrable h_int_s
  change (∫ y : (i : s) → ℝ, f (Function.updateFinset (0 : ℕ → ℝ) s y) ∂μs) = _
  rw [← hprod.integral_comp', integral_prod_symm _ h_int]
  rfl

private lemma pi_Iic_split_lintegral (n : ℕ) (f : (ℕ → ℝ) → ℝ≥0∞)
    (hf : Measurable[ℱ n] f) :
    ∫⁻ ω, f ω ∂P =
      ∫⁻ y : (i : {i : Finset.Iic n // i.1 ≠ n}) → ℝ,
        ∫⁻ u : ℝ,
          f (Function.updateFinset 0 (Finset.Iic n)
            ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Finset.Iic n => ℝ)
              (fun i => i.1 = n)).symm
              (fun _ => u, y)))
          ∂μ0
        ∂Measure.pi (fun _ => μ0) := by
  let s := Finset.Iic n
  let μs : Measure ((i : s) → ℝ) := Measure.pi (fun _ => μ0)
  have h1 := lintegral_infinitePi_of_piFinset (μ := fun _ : ℕ => μ0) (s := s) hf 0
  change ∫⁻ ω, f ω ∂(Measure.infinitePi fun _ => μ0) = _
  rw [h1]
  let p : s → Prop := fun i => i.1 = n
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : s => ℝ) p
  have hmp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : s => μ0) p
  let μb : Measure ((i : {i : s // ¬ p i}) → ℝ) := Measure.pi (fun _ => μ0)
  have : Unique {i : s // p i} :=
    { default := ⟨⟨n, Finset.mem_Iic.mpr le_rfl⟩, rfl⟩
      uniq := fun ⟨⟨_, _⟩, hkn⟩ => Subtype.ext (Subtype.ext hkn) }
  let e2 := MeasurableEquiv.piUnique (fun _ : {i : s // p i} => ℝ)
  have hmp2 := measurePreserving_piUnique (fun _ : {i : s // p i} => μ0)
  have hprod : MeasurePreserving
      (fun z : ℝ × ((i : {i : s // ¬ p i}) → ℝ) => e1.symm (fun _ => z.1, z.2))
      (μ0.prod μb) μs := by
    have hcomp : (fun z : ℝ × ((i : {i : s // ¬ p i}) → ℝ) => e1.symm (fun _ => z.1, z.2)) =
        e1.symm ∘ (Prod.map e2.symm id) := by
      ext ⟨u, y⟩ i
      simp only [Function.comp_apply, Prod.map_apply, id_eq]
      rfl
    rw [hcomp]
    exact hmp1.symm.comp (hmp2.symm.prod (MeasurePreserving.id μb))
  have hm_upd : Measurable (Function.updateFinset (0 : ℕ → ℝ) s : ((i : s) → ℝ) → (ℕ → ℝ)) :=
    measurable_updateFinset
  have hf_pi : Measurable f := hf.mono (ℱ.le n) le_rfl
  change (∫⁻ b : (i : s) → ℝ, f (Function.updateFinset (0 : ℕ → ℝ) s b) ∂μs) = _
  rw [← hprod.lintegral_comp]
  · exact lintegral_prod_symm
      (fun z : ℝ × ((i : {i : s // ¬ p i}) → ℝ) =>
        f (Function.updateFinset (0 : ℕ → ℝ) s (e1.symm (fun _ => z.1, z.2))))
      (((hf_pi.comp hm_upd).comp hprod.measurable).aemeasurable)
  · exact hf_pi.comp hm_upd

private lemma condExp_X_cube_le (n : ℕ) (hn : 1 ≤ n) :
    P[fun ω => (X n ω) ^ (2 + 1 : ℝ) | ℱ (n - 1)] ≤ᵐ[P] fun _ => (2 : ℝ) := by
  have hX_meas : Measurable[ℱ n] (fun ω => (X n ω) ^ (2 + 1 : ℝ)) :=
    ((adapted_X n).pow_const _).mono (le_refl _) le_rfl
  have hX_le : ∀ ω, (X n ω) ^ (2 + 1 : ℝ) ≤ S (n - 1) ω ^ (3 / 2 : ℝ) + 1 := by
    intro ω
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.succ_sub_one, X, XS]
      have h1 : 1 ≤ (XS m ω).2 := one_le_S m ω
      have h21 : (2 + 1 : ℝ) = 3 := by norm_num
      rw [h21]
      split_ifs
      · have hsqrt : (Real.sqrt (XS m ω).2) ^ (3 : ℝ) = (XS m ω).2 ^ (3 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
          norm_num
        rw [hsqrt]
        change (XS m ω).2 ^ (3 / 2 : ℝ) ≤ (XS m ω).2 ^ (3 / 2 : ℝ) + 1
        linarith
      · have hinv : (1 / Real.sqrt (m + 2)) ^ (3 : ℝ) ≤ 1 := by
          refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
          rw [one_div, inv_le_one_iff₀]
          right
          have : (1 : ℝ) ≤ m + 2 := by exact_mod_cast (by omega : 1 ≤ m + 2)
          exact Real.one_le_sqrt.mpr this
        have hpos : 0 ≤ (S m ω) ^ (3 / 2 : ℝ) := by positivity
        linarith
  have hX_bnd : ∀ ω, ‖(X n ω) ^ (2 + 1 : ℝ)‖ ≤ (2 ^ (n - 1) : ℝ) ^ (3 / 2 : ℝ) + 1 := by
    intro ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (X_pos n ω).le _)]
    have hS : S (n - 1) ω ≤ 2 ^ (n - 1) := S_le_two_pow (n - 1) ω
    have hpow : (S (n - 1) ω) ^ (3 / 2 : ℝ) ≤ (2 ^ (n - 1) : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith [one_le_S (n - 1) ω]) hS (by norm_num)
    linarith [hX_le ω]
  have hX_int : Integrable (fun ω => (X n ω) ^ (2 + 1 : ℝ)) P :=
    Integrable.of_bound ((hX_meas.mono (ℱ.le n) le_rfl).aestronglyMeasurable) _
      (ae_of_all P hX_bnd)
  let g : (ℕ → ℝ) → ℝ := fun ω =>
    1 + (1 - (S (n - 1) ω) ^ (-3 / 2 : ℝ)) * (1 / Real.sqrt (n + 1)) ^ (3 : ℝ)
  have hg_meas : StronglyMeasurable[ℱ (n - 1)] g := by
    refine ((measurable_const.add ((measurable_const.sub
      ((measurable_S (n - 1)).pow_const _)).mul measurable_const))).stronglyMeasurable
  have hg_le : ∀ ω, g ω ≤ 2 := by
    intro ω
    have h1 : 1 ≤ S (n - 1) ω := one_le_S (n - 1) ω
    have hp0 : 0 ≤ (S (n - 1) ω) ^ (-3 / 2 : ℝ) := by positivity
    have hp1 : (S (n - 1) ω) ^ (-3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have hinv : (1 / Real.sqrt (n + 1)) ^ (3 : ℝ) ≤ 1 := by
      refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
      rw [one_div, inv_le_one_iff₀]
      right
      exact Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n + 1))
    dsimp only [g]
    nlinarith
  have hg_int : Integrable g P := by
    refine Integrable.of_bound ((hg_meas.mono (ℱ.le (n - 1))).aestronglyMeasurable) 2
      (ae_of_all P fun ω => ?_)
    rw [Real.norm_of_nonneg]
    · exact hg_le ω
    · have h1 : 1 ≤ S (n - 1) ω := one_le_S (n - 1) ω
      have hp1 : (S (n - 1) ω) ^ (-3 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
      dsimp only [g]
      positivity
  have hcond_eq : P[fun ω => (X n ω) ^ (2 + 1 : ℝ) | ℱ (n - 1)] =ᵐ[P] g := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le (n - 1)) hX_int
      (fun _ _ _ => hg_int.integrableOn) ?_ hg_meas.aestronglyMeasurable).symm
    intro A hA _
    rw [← integral_indicator (ℱ.le (n - 1) A hA), ← integral_indicator (ℱ.le (n - 1) A hA)]
    have hA_meas : Measurable[ℱ (n - 1)] (A.indicator fun _ => (1 : ℝ)) :=
      measurable_const.indicator hA
    have hAX_meas : StronglyMeasurable[ℱ n] (A.indicator fun ω => (X n ω) ^ (2 + 1 : ℝ)) :=
      (hX_meas.stronglyMeasurable).indicator (ℱ.mono (Nat.sub_le n 1) A hA)
    have hAg_meas : StronglyMeasurable[ℱ n] (A.indicator g) :=
      (hg_meas.mono (ℱ.mono (Nat.sub_le n 1))).indicator (ℱ.mono (Nat.sub_le n 1) A hA)
    rw [pi_Iic_split_integral n _ hAX_meas (hX_int.indicator (ℱ.le (n - 1) A hA)),
      pi_Iic_split_integral n _ hAg_meas (hg_int.indicator (ℱ.le (n - 1) A hA))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    let mkω : ℝ → (ℕ → ℝ) := fun u =>
      Function.updateFinset 0 (Finset.Iic n)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Finset.Iic n => ℝ)
          (fun i => i.1 = n)).symm (fun _ => u, y))
    have hindep : ∀ u, ∀ i ∈ Finset.Iic (n - 1), mkω u i = mkω 0 i := by
      intro u i hi
      have hin : i ≤ n - 1 := Finset.mem_Iic.mp hi
      have hine : i ≠ n := by omega
      have his : i ∈ Finset.Iic n := Finset.mem_Iic.mpr (by omega)
      simp [mkω, Function.updateFinset, his, dif_neg hine]
    have hA_ind : ∀ u, (mkω u ∈ A) ↔ (mkω 0 ∈ A) := by
      intro u
      have hdep := (measurable_const.indicator hA : Measurable[ℱ (n - 1)]
        (A.indicator fun _ => (1 : ℝ))).dependsOn_of_piFinset (hindep u)
      by_cases h0 : mkω 0 ∈ A <;> by_cases hu : mkω u ∈ A <;> simp_all
    have hS_ind : ∀ u, S (n - 1) (mkω u) = S (n - 1) (mkω 0) :=
      fun u => (measurable_S (n - 1)).dependsOn_of_piFinset (hindep u)
    have hωn : ∀ u, mkω u n = u := by
      intro u
      have hns : n ∈ Finset.Iic n := Finset.mem_Iic.mpr le_rfl
      simp [mkω, Function.updateFinset, hns]
    by_cases h0 : mkω 0 ∈ A
    · have hu_all : ∀ u, mkω u ∈ A := fun u => (hA_ind u).mpr h0
      have hL (u : ℝ) : A.indicator (fun ω => (X n ω) ^ (2 + 1 : ℝ)) (mkω u) =
          if u ≤ (S (n - 1) (mkω 0)) ^ (-3 / 2 : ℝ) then
            (Real.sqrt (S (n - 1) (mkω 0))) ^ (3 : ℝ)
          else (1 / Real.sqrt (n + 1)) ^ (3 : ℝ) := by
        rw [Set.indicator_of_mem (hu_all u)]
        cases n with
        | zero => omega
        | succ m =>
          simp only [Nat.succ_sub_one] at hS_ind ⊢
          have h21 : (2 + 1 : ℝ) = 3 := by norm_num
          rw [h21, X, XS, hωn u]
          change (if u ≤ S m (mkω u) ^ (-3 / 2 : ℝ) then Real.sqrt (S m (mkω u))
            else 1 / Real.sqrt (m + 2)) ^ (3 : ℝ) = _
          rw [hS_ind u, apply_ite (fun x : ℝ => x ^ (3 : ℝ))]
          have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
          rw [hcast]
      have hR (u : ℝ) : A.indicator g (mkω u) = g (mkω 0) := by
        rw [Set.indicator_of_mem (hu_all u)]
        dsimp only [g]
        rw [hS_ind u]
      change ∫ u, A.indicator g (mkω u) ∂μ0 =
        ∫ u, A.indicator (fun ω => (X n ω) ^ (2 + 1 : ℝ)) (mkω u) ∂μ0
      simp only [hL, hR]
      have hs1 : 1 ≤ S (n - 1) (mkω 0) := one_le_S (n - 1) (mkω 0)
      have hp0 : 0 ≤ (S (n - 1) (mkω 0)) ^ (-3 / 2 : ℝ) := by positivity
      have hp1 : (S (n - 1) (mkω 0)) ^ (-3 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num)
      rw [integral_piecewise_Iic_μ0 hp0 hp1, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      have hmul : (S (n - 1) (mkω 0)) ^ (-3 / 2 : ℝ) *
          (Real.sqrt (S (n - 1) (mkω 0))) ^ (3 : ℝ) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
        norm_num
      dsimp only [g]
      rw [hmul]
    · have hu_all : ∀ u, mkω u ∉ A := fun u hu => h0 ((hA_ind u).mp hu)
      have hL (u : ℝ) : A.indicator (fun ω => (X n ω) ^ (2 + 1 : ℝ)) (mkω u) = 0 :=
        Set.indicator_of_notMem (hu_all u) _
      have hR (u : ℝ) : A.indicator g (mkω u) = 0 :=
        Set.indicator_of_notMem (hu_all u) _
      change ∫ u, A.indicator g (mkω u) ∂μ0 =
        ∫ u, A.indicator (fun ω => (X n ω) ^ (2 + 1 : ℝ)) (mkω u) ∂μ0
      simp only [hL, hR]
  exact hcond_eq.trans_le (ae_of_all P hg_le)


private lemma sum_inv_two_pow (j : ℕ) :
    ∑ k ∈ Finset.range (2 ^ j), (1 / (k + 1 : ℝ)) ≤ (j : ℝ) + 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    let I : Finset ℕ := Finset.Ico (2 ^ j) (2 ^ (j + 1))
    have hsplit : Finset.range (2 ^ (j + 1)) = Finset.range (2 ^ j) ∪ I := by
      ext k; simp only [I, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (2 ^ j)) I := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [I, Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h2 : ∑ k ∈ I, (1 / ((k : ℝ) + 1)) ≤ 1 := by
      calc
        ∑ k ∈ I, (1 / ((k : ℝ) + 1))
          ≤ ∑ _ ∈ I, (1 / ((2 ^ j : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [I, Finset.mem_Ico] at hk
            refine one_div_le_one_div_of_le (by positivity) ?_
            exact_mod_cast (by omega : 2 ^ j ≤ k + 1)
        _ = ((2 ^ (j + 1) - 2 ^ j : ℕ) : ℝ) * (1 / ((2 ^ j : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = 1 := by
            have hle : 2 ^ j ≤ 2 ^ (j + 1) := by rw [pow_succ']; omega
            rw [Nat.cast_sub hle, pow_succ']
            push_cast
            have hp : (2 : ℝ) ^ j ≠ 0 := by positivity
            field_simp [hp]
            ring
    push_cast at ih ⊢
    linarith

private lemma sum_inv_le_log (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 / (k + 1 : ℝ)) ≤ (Nat.log 2 M : ℝ) + 2 := by
  by_cases hM : M = 0
  · subst hM; norm_num
  · have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
    have hle : ∑ k ∈ Finset.range M, (1 / (k + 1 : ℝ)) ≤
        ∑ k ∈ Finset.range (2 ^ (Nat.log 2 M + 1)), (1 / (k + 1 : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt.le) (fun _ _ _ => by positivity)
    have h2 := sum_inv_two_pow (Nat.log 2 M + 1)
    push_cast at h2
    linarith

private lemma sum_inv_two_pow_ge (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ m), (1 / (k + 1 : ℝ)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    let I : Finset ℕ := Finset.Ico (2 ^ m) (2 ^ (m + 1))
    have hsplit : Finset.range (2 ^ (m + 1)) = Finset.range (2 ^ m) ∪ I := by
      ext k; simp only [I, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (2 ^ m)) I := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [I, Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h2 : (1 / 2 : ℝ) ≤ ∑ k ∈ I, (1 / ((k : ℝ) + 1)) := by
      calc
        (1 / 2 : ℝ) = ((2 ^ (m + 1) - 2 ^ m : ℕ) : ℝ) * (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
          have hle : 2 ^ m ≤ 2 ^ (m + 1) := by rw [pow_succ']; omega
          rw [Nat.cast_sub hle, pow_succ']
          push_cast
          have hp : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [hp]
          ring
        _ = ∑ _ ∈ I, (1 / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ k ∈ I, (1 / ((k : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          simp only [I, Finset.mem_Ico] at hk
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast (by omega : k + 1 ≤ 2 ^ (m + 1))
    push_cast at ih ⊢
    linarith

private lemma sum_X_sq_tendsto (ω : ℕ → ℝ) :
    Tendsto (fun n => ∑ k ∈ Finset.Icc 1 n, (X k ω) ^ 2) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (B + 1))
  refine ⟨2 ^ m + 1, fun n hn => ?_⟩
  have h1 : B + 1 ≤ ∑ k ∈ Finset.range (2 ^ m), (1 / (k + 1 : ℝ)) := by
    linarith [sum_inv_two_pow_ge m]
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2m_le : 2 ^ m ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have h1' : B + 1 ≤ ∑ k ∈ Finset.range n, (1 / (k + 1 : ℝ)) := by
    refine le_trans h1 (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h2m_le)
      (fun _ _ _ => by positivity))
  have h2 : ∑ k ∈ Finset.range n, (1 / (k + 1 : ℝ)) =
      1 + ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (k + 1 : ℝ)) := by
    have hsplit : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    norm_num
  have h3 : ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (k + 1 : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 n, (X k ω) ^ 2 := by
    calc
      ∑ k ∈ Finset.Icc 1 (n - 1), (1 / (k + 1 : ℝ))
        ≤ ∑ k ∈ Finset.Icc 1 (n - 1), (X k ω) ^ 2 :=
          Finset.sum_le_sum fun k hk => X_sq_ge_inv k ω (Finset.mem_Icc.mp hk).1
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (X k ω) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
            (fun _ _ _ => sq_nonneg _)
  linarith

private noncomputable def hitEvent (n : ℕ) : Set (ℕ → ℝ) :=
  {ω : ℕ → ℝ | ω n ≤ (S (n - 1) ω) ^ (-3 / 2 : ℝ)}

private lemma measurableSet_hitEvent (n : ℕ) (_hn : 1 ≤ n) :
    MeasurableSet[ℱ n] (hitEvent n) := by
  have hS : Measurable[ℱ n] (S (n - 1)) :=
    (measurable_S (n - 1)).mono (ℱ.mono (Nat.sub_le n 1)) le_rfl
  exact measurableSet_le (measurable_eval_ℱ le_rfl) (hS.pow_const _)

private lemma measure_inter_hitEvent_compl (n : ℕ) (hn : 1 ≤ n)
    (B : Set (ℕ → ℝ)) (hB : MeasurableSet[ℱ (n - 1)] B)
    (q : ℝ) (_hq0 : 0 ≤ q) (_hq1 : q ≤ 1)
    (hle : ∀ ω ∈ B, q ≤ (S (n - 1) ω) ^ (-3 / 2 : ℝ)) :
    P (B ∩ (hitEvent n)ᶜ) ≤ ENNReal.ofReal (1 - q) * P B := by
  have hB_n : MeasurableSet[ℱ n] B := ℱ.mono (Nat.sub_le n 1) B hB
  have hBn : MeasurableSet[ℱ n] (B ∩ (hitEvent n)ᶜ) := hB_n.inter (measurableSet_hitEvent n hn).compl
  rw [← setLIntegral_one (B ∩ (hitEvent n)ᶜ), ← lintegral_indicator (ℱ.le n _ hBn)]
  rw [← setLIntegral_one B, ← lintegral_indicator (ℱ.le (n - 1) _ hB)]
  have hm1 : Measurable[ℱ n] ((B ∩ (hitEvent n)ᶜ).indicator fun _ => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hBn
  have hm2 : Measurable[ℱ n] (B.indicator fun _ => (1 : ℝ≥0∞)) :=
    measurable_const.indicator hB_n
  rw [pi_Iic_split_lintegral n _ hm1, pi_Iic_split_lintegral n _ hm2,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  let mkω : ℝ → (ℕ → ℝ) := fun u =>
    Function.updateFinset 0 (Finset.Iic n)
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Finset.Iic n => ℝ)
        (fun i => i.1 = n)).symm (fun _ => u, y))
  have hindep : ∀ u, ∀ i ∈ Finset.Iic (n - 1), mkω u i = mkω 0 i := by
    intro u i hi
    have hin : i ≤ n - 1 := Finset.mem_Iic.mp hi
    have hine : i ≠ n := by omega
    have his : i ∈ Finset.Iic n := Finset.mem_Iic.mpr (by omega)
    simp [mkω, Function.updateFinset, his, dif_neg hine]
  have hB_ind : ∀ u, (mkω u ∈ B) ↔ (mkω 0 ∈ B) := by
    intro u
    have hdep := (measurable_const.indicator hB : Measurable[ℱ (n - 1)]
      (B.indicator fun _ => (1 : ℝ≥0∞))).dependsOn_of_piFinset (hindep u)
    by_cases h0 : mkω 0 ∈ B <;> by_cases hu : mkω u ∈ B <;> simp_all
  have hS_ind : ∀ u, S (n - 1) (mkω u) = S (n - 1) (mkω 0) :=
    fun u => (measurable_S (n - 1)).dependsOn_of_piFinset (hindep u)
  have hωn : ∀ u, mkω u n = u := by
    intro u
    have hns : n ∈ Finset.Iic n := Finset.mem_Iic.mpr le_rfl
    simp [mkω, Function.updateFinset, hns]
  by_cases h0 : mkω 0 ∈ B
  · have hu_all : ∀ u, mkω u ∈ B := fun u => (hB_ind u).mpr h0
    have hL : (fun u => (B ∩ (hitEvent n)ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) (mkω u)) =
        (Set.Ioi ((S (n - 1) (mkω 0)) ^ (-3 / 2 : ℝ))).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext u
      by_cases hu : (S (n - 1) (mkω 0)) ^ (-3 / 2 : ℝ) < u
      · have hmem : mkω u ∈ B ∩ (hitEvent n)ᶜ := by
          refine ⟨hu_all u, ?_⟩
          simp only [hitEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, hωn u, hS_ind u]
          exact hu
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
      · have hnmem : mkω u ∉ B ∩ (hitEvent n)ᶜ := by
          rintro ⟨_, hc⟩
          simp only [hitEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, hωn u, hS_ind u] at hc
          exact hu hc
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem (by simpa using hu)]
    have hR : (fun u => B.indicator (fun _ => (1 : ℝ≥0∞)) (mkω u)) = fun _ => 1 := by
      ext u; exact Set.indicator_of_mem (hu_all u) _
    rw [hL, hR, lintegral_indicator measurableSet_Ioi, setLIntegral_one,
      lintegral_const, measure_univ, mul_one]
    have hs1 : 1 ≤ S (n - 1) (mkω 0) := one_le_S (n - 1) (mkω 0)
    have hp0 : 0 ≤ (S (n - 1) (mkω 0)) ^ (-3 / 2 : ℝ) := by positivity
    have hp1 : (S (n - 1) (mkω 0)) ^ (-3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num)
    rw [μ0_Ioi hp0 hp1, mul_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [hle (mkω 0) h0])
  · have hu_all : ∀ u, mkω u ∉ B := fun u hu => h0 ((hB_ind u).mp hu)
    have hL : (fun u => (B ∩ (hitEvent n)ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) (mkω u)) =
        fun _ => 0 := by
      ext u; exact Set.indicator_of_notMem (fun h => hu_all u h.1) _
    have hR : (fun u => B.indicator (fun _ => (1 : ℝ≥0∞)) (mkω u)) = fun _ => 0 := by
      ext u; exact Set.indicator_of_notMem (hu_all u) _
    rw [hL, hR]
    simp

private noncomputable def avoidAfter (N m : ℕ) : Set (ℕ → ℝ) :=
  ⋂ k ∈ Finset.Ico N (N + m), (hitEvent k)ᶜ

private lemma measurableSet_avoidAfter (N m : ℕ) (_hN : 1 ≤ N) :
    MeasurableSet[ℱ (N + m - 1)] (avoidAfter N m) := by
  refine MeasurableSet.biInter (Finset.countable_toSet _) fun k hk => ?_
  have hk_mem := Finset.mem_Ico.mp hk
  have h1 : 1 ≤ k := by omega
  have hle : k ≤ N + m - 1 := by omega
  exact ℱ.mono hle _ (MeasurableSet.compl (s := hitEvent k) (measurableSet_hitEvent k h1))

private lemma avoidAfter_S_le (N m : ℕ) (hN : 1 ≤ N) (ω : ℕ → ℝ) (hω : ω ∈ avoidAfter N m) :
    S (N + m - 1) ω ≤ (2 ^ (N - 1) : ℝ) + (Nat.log 2 (N + m) : ℝ) + 2 := by
  have hsum : S (N + m - 1) ω = S (N - 1) ω +
      ∑ k ∈ Finset.Ico N (N + m), (X k ω) ^ 2 := by
    rw [S_eq_one_add_sum (N + m - 1), S_eq_one_add_sum (N - 1)]
    have hsplit : Finset.Icc 1 (N + m - 1) =
        Finset.Icc 1 (N - 1) ∪ Finset.Ico N (N + m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Icc 1 (N - 1)) (Finset.Ico N (N + m)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    ring
  rw [hsum]
  have hSN : S (N - 1) ω ≤ 2 ^ (N - 1) := S_le_two_pow (N - 1) ω
  have htail : ∑ k ∈ Finset.Ico N (N + m), (X k ω) ^ 2 ≤
      ∑ k ∈ Finset.range (N + m), (1 / (k + 1 : ℝ)) := by
    have h1 : ∑ k ∈ Finset.Ico N (N + m), (X k ω) ^ 2 =
        ∑ k ∈ Finset.Ico N (N + m), (1 / (k + 1 : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_mem := Finset.mem_Ico.mp hk
      have hnot : ω ∉ hitEvent k := by
        have := Set.mem_iInter₂.mp hω k hk
        simpa using this
      cases k with
      | zero => omega
      | succ k' =>
        simp only [hitEvent, Nat.add_sub_cancel, Set.mem_ofPred_eq] at hnot
        change (if ω (k' + 1) ≤ S k' ω ^ (-3 / 2 : ℝ) then Real.sqrt (S k' ω)
          else 1 / Real.sqrt (k' + 2)) ^ 2 = 1 / ((k' + 1 : ℕ) + 1 : ℝ)
        rw [if_neg hnot, div_pow, one_pow, Real.sq_sqrt (by positivity)]
        push_cast
        ring
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
      simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr hk.2)
      (fun _ _ _ => by positivity)
  linarith [sum_inv_le_log (N + m)]

private lemma two_pow_ge_add_sq (C : ℕ) :
    ∃ R0 : ℕ, ∀ r : ℕ, R0 ≤ r → ((C + r + 1 : ℝ) ^ 2) ≤ (2 : ℝ) ^ r := by
  have hbase : ∀ r : ℕ, 8 ≤ r → 4 * r ^ 2 ≤ 2 ^ r := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_lt_of_le hr with h8 | hgt
      · cases h8; norm_num
      · have ih' := ih (by omega)
        have hsq : 4 * (r + 1) ^ 2 ≤ 8 * r ^ 2 := by nlinarith
        have hp2 : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
        linarith
  refine ⟨max 8 (C + 1), fun r hr => ?_⟩
  have hr8 : 8 ≤ r := le_trans (le_max_left _ _) hr
  have hrC : C + 1 ≤ r := le_trans (le_max_right _ _) hr
  have hnat : (C + r + 1) ^ 2 ≤ 2 ^ r := by
    calc
      (C + r + 1) ^ 2 ≤ (2 * r) ^ 2 := by nlinarith
      _ = 4 * r ^ 2 := by ring
      _ ≤ 2 ^ r := hbase r hr8
  exact_mod_cast hnat

private lemma P_iInter_avoidAfter_eq_zero (N : ℕ) (hN : 1 ≤ N) :
    P (⋂ m : ℕ, avoidAfter N m) = 0 := by
  let C : ℕ := 2 ^ (N - 1) + 2
  let q : ℕ → ℝ := fun k => ((C : ℝ) + (Nat.log 2 k : ℝ)) ^ (-3 / 2 : ℝ)
  have hq_pos : ∀ k, 0 < q k := fun k => by
    dsimp [q, C]; positivity
  have hq_le1 : ∀ k, q k ≤ 1 := fun k => by
    dsimp [q, C]
    refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
    have h2pos : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
    have hC : (1 : ℝ) ≤ (2 ^ (N - 1) + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ (N - 1) + 2)
    linarith [show (0 : ℝ) ≤ Nat.log 2 k from Nat.cast_nonneg _]
  have hstep : ∀ m : ℕ,
      P (avoidAfter N m) ≤ ENNReal.ofReal (Real.exp (- ∑ j ∈ Finset.range m, q (N + j))) := by
    intro m
    induction m with
    | zero =>
      simp [avoidAfter, Finset.range_zero, measure_univ]
    | succ m ih =>
      have hav : avoidAfter N (m + 1) = avoidAfter N m ∩ (hitEvent (N + m))ᶜ := by
        ext ω
        simp only [avoidAfter, Set.mem_iInter, Finset.mem_Ico, Set.mem_inter_iff]
        constructor
        · intro h
          refine ⟨fun k hk => h k ⟨hk.1, by omega⟩, h (N + m) ⟨by omega, by omega⟩⟩
        · rintro ⟨h1, h2⟩ k ⟨hk1, hk2⟩
          rcases eq_or_lt_of_le (by omega : k ≤ N + m) with rfl | hlt
          · exact h2
          · exact h1 k ⟨hk1, hlt⟩
      rw [hav]
      have hB : MeasurableSet[ℱ (N + m - 1)] (avoidAfter N m) :=
        measurableSet_avoidAfter N m hN
      have hNm1 : N + m - 1 = N + m - 1 := rfl
      have hle_q : ∀ ω ∈ avoidAfter N m, q (N + m) ≤ (S (N + m - 1) ω) ^ (-3 / 2 : ℝ) := by
        intro ω hω
        have hS := avoidAfter_S_le N m hN ω hω
        have hSpos : 0 < S (N + m - 1) ω := by linarith [one_le_S (N + m - 1) ω]
        have hbase_le : S (N + m - 1) ω ≤ (C : ℝ) + (Nat.log 2 (N + m) : ℝ) := by
          dsimp [C]; push_cast; linarith
        exact Real.rpow_le_rpow_of_nonpos hSpos hbase_le (by norm_num)
      have hm_le := measure_inter_hitEvent_compl (N + m) (by omega) (avoidAfter N m) hB
        (q (N + m)) (hq_pos (N + m)).le (hq_le1 (N + m)) hle_q
      have hexp1 : 1 - q (N + m) ≤ Real.exp (-q (N + m)) := by
        linarith [Real.add_one_le_exp (-q (N + m))]
      calc
        P (avoidAfter N m ∩ (hitEvent (N + m))ᶜ)
          ≤ ENNReal.ofReal (1 - q (N + m)) * P (avoidAfter N m) := hm_le
        _ ≤ ENNReal.ofReal (Real.exp (-q (N + m))) *
              ENNReal.ofReal (Real.exp (- ∑ j ∈ Finset.range m, q (N + j))) := by
            gcongr
        _ = ENNReal.ofReal (Real.exp (-q (N + m)) *
              Real.exp (- ∑ j ∈ Finset.range m, q (N + j))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ = ENNReal.ofReal (Real.exp (- ∑ j ∈ Finset.range (m + 1), q (N + j))) := by
            rw [← Real.exp_add, Finset.sum_range_succ]
            ring_nf
  obtain ⟨R0, hR0⟩ := two_pow_ge_add_sq C
  let R1 : ℕ := max R0 N
  have hsum_ge : ∀ M : ℕ, (M : ℝ) ≤ ∑ j ∈ Finset.range (2 ^ (R1 + M)), q (N + j) := by
    intro M
    have hsub : Finset.Ico (2 ^ R1) (2 ^ (R1 + M)) ⊆ Finset.range (2 ^ (R1 + M)) :=
      fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
    have h1 : ∑ r ∈ Finset.Ico R1 (R1 + M), ∑ j ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), q (N + j) ≤
        ∑ j ∈ Finset.range (2 ^ (R1 + M)), q (N + j) := by
      have hunion : (Finset.Ico R1 (R1 + M)).biUnion (fun r => Finset.Ico (2 ^ r) (2 ^ (r + 1))) ⊆
          Finset.range (2 ^ (R1 + M)) := by
        intro j hj
        rcases Finset.mem_biUnion.mp hj with ⟨r, hr, hjr⟩
        have hr_mem := Finset.mem_Ico.mp hr
        have hj_mem := Finset.mem_Ico.mp hjr
        refine Finset.mem_range.mpr (lt_of_lt_of_le hj_mem.2 (Nat.pow_le_pow_right (by norm_num) ?_))
        omega
      have hdisj : (Finset.Ico R1 (R1 + M) : Set ℕ).PairwiseDisjoint
          (fun r => Finset.Ico (2 ^ r) (2 ^ (r + 1))) := by
        intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro j h1 h2
        have hj1 := Finset.mem_Ico.mp h1
        have hj2 := Finset.mem_Ico.mp h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 2 ^ (r₁ + 1) ≤ 2 ^ r₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · have : 2 ^ (r₂ + 1) ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hunion (fun _ _ _ => (hq_pos _).le)
    have h2 : (M : ℝ) ≤
        ∑ r ∈ Finset.Ico R1 (R1 + M), ∑ j ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), q (N + j) := by
      calc
        (M : ℝ) = ∑ _ ∈ Finset.Ico R1 (R1 + M), (1 : ℝ) := by
          simp [Nat.card_Ico]
        _ ≤ ∑ r ∈ Finset.Ico R1 (R1 + M),
            ∑ j ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), q (N + j) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr_mem := Finset.mem_Ico.mp hr
          have hrR0 : R0 ≤ r := le_trans (le_max_left _ _) hr_mem.1
          have hrN : N ≤ r := le_trans (le_max_right _ _) hr_mem.1
          have hN_le_pow : N ≤ 2 ^ r := le_trans hrN (Nat.lt_pow_self (by norm_num : 1 < 2)).le
          have hterm : ∀ j ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)),
              ((C + r + 1 : ℝ) ^ (-3 / 2 : ℝ)) ≤ q (N + j) := by
            intro j hj
            have hj_mem := Finset.mem_Ico.mp hj
            have hNj_lt : N + j < 2 ^ (r + 2) := by
              rw [pow_succ', pow_succ']
              omega
            have hlog_le : Nat.log 2 (N + j) ≤ r + 1 := by
              by_cases h0 : N + j = 0
              · rw [h0]; simp
              · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hNj_lt)
            dsimp [q]
            refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
            have : (Nat.log 2 (N + j) : ℝ) ≤ r + 1 := by exact_mod_cast hlog_le
            linarith
          have hsq := hR0 r hrR0
          have h32 : (C + r + 1 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ r := by
            have hle2 : (C + r + 1 : ℝ) ^ (3 / 2 : ℝ) ≤ (C + r + 1 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [show (0 : ℝ) ≤ C + r from by positivity])
                (by norm_num)
            have hsq' : (C + r + 1 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ r := by
              simpa [Real.rpow_natCast] using hsq
            exact le_trans hle2 hsq'
          calc
            (1 : ℝ) = (2 : ℝ) ^ r * ((2 : ℝ) ^ r)⁻¹ := by
              have hp : (2 : ℝ) ^ r ≠ 0 := by positivity
              field_simp [hp]
            _ ≤ (2 : ℝ) ^ r * ((C + r + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
              gcongr
            _ = ((2 ^ (r + 1) - 2 ^ r : ℕ) : ℝ) * ((C + r + 1 : ℝ) ^ (-3 / 2 : ℝ)) := by
              have hle : 2 ^ r ≤ 2 ^ (r + 1) := by rw [pow_succ']; omega
              have hneg : (C + r + 1 : ℝ) ^ (-3 / 2 : ℝ) = ((C + r + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
                rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (by positivity)]
              rw [Nat.cast_sub hle, hneg]
              push_cast
              rw [pow_succ']
              ring
            _ = ∑ _ ∈ (Finset.Ico (2 ^ r) (2 ^ (r + 1)) : Finset ℕ),
                ((C + r + 1 : ℝ) ^ (-3 / 2 : ℝ)) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            _ ≤ ∑ j ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), q (N + j) :=
              Finset.sum_le_sum hterm
    linarith
  have hle_all : ∀ M : ℕ, P (⋂ m : ℕ, avoidAfter N m) ≤ ENNReal.ofReal (Real.exp (-(M : ℝ))) := by
    intro M
    calc
      P (⋂ m : ℕ, avoidAfter N m)
        ≤ P (avoidAfter N (2 ^ (R1 + M))) := measure_mono (Set.iInter_subset _ _)
      _ ≤ ENNReal.ofReal (Real.exp (- ∑ j ∈ Finset.range (2 ^ (R1 + M)), q (N + j))) :=
          hstep (2 ^ (R1 + M))
      _ ≤ ENNReal.ofReal (Real.exp (-(M : ℝ))) := by
          gcongr
          exact hsum_ge M
  have htend : Tendsto (fun M : ℕ => ENNReal.ofReal (Real.exp (-(M : ℝ)))) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot |>.comp tendsto_natCast_atTop_atTop
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle_all))
    bot_le

theorem disproof : ¬ (type_of% @OMA.S_mo_462430.main) := by
  intro hmain
  have : IsProbabilityMeasure P := isProb_P
  have hcond : ∃ ε σ : ℝ, 0 < ε ∧ 0 < σ ∧ ∀ n : ℕ, 1 ≤ n →
      P[fun ω => (X n ω) ^ (2 + ε) | ℱ (n - 1)] ≤ᵐ[P] fun _ => σ :=
    ⟨1, 2, by norm_num, by norm_num, fun n hn => condExp_X_cube_le n hn⟩
  have hae := hmain (ℕ → ℝ) P ℱ X adapted_X (fun n _ ω => X_pos n ω) hcond
    (ae_of_all P sum_X_sq_tendsto)
  have hnot_io : P (⋃ N : ℕ, ⋂ m : ℕ, avoidAfter (max 1 N) m) = 0 := by
    refine measure_iUnion_null fun N => P_iInter_avoidAfter_eq_zero (max 1 N) (le_max_left 1 N)
  have hzero_null : P {ω : ℕ → ℝ |
      Tendsto (fun n => X n ω / Real.sqrt (∑ k ∈ Finset.Icc 1 n, (X k ω) ^ 2))
        atTop (nhds 0)} = 0 := by
    refine measure_mono_null (fun ω hω => ?_) hnot_io
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hω) (1 / Real.sqrt 2) (by positivity)
    refine Set.mem_iUnion.mpr ⟨N, Set.mem_iInter.mpr fun m => Set.mem_iInter₂.mpr fun k hk => ?_⟩
    have hk_mem := Finset.mem_Ico.mp hk
    have hkN : N ≤ k := le_trans (le_max_right 1 N) hk_mem.1
    have hk1 : 1 ≤ k := le_trans (le_max_left 1 N) hk_mem.1
    intro hhit
    have hdist := hN k hkN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (X_pos k ω).le (Real.sqrt_nonneg _))] at hdist
    have hXk : X k ω = Real.sqrt (S (k - 1) ω) := by
      cases k with
      | zero => omega
      | succ k' =>
        simp only [hitEvent, Nat.add_sub_cancel, Set.mem_ofPred_eq] at hhit
        change (if ω (k' + 1) ≤ S k' ω ^ (-3 / 2 : ℝ) then Real.sqrt (S k' ω)
          else 1 / Real.sqrt (k' + 2)) = Real.sqrt (S (k' + 1 - 1) ω)
        rw [Nat.add_sub_cancel, if_pos hhit]
    have hden_le : ∑ j ∈ Finset.Icc 1 k, (X j ω) ^ 2 ≤ 2 * S (k - 1) ω := by
      have hSk : S k ω = 2 * S (k - 1) ω := by
        cases k with
        | zero => omega
        | succ k' =>
          have hS : S (k' + 1) ω = S k' ω + (X (k' + 1) ω) ^ 2 := rfl
          rw [hS, hXk, Nat.add_sub_cancel, Real.sq_sqrt (by linarith [one_le_S k' ω])]
          ring
      rw [← hSk, S_eq_one_add_sum]
      linarith
    have hSpos : 0 < S (k - 1) ω := by linarith [one_le_S (k - 1) ω]
    have hsqrt_le : Real.sqrt (∑ j ∈ Finset.Icc 1 k, (X j ω) ^ 2) ≤
        Real.sqrt (S (k - 1) ω) * Real.sqrt 2 := by
      rw [← Real.sqrt_mul hSpos.le, mul_comm]
      exact Real.sqrt_le_sqrt hden_le
    have hge : 1 / Real.sqrt 2 ≤
        X k ω / Real.sqrt (∑ j ∈ Finset.Icc 1 k, (X j ω) ^ 2) := by
      rw [hXk]
      have hden_pos : 0 < Real.sqrt (∑ j ∈ Finset.Icc 1 k, (X j ω) ^ 2) := by
        refine Real.sqrt_pos.mpr ?_
        have h1 : (1 / (k + 1 : ℝ)) ≤ (X k ω) ^ 2 := X_sq_ge_inv k ω hk1
        have hmem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩
        have hle := Finset.single_le_sum (fun j _ => sq_nonneg (X j ω)) hmem
        linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]
      rw [div_le_div_iff₀ (by positivity) hden_pos, one_mul]
      exact hsqrt_le
    linarith
  have hcompl_null : P ({ω : ℕ → ℝ |
      Tendsto (fun n => X n ω / Real.sqrt (∑ k ∈ Finset.Icc 1 n, (X k ω) ^ 2))
        atTop (nhds 0)}ᶜ) = 0 := ae_iff.mp hae
  have huniv : P Set.univ = 0 := by
    rw [← Set.union_compl_self {ω : ℕ → ℝ |
      Tendsto (fun n => X n ω / Real.sqrt (∑ k ∈ Finset.Icc 1 n, (X k ω) ^ 2))
        atTop (nhds 0)}]
    have hle := measure_union_le (μ := P) {ω : ℕ → ℝ |
      Tendsto (fun n => X n ω / Real.sqrt (∑ k ∈ Finset.Icc 1 n, (X k ω) ^ 2))
        atTop (nhds 0)} ({ω : ℕ → ℝ |
      Tendsto (fun n => X n ω / Real.sqrt (∑ k ∈ Finset.Icc 1 n, (X k ω) ^ 2))
        atTop (nhds 0)}ᶜ)
    rw [hzero_null, hcompl_null, add_zero] at hle
    exact le_antisymm hle bot_le
  rw [measure_univ] at huniv
  exact one_ne_zero huniv

end OMA.Mo462430Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462430.main) := OMA.Mo462430Proof.disproof
