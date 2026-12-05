import OMAStatements.S_mo_308204

namespace Mo308204Proof

open OMA.S_mo_308204 MeasureTheory Set Function
open scoped ENNReal Matrix

private abbrev Relations (d : ℕ) := Submodule ℚ (Fin d → ℚ)

private noncomputable def relations {d : ℕ} (x : Fin d → ℝ) : Relations d :=
  (Fintype.linearCombination ℚ x).ker

private theorem rel_mem {d : ℕ} (x : Fin d → ℝ) (q : Fin d → ℚ) :
    q ∈ relations x ↔ (fun i => (q i : ℝ)) ⬝ᵥ x = 0 := by
  simp only [relations, LinearMap.mem_ker, Fintype.linearCombination_apply, dotProduct,
    Rat.smul_def]

private theorem independent_iff {d : ℕ} (x : Fin d → ℝ) :
    LinearIndependent ℚ x ↔ relations x = ⊥ := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination, relations,
    LinearMap.ker_eq_bot]

private theorem rel_ne_top {d : ℕ} {x : Fin d → ℝ} (hx : (∑ i, x i) = 1) :
    relations x ≠ ⊤ := by
  intro heq
  have hmem : (fun _ : Fin d => (1 : ℚ)) ∈ relations x := by simp [heq]
  rw [rel_mem] at hmem
  simp [dotProduct, hx] at hmem

private theorem countable_relations (d : ℕ) : Countable (Relations d) := by
  have h : Surjective (fun s : Finset (Fin d → ℚ) => Submodule.span ℚ (s : Set (Fin d → ℚ))) := by
    intro W
    exact Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℚ W)
  exact h.countable

private theorem measurable_fiber {P : Type*} [MeasurableSpace P] {d : ℕ}
    {μ : P → Fin d → ℝ} (hm : Measurable μ) (W : Relations d) :
    MeasurableSet {p | relations (μ p) = W} := by
  classical
  have h (q : Fin d → ℚ) : MeasurableSet {p | q ∈ relations (μ p)} := by
    simp only [rel_mem, dotProduct]
    exact measurableSet_eq_fun
      (Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).comp hm))
      measurable_const
  have heq : {p | relations (μ p) = W} =
      ⋂ q : Fin d → ℚ, {p | q ∈ relations (μ p) ↔ q ∈ W} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun he q => he ▸ Iff.rfl, Submodule.ext⟩
  rw [heq]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq : q ∈ W
  · simpa only [hq, iff_true] using h q
  · simp only [hq, iff_false]
    exact (h q).compl

private theorem real_matrix_inj {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (hB : B.det = 1 ∨ B.det = -1) :
    Injective (B.map (Int.castRingHom ℝ)).mulVec := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  rw [Matrix.isUnit_iff_isUnit_det]
  change IsUnit ((Int.castRingHom ℝ).mapMatrix B).det
  rw [← RingHom.map_det]
  rcases hB with h | h <;> simp [h]

private theorem rational_bij {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (hB : B.det = 1 ∨ B.det = -1) : Bijective (rationalTranspose B) := by
  have hunit : IsUnit (B.transpose.map (Int.castRingHom ℚ)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    change IsUnit ((Int.castRingHom ℚ).mapMatrix B.transpose).det
    rw [← RingHom.map_det, Matrix.det_transpose]
    rcases hB with h | h <;> simp [h]
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hunit, Matrix.mulVec_surjective_iff_isUnit.mpr hunit⟩

private theorem rel_mulVec {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ)
    (x : Fin d → ℝ) :
    relations ((B.map (Int.castRingHom ℝ)).mulVec x) =
      (relations x).comap (rationalTranspose B) := by
  ext q
  rw [Submodule.mem_comap, rel_mem, rel_mem]
  have hcast : (fun i => ((rationalTranspose B q i : ℚ) : ℝ)) =
      (B.map (Int.castRingHom ℝ)).transpose.mulVec (fun i => (q i : ℝ)) := by
    ext i
    simp [rationalTranspose, Matrix.mulVec, dotProduct]
  rw [hcast, dotProduct_comm _ x, Matrix.dotProduct_transpose_mulVec]

private theorem rel_smul {d : ℕ} (x : Fin d → ℝ) {t : ℝ} (ht : t ≠ 0) :
    relations (t • x) = relations x := by
  ext q
  simp [rel_mem, dotProduct_smul, ht]

private theorem measurable_prepend {E : Type*} [MeasurableSpace E] (e : E) :
    Measurable (prepend e) := by
  refine measurable_pi_iff.mpr ?_
  intro n
  cases n with
  | zero => exact measurable_const
  | succ n => exact measurable_pi_apply n

private theorem mem_cone_prepend {d : ℕ} {E : Type*}
    {A : E → Matrix (Fin d) (Fin d) ℤ} {e : E} {p : ℕ → E} {x : Fin d → ℝ}
    (hdet : (A e).det = 1 ∨ (A e).det = -1)
    (hx : x ∈ cone A (prepend e p)) :
    ∃ y ∈ cone A p, ((A e).map (Int.castRingHom ℝ)).mulVec y = x := by
  have hn (n : ℕ) : ∃ z : Fin d → ℝ, (∀ i, 0 ≤ z i) ∧
      ((A e).map (Int.castRingHom ℝ)).mulVec
        (((product A p n).map (Int.castRingHom ℝ)).mulVec z) = x := by
    have hx' := Set.mem_iInter.mp hx (n + 1)
    rcases hx' with ⟨z, hz, hzx⟩
    refine ⟨z, hz, ?_⟩
    simpa only [product, prepend, Matrix.map_mul (f := Int.castRingHom ℝ), Matrix.mulVec_mulVec] using hzx
  obtain ⟨y, _, hy⟩ := hn 0
  simp only [product, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec] at hy
  refine ⟨y, Set.mem_iInter.mpr fun n => ?_, hy⟩
  obtain ⟨z, hz, heq⟩ := hn n
  exact ⟨z, hz, real_matrix_inj (A e) hdet (heq.trans hy.symm)⟩

private theorem rel_prepend {d : ℕ} {E : Type*}
    {A : E → Matrix (Fin d) (Fin d) ℤ} {e : E} {p : ℕ → E}
    {u x : Fin d → ℝ} (hdet : (A e).det = 1 ∨ (A e).det = -1)
    (hu : IsDirection A (prepend e p) u) (hx : IsDirection A p x) :
    (relations u).map (rationalTranspose (A e)) = relations x := by
  have humem : u ∈ cone A (prepend e p) := by
    rw [hu.2]
    exact ⟨1, zero_le_one, (one_smul ℝ u).symm⟩
  obtain ⟨y, hymem, hy⟩ := mem_cone_prepend hdet humem
  rw [hx.2] at hymem
  obtain ⟨t, _, ht⟩ := hymem
  rw [ht, Matrix.mulVec_smul] at hy
  have ht0 : t ≠ 0 := by
    rintro rfl
    simpa [← hy] using hu.1
  rw [← hy, rel_smul _ ht0, rel_mulVec]
  exact Submodule.map_comap_eq_of_surjective (rational_bij _ hdet).2 _

private theorem rational_word_cons {d : ℕ} {E : Type*}
    (A : E → Matrix (Fin d) (Fin d) ℤ) (e : E) (w : List E) :
    rationalTranspose (wordMatrix A (e :: w)) =
      (rationalTranspose (wordMatrix A w)).comp (rationalTranspose (A e)) := by
  simp only [wordMatrix, List.map_cons, List.prod_cons, rationalTranspose, Matrix.transpose_mul]
  rw [Matrix.map_mul (f := Int.castRingHom ℚ), Matrix.mulVecLin_mul]

private theorem orbit_repeats {X : Type*} {f : X → X} (hf : Injective f) (x : X)
    (hfinite : (Set.range fun n : ℕ => f^[n] x).Finite) :
    ∃ n : ℕ, 0 < n ∧ f^[n] x = x := by
  let _ := hfinite.to_subtype
  let g (n : ℕ) : Set.range (fun n : ℕ => f^[n] x) := ⟨f^[n] x, ⟨n, rfl⟩⟩
  have he : ∃ m n : ℕ, g m = g n ∧ m < n := by
    obtain ⟨m, n, he, hne⟩ := Function.not_injective_iff.mp (not_injective_infinite_finite g)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨m, n, he, h⟩
    · exact ⟨n, m, he.symm, h⟩
  obtain ⟨m, n, he, hlt⟩ := he
  refine ⟨n - m, by omega, (hf.iterate m) ?_⟩
  rw [← Function.iterate_add_apply, show m + (n - m) = n by omega]
  exact congrArg Subtype.val he.symm

private theorem iterate_map {d : ℕ} (L : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ))
    (n : ℕ) (W : Relations d) :
    (Submodule.map L)^[n] W = W.map (L ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (Submodule.map_id _).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    exact (Submodule.map_comp (L ^ n) L W).symm

private theorem word_bij {d : ℕ} {E : Type*}
    (A : E → Matrix (Fin d) (Fin d) ℤ)
    (hdet : ∀ e, (A e).det = 1 ∨ (A e).det = -1)
    (w : List E) : Bijective (rationalTranspose (wordMatrix A w)) := by
  induction w with
  | nil =>
    apply rational_bij
    exact Or.inl Matrix.det_one
  | cons e w ih =>
    rw [rational_word_cons]
    exact ih.comp (rational_bij (A e) (hdet e))

private theorem atom_ne_top {P : Type*} [MeasurableSpace P] {d : ℕ}
    (ν : Measure P) {μ : P → Fin d → ℝ} (hdir : ∀ᵐ p ∂ν, (∑ i, μ p i) = 1) :
    ν {p | relations (μ p) = ⊤} = 0 := by
  simpa only [not_not] using ae_iff.mp (hdir.mono fun _ hp => rel_ne_top hp)

private theorem tsum_fibers {P : Type*} [MeasurableSpace P] {d : ℕ}
    (ν : Measure P) [IsProbabilityMeasure ν] {μ : P → Fin d → ℝ} (hm : Measurable μ) :
    (∑' W : Relations d, ν {p | relations (μ p) = W}) = 1 := by
  have _ := countable_relations d
  have hdisj : Pairwise (Disjoint on fun W : Relations d => {p | relations (μ p) = W}) := by
    intro U W hne
    refine Set.disjoint_left.mpr fun p hp hq => hne ?_
    exact (show relations (μ p) = U from hp).symm.trans hq
  have hcover : (⋃ W : Relations d, {p | relations (μ p) = W}) = Set.univ := by
    ext p
    simp
  rw [← measure_iUnion hdisj (measurable_fiber hm), hcover, measure_univ]

private theorem ae_independent_of_no_atoms {P : Type*} [MeasurableSpace P] {d : ℕ}
    (ν : Measure P) {μ : P → Fin d → ℝ}
    (h : ∀ W : Relations d, W ≠ ⊥ → ν {p | relations (μ p) = W} = 0) :
    ∀ᵐ p ∂ν, LinearIndependent ℚ (μ p) := by
  have _ := countable_relations d
  rw [ae_iff]
  have heq : {p | ¬ LinearIndependent ℚ (μ p)} =
      ⋃ W : {U : Relations d // U ≠ ⊥}, {p | relations (μ p) = W.1} := by
    ext p
    simp only [mem_ofPred_eq, independent_iff, mem_iUnion, Subtype.exists]
    exact ⟨fun hp => ⟨relations (μ p), hp, rfl⟩, fun ⟨W, hW, he⟩ => he ▸ hW⟩
  rw [heq, measure_iUnion_null_iff]
  exact fun W => h W.1 W.2

end Mo308204Proof

open Mo308204Proof OMA.S_mo_308204 MeasureTheory Set Function
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_308204.main := by
  classical
  intro d V E _ target weight ν A μ a w hprob hlaw hdet _ hreach hreturn hword hm hdir
  let mass (v : V) (W : Relations d) := ν v {p | relations (μ p) = W}
  let proper (W : Relations d) : Prop := W ≠ ⊥ ∧ W ≠ ⊤
  have _ := countable_relations d
  have hproper (B : Matrix (Fin d) (Fin d) ℤ)
      (hB : Bijective (rationalTranspose B)) (W : Relations d) (hW : proper W) :
      proper (W.map (rationalTranspose B)) := by
    let e := LinearEquiv.ofBijective (rationalTranspose B) hB
    exact ⟨fun h => hW.1 (Submodule.map_eq_bot_iff (e := e).mp h),
      fun h => hW.2 (Submodule.map_eq_top_iff (e := e).mp h)⟩
  have htop (v : V) : mass v ⊤ = 0 :=
    atom_ne_top (ν v) ((hdir v).mono fun _ h => h.1)
  have mass_le_one (v : V) (W : Relations d) : mass v W ≤ 1 := by
    let _ := hprob v
    simpa only [measure_univ] using
      (measure_mono (μ := ν v) (subset_univ {p | relations (μ p) = W}))
  have hzero : ∀ v W, proper W → mass v W = 0 := by
    intro v₀ W₀ hW₀
    by_contra h0
    let T := {W : Relations d // proper W}
    let m : ℝ≥0∞ := ⨆ (v : V) (W : T), mass v W
    have hbound (v : V) (W : Relations d) (hW : proper W) : mass v W ≤ m :=
      le_iSup₂ (f := fun v (W : T) => mass v W) v ⟨W, hW⟩
    have hmone : m ≤ 1 := iSup_le fun v => iSup_le fun W => mass_le_one v W
    have hmfin := ne_top_of_le_ne_top ENNReal.one_ne_top hmone
    have hmpos : 0 < m := (pos_iff_ne_zero.mpr h0).trans_le (hbound v₀ W₀ hW₀)
    have hbalance (t : V) (U : Relations d) :
        mass t U = ∑' e, weight t e * mass (target e) (U.map (rationalTranspose (A e))) := by
      unfold mass
      conv_lhs => rw [hlaw.2 t]
      rw [Measure.sum_apply _ (measurable_fiber hm U)]
      refine tsum_congr fun e => ?_
      by_cases he : weight t e = 0
      · simp [he]
      · have hdom : weight t e • (ν (target e)).map (prepend e) ≤ ν t := by
          rw [hlaw.2 t]
          exact Measure.le_sum _ e
        have hpre : ∀ᵐ p ∂ν (target e), IsDirection A (prepend e p) (μ (prepend e p)) := by
          have h := (ae_mono hdom) (hdir t)
          rw [Measure.ae_ennreal_smul_measure_eq he] at h
          exact ae_of_ae_map (measurable_prepend e).aemeasurable h
        have hfib : ∀ᵐ p ∂ν (target e),
            (relations (μ (prepend e p)) = U) ↔
              (relations (μ p) = U.map (rationalTranspose (A e))) := by
          filter_upwards [hpre, hdir (target e)] with p hp hp'
          rw [← rel_prepend (hdet e) hp hp']
          exact (Submodule.map_injective_of_injective (rational_bij _ (hdet e)).1).eq_iff.symm
        rw [Measure.smul_apply, Measure.map_apply (measurable_prepend e) (measurable_fiber hm U)]
        change weight t e * ν (target e) {p | relations (μ (prepend e p)) = U} = _
        have hcongr : ν (target e) {p | relations (μ (prepend e p)) = U} =
            ν (target e) {p | relations (μ p) = U.map (rationalTranspose (A e))} :=
          measure_congr (hfib.mono fun _ hp => propext hp)
        rw [hcongr]
    -- A positive-probability word carries a deficit from the global supremum
    -- back to its starting state, scaled by its probability.
    have hstep (t : V) (U : Relations d) (hU : proper U) (e : E) :
        weight t e * (m - mass (target e) (U.map (rationalTranspose (A e)))) ≤ m - mass t U := by
      let f (i : E) := weight t i * mass (target i) (U.map (rationalTranspose (A i)))
      let g (i : E) := weight t i * (m - mass (target i) (U.map (rationalTranspose (A i))))
      have hsum : (∑' i, f i) + (∑' i, g i) = m := by
        rw [← ENNReal.tsum_add]
        have heq (i : E) : f i + g i = weight t i * m := by
          rw [show f i + g i = weight t i *
              (mass (target i) (U.map (rationalTranspose (A i))) +
                (m - mass (target i) (U.map (rationalTranspose (A i))))) from
            (mul_add _ _ _).symm]
          rw [add_comm, tsub_add_cancel_of_le (hbound _ _ (hproper _ (rational_bij _ (hdet i)) _ hU))]
        simp only [heq, ENNReal.tsum_mul_right, hlaw.1 t, one_mul]
      have hf : (∑' i, f i) = mass t U := (hbalance t U).symm
      have hg : (∑' i, g i) = m - mass t U := by
        rw [hf] at hsum
        rw [← hsum]
        exact (ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top hmfin (hbound t U hU))).symm
      exact hg ▸ ENNReal.le_tsum e
    have hwalk : ∀ (u : List E) (s t : V), PositiveWord target weight s u t →
        ∀ U : Relations d, proper U →
          wordWeight target weight s u *
            (m - mass t (U.map (rationalTranspose (wordMatrix A u)))) ≤ m - mass s U := by
      intro u
      induction u with
      | nil =>
        intro s t h U _
        change s = t at h
        subst t
        simp [wordWeight, wordMatrix, rationalTranspose, Matrix.mulVecLin_one]
      | cons e u ih =>
        intro s t h U hU
        obtain ⟨_, htail⟩ := h
        rw [rational_word_cons, Submodule.map_comp, wordWeight, mul_assoc]
        exact (mul_le_mul_right
          (ih (target e) t htail _ (hproper _ (rational_bij _ (hdet e)) _ hU)) _).trans
          (hstep s U hU e)
    have hexists : ∃ U : Relations d, proper U ∧ mass a U = m := by
      by_contra hn
      obtain ⟨ε, hε, hεm⟩ := exists_between hmpos
      let _ := hprob a
      have hfin : {U : T | ε ≤ mass a U}.Finite := by
        refine (ENNReal.finite_const_le_of_tsum_ne_top ?_ hε.ne')
        have hle : (∑' U : T, mass a U) ≤ ∑' U : Relations d, mass a U :=
          ENNReal.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
            (fun _ _ => bot_le) (fun _ => le_rfl) ENNReal.summable
        apply ne_top_of_le_ne_top _ hle
        change (∑' U : Relations d, ν a {p | relations (μ p) = U}) ≠ ⊤
        rw [tsum_fibers (ν a) hm]
        exact ENNReal.one_ne_top
      obtain ⟨b, hbm, hb⟩ : ∃ b : ℝ≥0∞, b < m ∧ ∀ U : T, mass a U ≤ b := by
        by_cases hs : {U : T | ε ≤ mass a U}.Nonempty
        · obtain ⟨U, hU, hmax⟩ := Set.exists_max_image _ (fun U : T => mass a U) hfin hs
          refine ⟨mass a U, lt_of_le_of_ne (hbound a U U.2)
            (fun he => hn ⟨U, U.2, he⟩), fun W => ?_⟩
          by_cases hW : ε ≤ mass a W
          · exact hmax W hW
          · exact (le_of_not_ge hW).trans hU
        · exact ⟨ε, hεm, fun U => le_of_not_ge fun h => hs ⟨U, h⟩⟩
      obtain ⟨δ, hδ, hδreach⟩ := hreach
      let c := δ * (m - b)
      have hcpos : 0 < c := ENNReal.mul_pos hδ.ne' (tsub_pos_of_lt hbm).ne'
      have hc (v : V) (W : T) : c ≤ m - mass v W := by
        obtain ⟨u, hu, hw⟩ := hδreach v
        have hU := hproper _ (word_bij A hdet u) W W.2
        exact (mul_le_mul' hw (tsub_le_tsub_left (hb ⟨_, hU⟩) _)).trans
          (hwalk u v a hu W W.2)
      have hmc : m ≤ m - c := by
        refine iSup_le fun v => iSup_le fun W => ?_
        have hcle : c ≤ m := (hc v W).trans tsub_le_self
        have hwle := hbound v W W.2
        exact (ENNReal.le_sub_iff_add_le_right (ne_top_of_le_ne_top hmfin hcle) hcle).2
          ((ENNReal.le_sub_iff_add_le_left (ne_top_of_le_ne_top hmfin hwle) hwle).1 (hc v W))
      exact (not_lt_of_ge hmc) (ENNReal.sub_lt_self hmfin hmpos.ne' hcpos.ne')
    obtain ⟨U, hU, hUmax⟩ := hexists
    have hfin : {W : Relations d | m ≤ mass a W}.Finite := by
      let _ := hprob a
      apply ENNReal.finite_const_le_of_tsum_ne_top _ hmpos.ne'
      change (∑' W : Relations d, ν a {p | relations (μ p) = W}) ≠ ⊤
      rw [tsum_fibers (ν a) hm]
      exact ENNReal.one_ne_top
    have hwpos : 0 < wordWeight target weight a w := by
      have hpos : ∀ (u : List E) (s t : V), PositiveWord target weight s u t →
          0 < wordWeight target weight s u := by
        intro u
        induction u with
        | nil => simp [wordWeight]
        | cons e u ih =>
          intro s t h
          exact ENNReal.mul_pos h.1.ne' (ih _ _ h.2).ne'
      exact hpos w a a hreturn
    let L := rationalTranspose (wordMatrix A w)
    have horbit (n : ℕ) : proper ((Submodule.map L)^[n] U) ∧
        mass a ((Submodule.map L)^[n] U) = m := by
      induction n with
      | zero => exact ⟨hU, hUmax⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨hproper _ (word_bij A hdet w) _ ih.1, ?_⟩
        have h := hwalk w a a hreturn _ ih.1
        rw [ih.2, tsub_self, nonpos_iff_eq_zero, mul_eq_zero] at h
        exact le_antisymm (hbound _ _ (hproper _ (word_bij A hdet w) _ ih.1))
          (tsub_eq_zero_iff_le.mp (h.resolve_left hwpos.ne'))
    have hfinite : (Set.range fun n : ℕ => (Submodule.map L)^[n] U).Finite :=
      hfin.subset (by
        rintro _ ⟨n, rfl⟩
        exact (horbit n).2.ge)
    obtain ⟨n, hn, heq⟩ := orbit_repeats
      (Submodule.map_injective_of_injective (word_bij A hdet w).1) U hfinite
    rw [iterate_map] at heq
    exact hword U n hU.1 hU.2 hn heq
  intro v
  apply ae_independent_of_no_atoms (ν v)
  intro W hW
  by_cases h : W = ⊤
  · exact h ▸ htop v
  · exact hzero v W ⟨hW, h⟩
