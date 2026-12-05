import OMAStatements.S_mo_513409

open OMA.S_mo_513409

namespace OMA.P513409

/-! ### Part 1: Continuity and 1D IVT helpers -/

private lemma continuous_mvPolynomial_aeval {ι : Type*} [Fintype ι] (f : MvPolynomial ι ℚ) :
    Continuous (fun t : ι → ℝ => MvPolynomial.aeval t f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (continuous_apply i)

private lemma continuous_poly_mvEval {ι : Type*} [Fintype ι]
    (P : Polynomial (MvPolynomial ι ℚ)) :
    Continuous (fun p : (ι → ℝ) × ℝ =>
      (P.map (MvPolynomial.aeval p.1).toRingHom).eval p.2) := by
  have hrew : (fun p : (ι → ℝ) × ℝ =>
      (P.map (MvPolynomial.aeval p.1).toRingHom).eval p.2) =
      fun p => ∑ i ∈ Finset.range (P.natDegree + 1),
        MvPolynomial.aeval p.1 (P.coeff i) * p.2 ^ i := by
    funext p
    rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Polynomial.coeff_map]
    · exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
  rw [hrew]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_mvPolynomial_aeval (P.coeff i)).comp continuous_fst).mul
    (continuous_snd.pow i)

private lemma exists_sign_change_of_hasDerivAt_ne_zero {f : ℝ → ℝ} {a c : ℝ}
    (hf0 : f a = 0) (hfd : HasDerivAt f c a) (hc : c ≠ 0) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → f (a - δ) * f (a + δ) < 0 := by
  have htend : Filter.Tendsto (fun t : ℝ => t⁻¹ * f (a + t)) (nhdsWithin 0 {0}ᶜ) (nhds c) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hfd)
    simpa [hf0, smul_eq_mul] using h
  have htend_neg : Filter.Tendsto (fun t : ℝ => (-t)⁻¹ * f (a + -t))
      (nhdsWithin 0 {0}ᶜ) (nhds c) := by
    refine htend.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcn : Continuous (fun t : ℝ => -t) := continuous_neg
      have h0 : Filter.Tendsto (fun t : ℝ => -t) (nhds (0 : ℝ)) (nhds (-(0 : ℝ))) :=
        hcn.continuousAt.tendsto
      rw [neg_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.mpr ht
  have hprod : Filter.Tendsto (fun t : ℝ => (t⁻¹ * f (a + t)) * ((-t)⁻¹ * f (a + -t)))
      (nhdsWithin 0 {0}ᶜ) (nhds (c * c)) := htend.mul htend_neg
  have hcc : 0 < c * c := mul_self_pos.mpr hc
  have hev : ∀ᶠ t in nhdsWithin 0 ({0}ᶜ : Set ℝ),
      0 < (t⁻¹ * f (a + t)) * ((-t)⁻¹ * f (a + -t)) :=
    hprod.eventually (Ioi_mem_nhds hcc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀, hmem⟩ := hev
  refine ⟨δ₀, hδ₀, fun δ hδpos hδlt => ?_⟩
  have hδne : δ ≠ 0 := ne_of_gt hδpos
  have hdist : dist δ 0 < δ₀ := by simpa [Real.dist_eq, abs_of_pos hδpos] using hδlt
  have hpos := hmem hdist hδne
  have heq : (δ⁻¹ * f (a + δ)) * ((-δ)⁻¹ * f (a + -δ)) =
      -(f (a - δ) * f (a + δ)) / δ ^ 2 := by
    rw [sub_eq_add_neg]
    field_simp [hδne]
  rw [heq] at hpos
  have hsq : 0 < δ ^ 2 := sq_pos_of_pos hδpos
  have hneg_pos : 0 < -(f (a - δ) * f (a + δ)) := (div_pos_iff_of_pos_right hsq).mp hpos
  linarith

private lemma exists_root_Icc_of_mul_neg {f : ℝ → ℝ} {a δ : ℝ}
    (hδ : 0 < δ) (hcont : Continuous f) (hneg : f (a - δ) * f (a + δ) < 0) :
    ∃ x ∈ Set.Icc (a - δ) (a + δ), f x = 0 := by
  have hab : a - δ ≤ a + δ := by linarith
  rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (f (a + δ)) (f (a - δ)) := ⟨le_of_lt h2, le_of_lt h1⟩
    exact intermediate_value_Icc' hab hcont.continuousOn hmem
  · have hmem : (0 : ℝ) ∈ Set.Icc (f (a - δ)) (f (a + δ)) := ⟨le_of_lt h1, le_of_lt h2⟩
    exact intermediate_value_Icc hab hcont.continuousOn hmem

/-! ### Part 2: Cleared-denominator substitution -/

private noncomputable def substCleared {ι B : Type*}
    (D : MvPolynomial B ℚ) (Rs : ι → Polynomial (MvPolynomial B ℚ))
    (p : MvPolynomial ι ℚ) : Polynomial (MvPolynomial B ℚ) :=
  ∑ s ∈ p.support,
    Polynomial.C (MvPolynomial.C (p.coeff s) * D ^ (p.totalDegree - s.sum fun _ e => e)) *
      ∏ k ∈ s.support, (Rs k) ^ (s k)

private lemma eval_map_substCleared {ι B : Type*} {K : Type*} [Field K] [Algebra ℚ K]
    (D : MvPolynomial B ℚ) (Rs : ι → Polynomial (MvPolynomial B ℚ))
    (p : MvPolynomial ι ℚ) (ψ : MvPolynomial B ℚ →ₐ[ℚ] K) (hD : ψ D ≠ 0) (x : K) :
    ((substCleared D Rs p).map ψ.toRingHom).eval x =
      (ψ D) ^ p.totalDegree *
        MvPolynomial.aeval (fun k => ((Rs k).map ψ.toRingHom).eval x / ψ D) p := by
  unfold substCleared
  rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hle : (s.sum fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow]
  have hψC : ψ (MvPolynomial.C (p.coeff s)) = algebraMap ℚ K (p.coeff s) := by
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
  rw [hψC]
  have hsplit : (ψ D) ^ p.totalDegree =
      (ψ D) ^ (p.totalDegree - s.sum fun _ e => e) * (ψ D) ^ (s.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hpow_prod : (ψ D) ^ (s.sum fun _ e => e) = ∏ k ∈ s.support, (ψ D) ^ (s k) := by
    rw [Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  rw [hsplit, hpow_prod]
  have hcancel : (∏ k ∈ s.support, (ψ D) ^ (s k)) *
      (∏ k ∈ s.support, (((Rs k).map ψ.toRingHom).eval x / ψ D) ^ (s k)) =
      ∏ k ∈ s.support, ((Rs k).map ψ.toRingHom).eval x ^ (s k) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hD)]
  change algebraMap ℚ K (p.coeff s) * (ψ D) ^ (p.totalDegree - s.sum fun _ e => e) *
      ∏ k ∈ s.support, ((Rs k).map ψ.toRingHom).eval x ^ (s k) =
    (ψ D) ^ (p.totalDegree - s.sum fun _ e => e) * (∏ k ∈ s.support, (ψ D) ^ (s k)) *
      (algebraMap ℚ K (p.coeff s) *
        ∏ k ∈ s.support, (((Rs k).map ψ.toRingHom).eval x / ψ D) ^ (s k))
  rw [← hcancel]
  ring

/-! ### Part 3: Real algebraic specialization lemma -/

private lemma algIndep_empty {ι : Type*} (z : ι → ℝ) :
    Function.Injective
      (MvPolynomial.aeval (R := ℚ) (fun b : (∅ : Finset ι) => z b.1)) := by
  intro f g hfg
  have hC : ∀ p : MvPolynomial (∅ : Finset ι) ℚ, p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hp hq
    | mul_X p b _ => exact (Finset.notMem_empty _ b.2).elim
  rw [hC f, hC g] at hfg ⊢
  simp only [MvPolynomial.aeval_C] at hfg
  exact congrArg MvPolynomial.C (Rat.cast_injective hfg)

private lemma aeval_mem_algebraicClosure {x : ℝ} (hx : x ∈ algebraicClosure ℚ ℝ)
    (r : Polynomial ℚ) : Polynomial.aeval x r ∈ algebraicClosure ℚ ℝ := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem hx i)

private lemma real_algebraic_specialization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℝ) (P : Finset (MvPolynomial ι ℚ)) (hP : ∀ p ∈ P, MvPolynomial.aeval z p = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z' : ι → ℝ,
      (∀ k, z' k ∈ algebraicClosure ℚ ℝ) ∧
      (∀ p ∈ P, MvPolynomial.aeval z' p = 0) ∧
      (∀ k, |z' k - z k| < ε) := by
  classical
  -- Step 1: Choose a maximal algebraically independent subset B ⊆ ι
  let AlgIndep : Finset ι → Prop := fun S =>
    Function.Injective (MvPolynomial.aeval (R := ℚ) (fun b : S => z b.1))
  let good : Finset (Finset ι) := Finset.univ.filter AlgIndep
  have hgood_ne : good.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, algIndep_empty z⟩⟩
  obtain ⟨B, hB_mem, hB_max⟩ := good.exists_max_image Finset.card hgood_ne
  have hB_indep : AlgIndep B := (Finset.mem_filter.mp hB_mem).2
  let zB : B → ℝ := fun b => z b.1
  let F : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (z '' (B : Set ι))
  let φ : MvPolynomial B ℚ →ₐ[ℚ] F :=
    MvPolynomial.aeval (fun b : B =>
      (⟨z b.1, IntermediateField.subset_adjoin ℚ _ ⟨b.1, b.2, rfl⟩⟩ : F))
  have hφ_val : ∀ f : MvPolynomial B ℚ, ((φ f : F) : ℝ) = MvPolynomial.aeval zB f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp [φ]
    | add p q hp hq =>
      simp [map_add, hp, hq]
    | mul_X p b hp =>
      simp [map_mul, φ, zB, hp]
  have hφ_ring : (algebraMap F ℝ).comp φ.toRingHom = (MvPolynomial.aeval (R := ℚ) zB).toRingHom :=
    RingHom.ext hφ_val
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    apply hB_indep
    rw [← hφ_val f, ← hφ_val g, hfg]
  -- Step 2: Every z k is algebraic over F
  have hz_alg : ∀ k : ι, IsAlgebraic F (z k) := by
    intro k
    by_cases hk : k ∈ B
    · have hmem : z k ∈ F := IntermediateField.subset_adjoin ℚ _ ⟨k, hk, rfl⟩
      exact isAlgebraic_algebraMap (⟨z k, hmem⟩ : F)
    · let B' : Finset ι := insert k B
      have hB'_not : ¬ AlgIndep B' := by
        intro h
        have hmem' : B' ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        have hle := hB_max B' hmem'
        have hcard : B'.card = B.card + 1 := Finset.card_insert_of_notMem hk
        omega
      have hker : ∃ f : MvPolynomial B' ℚ, f ≠ 0 ∧
          MvPolynomial.aeval (R := ℚ) (fun b : B' => z b.1) f = 0 := by
        by_contra hnone
        push Not at hnone
        apply hB'_not
        intro f g hfg
        have hsub : MvPolynomial.aeval (R := ℚ) (fun b : B' => z b.1) (f - g) = 0 := by
          rw [map_sub, hfg, sub_self]
        by_contra hne
        exact hnone (f - g) (sub_ne_zero.mpr hne) hsub
      obtain ⟨f, hf_ne, hf_eval⟩ := hker
      let eB : B' ≃ Option B :=
        { toFun := fun b =>
            if h : b.1 = k then none
            else some ⟨b.1, (Finset.mem_insert.mp b.2).resolve_left h⟩
          invFun := fun o =>
            match o with
            | none => ⟨k, Finset.mem_insert_self k B⟩
            | some b => ⟨b.1, Finset.mem_insert_of_mem b.2⟩
          left_inv := fun b => by
            by_cases h : b.1 = k
            · ext; simp [h]
            · ext; simp [h]
          right_inv := fun o => by
            cases o with
            | none => simp
            | some b =>
              have hne : b.1 ≠ k := fun h => hk (h ▸ b.2)
              simp [hne] }
      let g : Polynomial (MvPolynomial B ℚ) :=
        MvPolynomial.optionEquivLeft ℚ B (MvPolynomial.rename eB f)
      have hg_ne : g ≠ 0 := by
        intro hg0
        apply hf_ne
        have h1 : MvPolynomial.rename eB f = 0 :=
          (MvPolynomial.optionEquivLeft ℚ B).injective (by simpa [g] using hg0)
        exact (MvPolynomial.renameEquiv ℚ eB).injective (by simpa using h1)
      let gF : Polynomial F := g.map φ.toRingHom
      have hgF_ne : gF ≠ 0 := by
        intro h0
        exact hg_ne ((Polynomial.map_injective φ.toRingHom hφ_inj) (by simpa [gF] using h0))
      refine ⟨gF, hgF_ne, ?_⟩
      have hcomm : ∀ p : MvPolynomial B' ℚ,
          Polynomial.aeval (z k) ((MvPolynomial.optionEquivLeft ℚ B (MvPolynomial.rename eB p)).map
            φ.toRingHom) = MvPolynomial.aeval (R := ℚ) (fun b : B' => z b.1) p := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a =>
          simp [MvPolynomial.optionEquivLeft_C, Polynomial.aeval_C]
        | add p q hp hq =>
          simp only [map_add, Polynomial.map_add]
          rw [hp, hq]
        | mul_X p b hp =>
          simp only [map_mul, Polynomial.map_mul, MvPolynomial.rename_X, MvPolynomial.aeval_X]
          rw [hp]
          congr 1
          by_cases hbk : b.1 = k
          · have he : eB b = none := by simp [eB, hbk]
            rw [he, MvPolynomial.optionEquivLeft_X_none, Polynomial.map_X, Polynomial.aeval_X, hbk]
          · have hbB : b.1 ∈ B := (Finset.mem_insert.mp b.2).resolve_left hbk
            have he : eB b = some ⟨b.1, hbB⟩ := by simp [eB, hbk]
            rw [he, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_C, Polynomial.aeval_C]
            change ((φ (MvPolynomial.X ⟨b.1, hbB⟩) : F) : ℝ) = z b.1
            rw [hφ_val]
            simp [zB]
      rw [← hf_eval]
      exact hcomm f
  -- Step 3: Every element of F is a ratio of elements in the image of φ
  let K₀ : IntermediateField ℚ ℝ :=
    { carrier := {r : ℝ | ∃ num den : MvPolynomial B ℚ,
        MvPolynomial.aeval zB den ≠ 0 ∧
        r = MvPolynomial.aeval zB num / MvPolynomial.aeval zB den}
      mul_mem' := by
        rintro _ _ ⟨n₁, d₁, hd₁, rfl⟩ ⟨n₂, d₂, hd₂, rfl⟩
        refine ⟨n₁ * n₂, d₁ * d₂, by simp [hd₁, hd₂], ?_⟩
        simp [div_mul_div_comm]
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨n₁, d₁, hd₁, rfl⟩ ⟨n₂, d₂, hd₂, rfl⟩
        refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, by simp [hd₁, hd₂], ?_⟩
        simp only [map_add, map_mul]
        field_simp [hd₁, hd₂]
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      inv_mem' := by
        rintro _ ⟨n, d, hd, rfl⟩
        by_cases hn : MvPolynomial.aeval zB n = 0
        · exact ⟨0, 1, by simp, by simp [hn]⟩
        · exact ⟨d, n, hn, by rw [inv_div]⟩
      algebraMap_mem' := fun q => ⟨MvPolynomial.C q, 1, by simp, by simp⟩ }
  have hF_le_K₀ : F ≤ K₀ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨MvPolynomial.X ⟨b, hb⟩, 1, by simp, by simp [zB]⟩
  have hF_frac : ∀ x : F, ∃ num den : MvPolynomial B ℚ, φ den ≠ 0 ∧ x = φ num / φ den := by
    intro x
    obtain ⟨num, den, hden, hx⟩ := hF_le_K₀ x.2
    refine ⟨num, den, ?_, ?_⟩
    · intro h0
      apply hden
      rw [← hφ_val den, h0]
      rfl
    · apply Subtype.ext
      simp only [IntermediateField.coe_div, hφ_val]
      exact hx
  -- Step 4: Clearing denominators of any polynomial over F
  have hclear : ∀ q : Polynomial F,
      ∃ (d : MvPolynomial B ℚ) (Q : Polynomial (MvPolynomial B ℚ)),
        φ d ≠ 0 ∧ Polynomial.C (φ d) * q = Q.map φ.toRingHom := by
    intro q
    choose num den hden hcoeff using fun j : ℕ => hF_frac (q.coeff j)
    let d : MvPolynomial B ℚ := ∏ j ∈ q.support, den j
    have hd : φ d ≠ 0 := by
      simp only [d, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hden j
    let Q : Polynomial (MvPolynomial B ℚ) :=
      ∑ j ∈ q.support, Polynomial.monomial j (num j * ∏ i ∈ q.support.erase j, den i)
    refine ⟨d, Q, hd, ?_⟩
    ext j
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_map, Q, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    by_cases hj : j ∈ q.support
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
        rw [hcoeff j]
        have hsplit : φ d = φ (den j) * φ (∏ i ∈ q.support.erase j, den i) := by
          rw [← map_mul, Finset.mul_prod_erase q.support den hj]
        rw [hsplit]
        field_simp [hden j]
      · intro b _ hbj
        simp [hbj]
      · intro hnot; exact (hnot hj).elim
    · rw [Finset.sum_eq_zero]
      · have hqj : q.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
        simp [hqj]
      · intro b hb
        have hbj : b ≠ j := fun h => hj (h ▸ hb)
        simp [hbj]
  -- Step 5: Primitive element theorem for L = F(z 0, ..., z (m-1)) over F
  let L : IntermediateField F ℝ := IntermediateField.adjoin F (Set.range z)
  have : Finite (Set.range z) := Set.finite_range z
  have : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin fun x hx => by
      rcases hx with ⟨k, rfl⟩
      exact (hz_alg k).isIntegral
  have : Algebra.IsSeparable F L := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F L
  let α₀ : ℝ := (α : ℝ)
  have hα_int_L : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have hα_alg_L : IsAlgebraic F α := hα_int_L.isAlgebraic
  have hα₀_alg : IsAlgebraic F α₀ := (IntermediateField.isAlgebraic_iff (x := α)).mp hα_alg_L
  have hα₀_int : IsIntegral F α₀ := hα₀_alg.isIntegral
  have hz_poly : ∀ k : ι, ∃ p : Polynomial F, Polynomial.aeval α₀ p = z k := by
    intro k
    let zkL : L := ⟨z k, IntermediateField.subset_adjoin F _ ⟨k, rfl⟩⟩
    have hmem : zkL ∈ (IntermediateField.adjoin F ({α} : Set L)).toSubalgebra := by
      have hα' : IntermediateField.adjoin F ({α} : Set L) = ⊤ := hα
      rw [hα']
      trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_alg_L,
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p, hp⟩ := hmem
    refine ⟨p, ?_⟩
    have hval := congrArg (fun u : L => (u : ℝ)) hp
    simpa [zkL, α₀, Polynomial.aeval_algHom_apply] using hval
  choose pk hpk using hz_poly
  choose dk Qk hdk hQk using fun k : ι => hclear (pk k)
  let D_all : MvPolynomial B ℚ := ∏ k : ι, dk k
  have hD_all_φ : φ D_all ≠ 0 := by
    simp only [D_all, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => hdk k
  have hD_all_zB : MvPolynomial.aeval zB D_all ≠ 0 := by
    rw [← hφ_val D_all]
    exact fun h0 => hD_all_φ (Subtype.ext h0)
  let Rs : ι → Polynomial (MvPolynomial B ℚ) :=
    fun k => Polynomial.C (∏ l ∈ Finset.univ.erase k, dk l) * Qk k
  have hRs_map : ∀ k : ι,
      Polynomial.C (φ D_all) * pk k = (Rs k).map φ.toRingHom := by
    intro k
    have hsplit : D_all = (∏ l ∈ Finset.univ.erase k, dk l) * dk k := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ dk (Finset.mem_univ k)]
    rw [hsplit, map_mul, Polynomial.C_mul, mul_assoc, hQk k]
    simp only [Rs, Polynomial.map_mul, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hRs_eval : ∀ k : ι,
      ((Rs k).map (MvPolynomial.aeval zB).toRingHom).eval α₀ / MvPolynomial.aeval zB D_all = z k := by
    intro k
    have hev := congrArg (Polynomial.aeval α₀) (hRs_map k)
    simp only [map_mul, Polynomial.aeval_C, hpk k] at hev
    have hmap : ((Rs k).map (MvPolynomial.aeval zB).toRingHom).eval α₀ =
        Polynomial.aeval α₀ ((Rs k).map φ.toRingHom) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map, hφ_ring]
    rw [hmap, ← hev]
    change ((φ D_all : F) : ℝ) * z k / MvPolynomial.aeval zB D_all = z k
    rw [hφ_val D_all, mul_div_cancel_left₀ _ hD_all_zB]
  -- Step 6: Minimal polynomial μ of α₀ over F and its cleared-denominator form M_poly
  let μ : Polynomial F := minpoly F α₀
  have hμ_aeval : Polynomial.aeval α₀ μ = 0 := minpoly.aeval F α₀
  have hμ_deriv_ne : Polynomial.aeval α₀ μ.derivative ≠ 0 := by
    intro h0
    have hdvd : μ ∣ μ.derivative := minpoly.dvd F α₀ h0
    have hdeg_pos : 0 < μ.natDegree := minpoly.natDegree_pos hα₀_int
    have hderiv_ne : μ.derivative ≠ 0 := by
      intro hd0
      have hconst := Polynomial.eq_C_of_derivative_eq_zero hd0
      rw [hconst, Polynomial.natDegree_C] at hdeg_pos
      exact lt_irrefl 0 hdeg_pos
    have hle : μ.natDegree ≤ μ.derivative.natDegree := Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
    have hlt : μ.derivative.natDegree < μ.natDegree :=
      lt_of_le_of_lt (Polynomial.natDegree_derivative_le μ) (Nat.sub_lt hdeg_pos Nat.one_pos)
    omega
  obtain ⟨dμ, M_poly, hdμ_φ, hM_poly⟩ := hclear μ
  -- Step 7: For each p ∈ P, polynomial identity C Hp * substCleared = M_poly * Qp
  have hP_ident : ∀ p : P,
      ∃ (Hp : MvPolynomial B ℚ) (Qp : Polynomial (MvPolynomial B ℚ)),
        MvPolynomial.aeval zB Hp ≠ 0 ∧
        Polynomial.C Hp * substCleared D_all Rs p.1 = M_poly * Qp := by
    intro p
    let pc : Polynomial (MvPolynomial B ℚ) := substCleared D_all Rs p.1
    have hpc_eval : Polynomial.aeval α₀ (pc.map φ.toRingHom) = 0 := by
      have hmap : Polynomial.aeval α₀ (pc.map φ.toRingHom) =
          (pc.map (MvPolynomial.aeval zB).toRingHom).eval α₀ := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map, hφ_ring]
      rw [hmap, eval_map_substCleared D_all Rs p.1 (MvPolynomial.aeval zB) hD_all_zB α₀]
      have harg : (fun k => ((Rs k).map (MvPolynomial.aeval zB).toRingHom).eval α₀ /
          MvPolynomial.aeval zB D_all) = z := funext hRs_eval
      rw [harg, hP p.1 p.2, mul_zero]
    obtain ⟨qp, hqp⟩ := minpoly.dvd F α₀ hpc_eval
    obtain ⟨dp, Qp, hdp_φ, hQp⟩ := hclear qp
    refine ⟨dμ * dp, Qp, ?_, ?_⟩
    · rw [← hφ_val (dμ * dp), map_mul]
      exact fun h0 => (mul_ne_zero hdμ_φ hdp_φ) (Subtype.ext h0)
    · apply Polynomial.map_injective φ.toRingHom hφ_inj
      have hlhs : (Polynomial.C (dμ * dp) * substCleared D_all Rs p.1).map φ.toRingHom =
          Polynomial.C (φ dμ) * (Polynomial.C (φ dp) * pc.map φ.toRingHom) := by
        simp only [Polynomial.map_mul, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_mul, pc]
        ring
      rw [hlhs, hqp, Polynomial.map_mul, ← hM_poly, ← hQp]
      change Polynomial.C (φ dμ) * (Polynomial.C (φ dp) * (μ * qp)) =
        (Polynomial.C (φ dμ) * μ) * (Polynomial.C (φ dp) * qp)
      ring
  choose Hp Qp hHp_zB hHp_id using hP_ident
  -- Step 8: 1D IVT + continuity + rational approximation
  let g : (B → ℝ) → ℝ → ℝ := fun t x =>
    (M_poly.map (MvPolynomial.aeval t).toRingHom).eval x
  have hM_zB : M_poly.map (MvPolynomial.aeval zB).toRingHom =
      Polynomial.C (MvPolynomial.aeval zB dμ) * μ.map (algebraMap F ℝ) := by
    rw [← hφ_ring, ← Polynomial.map_map, ← hM_poly, Polynomial.map_mul, Polynomial.map_C]
    congr 1
    exact congrArg Polynomial.C (hφ_val dμ)
  have hg_zero : g zB α₀ = 0 := by
    change (M_poly.map (MvPolynomial.aeval zB).toRingHom).eval α₀ = 0
    rw [hM_zB, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, ← Polynomial.aeval_def,
      hμ_aeval, mul_zero]
  have hg_deriv_ne : (M_poly.map (MvPolynomial.aeval zB).toRingHom).derivative.eval α₀ ≠ 0 := by
    rw [hM_zB, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    have hdμ_zB : MvPolynomial.aeval zB dμ ≠ 0 := by
      rw [← hφ_val dμ]
      exact fun h0 => hdμ_φ (Subtype.ext h0)
    exact mul_ne_zero hdμ_zB hμ_deriv_ne
  have hg_hasDeriv : HasDerivAt (g zB)
      ((M_poly.map (MvPolynomial.aeval zB).toRingHom).derivative.eval α₀) α₀ :=
    Polynomial.hasDerivAt _ α₀
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sign⟩ :=
    exists_sign_change_of_hasDerivAt_ne_zero hg_zero hg_hasDeriv hg_deriv_ne
  let Φ : ι → (B → ℝ) × ℝ → ℝ := fun k p =>
    ((Rs k).map (MvPolynomial.aeval p.1).toRingHom).eval p.2 / MvPolynomial.aeval p.1 D_all
  have hΦ_ev : ∀ᶠ p : (B → ℝ) × ℝ in nhds (zB, α₀), ∀ k : ι, |Φ k p - z k| < ε := by
    refine Filter.eventually_all.mpr fun k => ?_
    have hcont : ContinuousAt (Φ k) (zB, α₀) :=
      ((continuous_poly_mvEval (Rs k)).continuousAt).div
        (((continuous_mvPolynomial_aeval D_all).comp continuous_fst).continuousAt) hD_all_zB
    have hmem : {y : ℝ | |y - z k| < ε} ∈ nhds (Φ k (zB, α₀)) := by
      have hval : Φ k (zB, α₀) = z k := hRs_eval k
      rw [hval]
      simpa [Real.dist_eq, Metric.ball] using Metric.ball_mem_nhds (z k) hε
    exact hcont.eventually hmem
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hΦ_ev
  let δ : ℝ := min (δ₀ / 2) (r₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hr₀_pos)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  have hδ_lt_r₀ : δ < r₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀_pos)
  have hsign_zB : g zB (α₀ - δ) * g zB (α₀ + δ) < 0 := hδ₀_sign δ hδ_pos hδ_lt_δ₀
  have ht_ev1 : ∀ᶠ t : B → ℝ in nhds zB, dist t zB < r₀ :=
    Metric.ball_mem_nhds zB hr₀_pos
  have ht_ev2 : ∀ᶠ t : B → ℝ in nhds zB, MvPolynomial.aeval t D_all ≠ 0 :=
    (continuous_mvPolynomial_aeval D_all).continuousAt.eventually_ne hD_all_zB
  have ht_ev3 : ∀ᶠ t : B → ℝ in nhds zB, ∀ p : P, MvPolynomial.aeval t (Hp p) ≠ 0 :=
    Filter.eventually_all.mpr fun p =>
      (continuous_mvPolynomial_aeval (Hp p)).continuousAt.eventually_ne (hHp_zB p)
  have ht_ev4 : ∀ᶠ t : B → ℝ in nhds zB, g t (α₀ - δ) * g t (α₀ + δ) < 0 := by
    have hcg1 : Continuous (fun t : B → ℝ => g t (α₀ - δ)) :=
      (continuous_poly_mvEval M_poly).comp (continuous_id.prodMk continuous_const)
    have hcg2 : Continuous (fun t : B → ℝ => g t (α₀ + δ)) :=
      (continuous_poly_mvEval M_poly).comp (continuous_id.prodMk continuous_const)
    exact (hcg1.mul hcg2).continuousAt.eventually (Iio_mem_nhds hsign_zB)
  have ht_ev : ∀ᶠ t : B → ℝ in nhds zB,
      dist t zB < r₀ ∧ MvPolynomial.aeval t D_all ≠ 0 ∧
      (∀ p : P, MvPolynomial.aeval t (Hp p) ≠ 0) ∧
      g t (α₀ - δ) * g t (α₀ + δ) < 0 := by
    filter_upwards [ht_ev1, ht_ev2, ht_ev3, ht_ev4] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp ht_ev
  have hrat : ∀ b : B, ∃ q : ℚ, |(q : ℝ) - zB b| < η / 2 := by
    intro b
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show zB b - η / 2 < zB b + η / 2 by linarith)
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hrat
  let t : B → ℝ := fun b => (q b : ℝ)
  have ht_dist : dist t zB < η := by
    rw [dist_pi_lt_iff hη_pos]
    intro b
    rw [Real.dist_eq]
    exact lt_trans (hq b) (half_lt_self hη_pos)
  obtain ⟨ht_r₀, ht_D, ht_Hp, ht_sign⟩ := hη ht_dist
  obtain ⟨α', hα'_Icc, hα'_root⟩ :=
    exists_root_Icc_of_mul_neg hδ_pos (Polynomial.continuous _) ht_sign
  -- Show α' ∈ algebraicClosure ℚ ℝ
  have hcomp_rat : (algebraMap ℚ ℝ).comp (MvPolynomial.aeval (R := ℚ) q).toRingHom =
      (MvPolynomial.aeval (R := ℚ) t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro b; simp [t]
  have hα'_alg : α' ∈ algebraicClosure ℚ ℝ := by
    let M_rat : Polynomial ℚ := M_poly.map (MvPolynomial.aeval (R := ℚ) q).toRingHom
    have hM_rat_map : M_rat.map (algebraMap ℚ ℝ) = M_poly.map (MvPolynomial.aeval t).toRingHom := by
      simp only [M_rat, Polynomial.map_map, hcomp_rat]
    have hM_rat_aeval : Polynomial.aeval α' M_rat = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hM_rat_map]
      exact hα'_root
    have hM_rat_ne : M_rat ≠ 0 := by
      intro h0
      have hg0 : g t (α₀ - δ) = 0 := by
        change (M_poly.map (MvPolynomial.aeval t).toRingHom).eval (α₀ - δ) = 0
        rw [← hM_rat_map, h0, Polynomial.map_zero, Polynomial.eval_zero]
      rw [hg0, zero_mul] at ht_sign
      exact lt_irrefl 0 ht_sign
    have hisAlg : IsAlgebraic ℚ α' := ⟨M_rat, hM_rat_ne, hM_rat_aeval⟩
    exact hisAlg.isIntegral
  -- Define z' and check all three properties
  let z' : ι → ℝ := fun k => Φ k (t, α')
  refine ⟨z', ?_, ?_, ?_⟩
  · intro k
    change ((Rs k).map (MvPolynomial.aeval t).toRingHom).eval α' / MvPolynomial.aeval t D_all ∈
      algebraicClosure ℚ ℝ
    have hnum : ((Rs k).map (MvPolynomial.aeval t).toRingHom).eval α' =
        Polynomial.aeval α' ((Rs k).map (MvPolynomial.aeval (R := ℚ) q).toRingHom) := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map, hcomp_rat]
    have hden : MvPolynomial.aeval t D_all = algebraMap ℚ ℝ (MvPolynomial.aeval (R := ℚ) q D_all) := by
      exact (RingHom.congr_fun hcomp_rat D_all).symm
    rw [hnum, hden]
    exact div_mem (aeval_mem_algebraicClosure hα'_alg _) (IntermediateField.algebraMap_mem _ _)
  · intro p hp
    let p' : P := ⟨p, hp⟩
    have hid := congrArg (fun poly : Polynomial (MvPolynomial B ℚ) =>
      (poly.map (MvPolynomial.aeval t).toRingHom).eval α') (hHp_id p')
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hid
    have hzero : ((substCleared D_all Rs p).map (MvPolynomial.aeval t).toRingHom).eval α' = 0 := by
      have hmul : MvPolynomial.aeval t (Hp p') *
          ((substCleared D_all Rs p).map (MvPolynomial.aeval t).toRingHom).eval α' = 0 := by
        change (MvPolynomial.aeval t).toRingHom (Hp p') *
          ((substCleared D_all Rs p'.1).map (MvPolynomial.aeval t).toRingHom).eval α' = 0
        rw [hid, hα'_root, zero_mul]
      exact (mul_eq_zero.mp hmul).resolve_left (ht_Hp p')
    rw [eval_map_substCleared D_all Rs p (MvPolynomial.aeval t) ht_D α'] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ ht_D)
  · intro k
    have hdist_pair : dist (t, α') (zB, α₀) < r₀ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨ht_r₀, ?_⟩
      rw [Real.dist_eq]
      have habs : |α' - α₀| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hα'_Icc.2], by linarith [hα'_Icc.1]⟩
      exact lt_of_le_of_lt habs hδ_lt_r₀
    exact hr₀ hdist_pair k

/-! ### Part 4: Matroid representation reduction -/

private lemma exists_col_det_ne_zero_of_linearIndepOn {n r : ℕ}
    (v : Fin n → Fin r → ℝ) (I : Finset (Fin n)) (hI : LinearIndepOn ℝ v (I : Set (Fin n))) :
    ∃ e : I → Fin r, Matrix.det (Matrix.of fun i k : I => v i.1 (e k)) ≠ 0 := by
  classical
  let col : Fin r → (I → ℝ) := fun j i => v i.1 j
  let S : Submodule ℝ (I → ℝ) := Submodule.span ℝ (Set.range col)
  have hS_top : S = ⊤ := by
    by_contra hne
    obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
    have hT_ne : T ≠ ⊥ := by
      intro hT
      apply hne
      rw [hT] at hST
      rw [← sup_bot_eq S, hST.sup_eq_top]
    obtain ⟨x, hxT, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
    have hx_coord : ∃ i₀ : I, x i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (funext h)
    obtain ⟨i₀, hi₀⟩ := hx_coord
    let proj : (I → ℝ) →ₗ[ℝ] T := T.projectionOnto S hST.symm
    let f : (I → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i₀).comp (T.subtype.comp proj)
    have hf_S : ∀ y ∈ S, f y = 0 := by
      intro y hy
      have h0 : proj y = 0 := Submodule.projectionOnto_apply_right hST.symm ⟨y, hy⟩
      simp [f, h0]
    have hf_x : f x = x i₀ := by
      have hx' : proj x = ⟨x, hxT⟩ := Submodule.projectionOnto_apply_left hST.symm ⟨x, hxT⟩
      simp [f, hx']
    let c : I → ℝ := fun i => f (Pi.single i 1)
    have hf_eq : ∀ u : I → ℝ, f u = ∑ i : I, c i * u i := by
      intro u
      have hu : u = ∑ i : I, u i • Pi.single i (1 : ℝ) := by
        ext k
        simp [Pi.single_apply]
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hsum : ∑ i ∈ I, (if h : i ∈ I then c ⟨i, h⟩ else 0) • v i = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h0 : f (col j) = 0 := hf_S (col j) (Submodule.subset_span ⟨j, rfl⟩)
      rw [hf_eq (col j)] at h0
      rw [← h0, ← Finset.sum_attach I]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2, col]
    have hc0 : ∀ i ∈ I, (if h : i ∈ I then c ⟨i, h⟩ else 0) = 0 :=
      (linearIndepOn_iff'.mp hI) I _ (by simp) hsum
    have hfx0 : f x = 0 := by
      rw [hf_eq x]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hci : c i = 0 := by simpa [i.2] using hc0 i.1 i.2
      simp [hci]
    rw [hf_x] at hfx0
    exact hi₀ hfx0
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ (Set.range col)
  have hb_top : Submodule.span ℝ b = ⊤ := hb_span.trans hS_top
  have : Finite b := Set.Finite.to_subtype ((Set.finite_range col).subset hb_sub)
  let _ : Fintype b := Fintype.ofFinite b
  let B : Module.Basis b ℝ (I → ℝ) :=
    Module.Basis.mk hb_li (by rw [Subtype.range_coe, hb_top])
  have hcard : Fintype.card I = Fintype.card b := by
    have h1 : Module.finrank ℝ (I → ℝ) = Fintype.card I := by simp
    have h2 : Module.finrank ℝ (I → ℝ) = Fintype.card b := Module.finrank_eq_card_basis B
    omega
  let eqv : I ≃ b := Fintype.equivOfCardEq hcard
  have hex : ∀ k : I, ∃ j : Fin r, col j = (eqv k).1 := fun k => hb_sub (eqv k).2
  choose e he using hex
  refine ⟨e, ?_⟩
  let B' : Module.Basis I ℝ (I → ℝ) := B.reindex eqv.symm
  have hB'_eq : ∀ k : I, B' k = fun i : I => v i.1 (e k) := by
    intro k
    simp only [B', Module.Basis.reindex_apply, Equiv.symm_symm, B, Module.Basis.coe_mk]
    exact (he k).symm
  have hmat_eq : (Pi.basisFun ℝ I).toMatrix B' = Matrix.of fun i k : I => v i.1 (e k) := by
    ext i k
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr, hB'_eq]
    rfl
  rw [← hmat_eq]
  exact Matrix.det_ne_zero_of_left_inverse (B'.toMatrix_mul_toMatrix_flip (Pi.basisFun ℝ I))

private lemma linearIndepOn_of_col_det_ne_zero {K : Type*} [Field K] {n r : ℕ}
    (v : Fin n → Fin r → K) (I : Finset (Fin n)) (e : I → Fin r)
    (hdet : Matrix.det (Matrix.of fun i k : I => v i.1 (e k)) ≠ 0) :
    LinearIndepOn K v (I : Set (Fin n)) := by
  classical
  have hrows : LinearIndependent K (fun i : I => fun k : I => v i.1 (e k)) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet
  rw [linearIndepOn_iff']
  intro t g ht hsum i hit
  have hsum_rows : ∑ a : I, (if a.1 ∈ t then g a.1 else 0) • (fun k : I => v a.1 (e k)) = 0 := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hproj := congrFun hsum (e k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hproj
    have htI : t ⊆ I := fun x hx => Finset.mem_coe.mp (ht hx)
    have hrewrite : (∑ a : I, (if a.1 ∈ t then g a.1 else 0) * v a.1 (e k)) =
        ∑ x ∈ t, g x * v x (e k) := by
      have hite : (∑ a : I, (if a.1 ∈ t then g a.1 else 0) * v a.1 (e k)) =
          ∑ a : I, if a.1 ∈ t then g a.1 * v a.1 (e k) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
      rw [hite, ← Finset.sum_filter]
      refine Finset.sum_bij (fun a _ => a.1) (fun a ha => (Finset.mem_filter.mp ha).2)
        (fun a₁ _ a₂ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, htI hx⟩, by simp [hx], rfl⟩)
        (fun a _ => rfl)
    rw [hrewrite]
    exact hproj
  have hall := Fintype.linearIndependent_iff.mp hrows _ hsum_rows ⟨i, Finset.mem_coe.mp (ht hit)⟩
  simpa [hit] using hall

end OMA.P513409

open OMA.P513409 in
theorem OMA.solution : type_of% @OMA.S_mo_513409.main := by
  intro n M hrep
  classical
  obtain ⟨r, v, hv⟩ := hrep
  let Dep := {I : Finset (Fin n) // (I : Set (Fin n)) ⊆ M.E ∧ ¬ M.Indep (I : Set (Fin n))}
  let Ind := {I : Finset (Fin n) // M.Indep (I : Set (Fin n))}
  have hind_witness : ∀ I : Ind, ∃ e : I.1 → Fin r,
      Matrix.det (Matrix.of fun i k : I.1 => v i.1 (e k)) ≠ 0 := by
    intro I
    exact exists_col_det_ne_zero_of_linearIndepOn v I.1 ((hv I.1).mp I.2).2
  choose eInd heInd using hind_witness
  have hdep_witness : ∀ d : Dep, ∃ (c : d.1 → ℝ) (i₀ : d.1),
      c i₀ ≠ 0 ∧ ∀ j : Fin r, ∑ i : d.1, c i * v i.1 j = 0 := by
    intro d
    have hnot : ¬ LinearIndepOn ℝ v (d.1 : Set (Fin n)) := fun h =>
      d.2.2 ((hv d.1).mpr ⟨d.2.1, h⟩)
    rw [linearIndepOn_iff'] at hnot
    push Not at hnot
    obtain ⟨t, g, ht, hsum, i₀, hi₀t, hgi₀⟩ := hnot
    have htI : t ⊆ d.1 := fun x hx => Finset.mem_coe.mp (ht hx)
    refine ⟨fun i => if i.1 ∈ t then g i.1 else 0, ⟨i₀, htI hi₀t⟩, by simpa [hi₀t] using hgi₀, ?_⟩
    intro j
    have hproj := congrFun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hproj
    have hite : (∑ a : d.1, (if a.1 ∈ t then g a.1 else 0) * v a.1 j) =
        ∑ a : d.1, if a.1 ∈ t then g a.1 * v a.1 j else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    rw [hite, ← Finset.sum_filter]
    have hbij : (∑ a ∈ Finset.univ.filter (fun a : d.1 => a.1 ∈ t), g a.1 * v a.1 j) =
        ∑ x ∈ t, g x * v x j :=
      Finset.sum_bij (fun a _ => a.1) (fun a ha => (Finset.mem_filter.mp ha).2)
        (fun a₁ _ a₂ _ h => Subtype.ext h) (fun x hx => ⟨⟨x, htI hx⟩, by simp [hx], rfl⟩)
        (fun a _ => rfl)
    rw [hbij]
    exact hproj
  choose cDep iDep hcDep_ne hcDep_sum using hdep_witness
  let ι := (Fin n × Fin r) ⊕ (Σ d : Dep, d.1)
  let z : ι → ℝ := fun u =>
    match u with
    | Sum.inl (i, j) => v i j
    | Sum.inr ⟨d, i⟩ => cDep d i
  let polyDep : Dep × Fin r → MvPolynomial ι ℚ := fun ⟨d, j⟩ =>
    ∑ i : d.1, MvPolynomial.X (Sum.inr ⟨d, i⟩) * MvPolynomial.X (Sum.inl (i.1, j))
  let P : Finset (MvPolynomial ι ℚ) := Finset.univ.image polyDep
  have hP : ∀ p ∈ P, MvPolynomial.aeval z p = 0 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨d, j⟩, _, rfl⟩
    simp only [polyDep, map_sum, map_mul, MvPolynomial.aeval_X, z]
    exact hcDep_sum d j
  let polyIndDet : Ind → MvPolynomial ι ℚ := fun I =>
    Matrix.det (Matrix.of fun i k : I.1 =>
      (MvPolynomial.X (Sum.inl (i.1, eInd I k)) : MvPolynomial ι ℚ))
  let polyDepNe : Dep → MvPolynomial ι ℚ := fun d =>
    MvPolynomial.X (Sum.inr ⟨d, iDep d⟩)
  let Q : Finset (MvPolynomial ι ℚ) :=
    (Finset.univ.image polyIndDet) ∪ (Finset.univ.image polyDepNe)
  have hQ : ∀ q ∈ Q, MvPolynomial.aeval z q ≠ 0 := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨I, _, rfl⟩
      simp only [polyIndDet]
      rw [AlgHom.map_det]
      have hm : (MvPolynomial.aeval z).mapMatrix (Matrix.of fun i k : I.1 =>
          (MvPolynomial.X (Sum.inl (i.1, eInd I k)) : MvPolynomial ι ℚ)) =
          Matrix.of fun i k : I.1 => v i.1 (eInd I k) := by
        ext i k
        simp [z]
      rw [hm]
      exact heInd I
    · rcases Finset.mem_image.mp h2 with ⟨d, _, rfl⟩
      simpa [polyDepNe, z] using hcDep_ne d
  have hQ_ev : ∀ᶠ z' : ι → ℝ in nhds z, ∀ q : Q, MvPolynomial.aeval z' q.1 ≠ 0 :=
    Filter.eventually_all.mpr fun q =>
      (continuous_mvPolynomial_aeval q.1).continuousAt.eventually_ne (hQ q.1 q.2)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hQ_ev
  obtain ⟨z', hz'_alg, hz'_P, hz'_close⟩ := real_algebraic_specialization z P hP ε hε_pos
  have hz'_Q : ∀ q ∈ Q, MvPolynomial.aeval z' q ≠ 0 := by
    intro q hq
    have hdist : dist z' z < ε := by
      rw [dist_pi_lt_iff hε_pos]
      intro k
      rw [Real.dist_eq]
      exact hz'_close k
    exact hε hdist ⟨q, hq⟩
  let K := algebraicClosure ℚ ℝ
  let v' : Fin n → Fin r → K := fun i j => ⟨z' (Sum.inl (i, j)), hz'_alg (Sum.inl (i, j))⟩
  refine ⟨r, v', fun I => ?_⟩
  let Ifin : Finset (Fin n) := I.toFinset
  have hIfin : (Ifin : Set (Fin n)) = I := Set.coe_toFinset I
  rw [← hIfin]
  constructor
  · intro hInd
    refine ⟨((hv Ifin).mp hInd).1, ?_⟩
    let I' : Ind := ⟨Ifin, hInd⟩
    have hdet_real :
        Matrix.det (Matrix.of fun i k : I'.1 => z' (Sum.inl (i.1, eInd I' k))) ≠ 0 := by
      have hmem : polyIndDet I' ∈ Q :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨I', Finset.mem_univ _, rfl⟩)
      have hne := hz'_Q _ hmem
      simp only [polyIndDet] at hne
      rw [AlgHom.map_det] at hne
      have hm : (MvPolynomial.aeval z').mapMatrix (Matrix.of fun i k : I'.1 =>
          (MvPolynomial.X (Sum.inl (i.1, eInd I' k)) : MvPolynomial ι ℚ)) =
          Matrix.of fun i k : I'.1 => z' (Sum.inl (i.1, eInd I' k)) := by
        ext i k
        simp
      rwa [hm] at hne
    have hdet_K :
        Matrix.det (Matrix.of fun i k : I'.1 => v' i.1 (eInd I' k)) ≠ 0 := by
      intro h0
      apply hdet_real
      have hmap := congrArg (algebraMap K ℝ) h0
      rw [RingHom.map_det, map_zero] at hmap
      have hm : (algebraMap K ℝ).mapMatrix (Matrix.of fun i k : I'.1 => v' i.1 (eInd I' k)) =
          Matrix.of fun i k : I'.1 => z' (Sum.inl (i.1, eInd I' k)) := by
        ext i k
        rfl
      rwa [hm] at hmap
    exact linearIndepOn_of_col_det_ne_zero v' Ifin (eInd I') hdet_K
  · rintro ⟨hsub, hli⟩
    by_contra hnotInd
    let d : Dep := ⟨Ifin, hsub, hnotInd⟩
    let c' : d.1 → K := fun i => ⟨z' (Sum.inr ⟨d, i⟩), hz'_alg (Sum.inr ⟨d, i⟩)⟩
    have hc'_ne : c' (iDep d) ≠ 0 := by
      intro h0
      have hmem : polyDepNe d ∈ Q :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩)
      have hne := hz'_Q _ hmem
      have hval : z' (Sum.inr ⟨d, iDep d⟩) = 0 := congrArg Subtype.val h0
      exact hne (by simpa [polyDepNe] using hval)
    have hc'_sum : ∑ i ∈ Ifin, (if h : i ∈ Ifin then c' ⟨i, h⟩ else 0) • v' i = 0 := by
      ext j
      have hmem : polyDep (d, j) ∈ P := Finset.mem_image.mpr ⟨(d, j), Finset.mem_univ _, rfl⟩
      have hp0 := hz'_P _ hmem
      simp only [polyDep, map_sum, map_mul, MvPolynomial.aeval_X] at hp0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ZeroMemClass.coe_zero]
      push_cast
      rw [← hp0, ← Finset.sum_attach Ifin]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2, c', v', d]
    have hall := (linearIndepOn_iff'.mp hli) Ifin _ (by simp) hc'_sum (iDep d).1 (iDep d).2
    simp at hall
    exact hc'_ne hall
