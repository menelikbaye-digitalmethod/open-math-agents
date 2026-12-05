import OMAStatements.S_mo_394126

/-!
Baire category gives a common polynomial estimate on a fixed-support test space.
A smooth partition of unity by integer translates then localizes the Schwartz estimate.
-/

open Filter Function Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions NNReal Topology Uniformity

namespace OMA.S_mo_394126

private abbrev Test := 𝓓((⊤ : Opens ℝ), ℝ)
private abbrev ComplexDistribution := 𝓓'((⊤ : Opens ℝ), ℂ)

private def weight (k : ℤ) : ℝ := 1 + |(k : ℝ)|

private theorem weight_pos (k : ℤ) : 0 < weight k := by unfold weight; positivity

private theorem one_le_weight (k : ℤ) : 1 ≤ weight k := le_add_of_nonneg_right (abs_nonneg _)

private noncomputable def translate (K : Compacts ℝ) (a : ℝ) : 𝓓_{K}(ℝ, ℝ) →L[ℝ] Test := by
  let L := K.map (fun x : ℝ ↦ x + a) (continuous_id.add continuous_const)
  refine (TestFunction.ofSupportedInCLM ℝ (Ω := (⊤ : Opens ℝ)) (K := L) (subset_univ _)).comp
    (ContDiffMapSupportedIn.mkCLM ℝ (fun g x ↦ g (x - a)) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun g ↦ g.contDiff.comp (contDiff_id.sub contDiff_const)) ?_ ?_)
  · intro g x hx
    apply g.zero_on_compl
    intro h
    exact hx ⟨x - a, h, sub_add_cancel _ _⟩
  · intro j _
    refine ⟨{j}, 1, zero_le_one, ?_⟩
    intro g x _
    rw [Finset.sup_singleton, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_comp_sub_const, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ

private theorem translate_apply (K : Compacts ℝ) (a : ℝ) (g : 𝓓_{K}(ℝ, ℝ)) (x : ℝ) :
    translate K a g x = g (x - a) := rfl

private theorem support_bound (φ : Test) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ tsupport φ, |x| ≤ R := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn continuous_id.continuousOn
  exact ⟨max 0 R, le_max_left _ _, fun x hx ↦ (hR x hx).trans (le_max_right _ _)⟩

private theorem abs_iteratedDeriv_le_supSeminorm {K : Compacts ℝ} (g : 𝓓_{K}(ℝ, ℝ))
    {x : ℝ} {j N : ℕ} (hj : j ≤ N) :
    |iteratedDeriv j g x| ≤ ContDiffMapSupportedIn.supSeminorm ℝ ℝ ℝ ⊤ K N g := by
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
    (Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr hj))

private theorem tempered_implies_growth (f : ComplexDistribution) :
    IsTempered f → HasTemperedTranslateSequences f := by
  rintro ⟨C, N, hf⟩ φ
  obtain ⟨R, hR, hsupport⟩ := support_bound φ
  let K : Compacts ℝ := ⟨tsupport φ, φ.hasCompactSupport⟩
  let g : 𝓓_{K}(ℝ, ℝ) := .of_support_subset φ.contDiff subset_closure
  let B := ContDiffMapSupportedIn.supSeminorm ℝ ℝ ℝ ⊤ K N g
  have hB : 0 ≤ B := apply_nonneg _ _
  refine ⟨max C 0 * ((1 + R) ^ N * B), N, ?_⟩
  intro k ψ hψ
  have heq : (ψ : ℝ → ℝ) = fun x ↦ φ (x - (k : ℝ)) := funext hψ
  let M := (1 + R) ^ N * B * weight k ^ N
  have hM : 0 ≤ M := mul_nonneg (by positivity) (pow_pos (weight_pos k) N).le
  change ‖f ψ‖ ≤ max C 0 * ((1 + R) ^ N * B) * weight k ^ N
  refine (hf ψ M (fun x i j hi hj ↦ ?_)).trans ?_
  · rw [heq, iteratedDeriv_comp_sub_const]
    let y := x - (k : ℝ)
    have hderiv : |iteratedDeriv j φ y| ≤ B := abs_iteratedDeriv_le_supSeminorm g hj
    by_cases hy : y ∈ tsupport φ
    · have hxy : x = y + (k : ℝ) := by dsimp [y]; ring
      have hx : |x| ≤ (1 + R) * weight k := by
        rw [hxy]
        refine (abs_add_le ..).trans ?_
        have := hsupport y hy
        unfold weight
        nlinarith [mul_nonneg hR (abs_nonneg (k : ℝ))]
      have hbase : 1 ≤ (1 + R) * weight k :=
        one_le_mul_of_one_le_of_one_le (by linarith) (one_le_weight k)
      calc
        |x| ^ i * |iteratedDeriv j φ y| ≤ ((1 + R) * weight k) ^ N * B :=
          mul_le_mul ((pow_le_pow_left₀ (abs_nonneg x) hx i).trans (pow_le_pow_right₀ hbase hi))
            hderiv (abs_nonneg _) (by positivity)
        _ = (1 + R) ^ N * B * weight k ^ N := by rw [mul_pow]; ring
    · have hz : iteratedFDeriv ℝ j φ y = 0 := by
        by_contra hn
        exact hy (support_iteratedFDeriv_subset j hn)
      have hz' : iteratedDeriv j φ y = 0 := by
        rw [iteratedDeriv_eq_equiv_comp, Function.comp_apply, hz, map_zero]
      change |x| ^ i * |iteratedDeriv j φ y| ≤ M
      simpa only [hz', abs_zero, mul_zero] using hM
  · dsimp [M]
    calc
      C * ((1 + R) ^ N * B * weight k ^ N) ≤ max C 0 * ((1 + R) ^ N * B * weight k ^ N) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hM
      _ = _ := by ring

/-- Uniform convergence of every derivative gives completeness on a fixed compact support. -/
private theorem baireSpace_supported (K : Compacts ℝ) : BaireSpace 𝓓_{K}(ℝ, ℝ) := by
  let D : 𝓓_{K}(ℝ, ℝ) →L[ℝ] (Π j : ℕ, ℝ →ᵇ (ℝ [×j]→L[ℝ] ℝ)) :=
    ContinuousLinearMap.pi (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤)
  have hD : IsUniformInducing D :=
    (ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℝ).isUniformInducing
  have : (𝓤 𝓓_{K}(ℝ, ℝ)).IsCountablyGenerated := by
    rw [← hD.comap_uniformity]
    infer_instance
  have : CompleteSpace 𝓓_{K}(ℝ, ℝ) := by
    refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hDu : CauchySeq (D ∘ u) := hD.uniformContinuous.comp_cauchySeq hu
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hDu
    let e (j : ℕ) := (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) ℝ).symm
    let v (j : ℕ) : ℝ →ᵇ ℝ := (g j).comp (e j) (e j).lipschitz
    have hv (j : ℕ) : TendstoUniformly (fun n ↦ iteratedDeriv j (u n)) (v j) atTop := by
      have hj := (tendsto_pi_nhds.mp hg) j
      have h := (BoundedContinuousFunction.continuous_comp (e j).lipschitz).continuousAt.tendsto.comp hj
      apply (tendstoUniformly_congr (p := atTop) ?_).mp
        (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h)
      refine Eventually.of_forall fun n ↦ ?_
      funext x
      change e j (D (u n) j x) = iteratedDeriv j (u n) x
      rw [show ⇑(D (u n) j) = iteratedFDeriv ℝ j (u n) from
        ContDiffMapSupportedIn.structureMapCLM_top_apply ℝ (u n)]
      rfl
    have hd (j : ℕ) (x : ℝ) : HasDerivAt (v j) (v (j + 1) x) x := by
      refine hasDerivAt_of_tendstoUniformly (hv (j + 1)) (Eventually.of_forall fun n y ↦ ?_)
        (hv j).tendsto_at x
      rw [iteratedDeriv_succ]
      have hj := (u n).contDiff.differentiable_iteratedDeriv j
        (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j)
      exact hj.differentiableAt.hasDerivAt
    have hiter (j : ℕ) : iteratedDeriv j (v 0) = v j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [iteratedDeriv_succ, ih]
        exact funext fun x ↦ (hd j x).deriv
    have hsmooth : ContDiff ℝ ∞ (v 0) := by
      refine contDiff_of_differentiable_iteratedDeriv fun j _ ↦ ?_
      rw [hiter]
      exact fun x ↦ (hd j x).differentiableAt
    have hzero : EqOn (v 0) 0 (K : Set ℝ)ᶜ := by
      intro x hx
      have h := (hv 0).tendsto_at x
      simp only [iteratedDeriv_zero] at h
      exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n ↦ ((u n).zero_on_compl hx).symm)
    let ψ : 𝓓_{K}(ℝ, ℝ) := ⟨v 0, hsmooth, hzero⟩
    refine ⟨ψ, hD.isInducing.tendsto_nhds_iff.mpr ?_⟩
    have hψ : D ψ = g := by
      funext j
      ext x : 1
      apply (e j).injective
      change e j (D ψ j x) = v j x
      rw [show ⇑(D ψ j) = iteratedFDeriv ℝ j ψ from
        ContDiffMapSupportedIn.structureMapCLM_top_apply ℝ ψ]
      exact congrFun (hiter j) x
    rw [hψ]
    exact hg
  infer_instance

/-- Baire category gives one exponent and a continuous seminorm for the whole family. -/
private theorem uniform_polynomial_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [BaireSpace E]
    (T : ℤ → E →L[ℝ] ℂ)
    (hT : ∀ x, ∃ (C : ℝ) (d : ℕ), ∀ k, ‖T k x‖ ≤ C * weight k ^ d) :
    ∃ (d : ℕ) (p : Seminorm ℝ E), Continuous p ∧ ∀ x k, ‖T k x‖ ≤ p x * weight k ^ d := by
  let A (b : ℕ × ℕ) : Set E := { x | ∀ k : ℤ, ‖T k x‖ ≤ (b.2 : ℝ) * weight k ^ b.1 }
  have hclosed (b : ℕ × ℕ) : IsClosed (A b) := by
    have h : IsClosed (⋂ k : ℤ, { x : E | ‖T k x‖ ≤ (b.2 : ℝ) * weight k ^ b.1 }) :=
      isClosed_iInter fun k ↦ isClosed_le (T k).continuous.norm continuous_const
    convert h using 1
    ext x
    simp [A]
  have hcover : ⋃ b, A b = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨C, d, h⟩ := hT x
    obtain ⟨m, hm⟩ := exists_nat_ge C
    exact mem_iUnion.mpr ⟨(d, m), fun k ↦ (h k).trans
      (mul_le_mul_of_nonneg_right hm ((pow_pos (weight_pos k) d).le))⟩
  obtain ⟨⟨d, m⟩, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hneigh : ∀ᶠ x in 𝓝 (0 : E), a + x ∈ interior (A (d, m)) := by
    have hcont : Tendsto (fun x : E ↦ a + x) (𝓝 0) (𝓝 a) := by
      have hc : Continuous (fun x : E ↦ a + x) := continuous_const.add continuous_id
      simpa only [add_zero] using (hc.continuousAt (x := 0)).tendsto
    exact hcont.eventually (isOpen_interior.mem_nhds ha)
  let q (k : ℤ) : Seminorm ℝ E :=
    let c : ℝ≥0 := ⟨(weight k ^ d)⁻¹, inv_nonneg.mpr (pow_pos (weight_pos k) d).le⟩
    c • (normSeminorm ℝ ℂ).comp (T k).toLinearMap
  have hq (k : ℤ) (x : E) : q k x = ‖T k x‖ / weight k ^ d := by
    change (weight k ^ d)⁻¹ * ‖T k x‖ = _
    rw [div_eq_mul_inv, mul_comm]
  let R : ℝ := 2 * (m : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hloc : ∀ᶠ x in 𝓝 (0 : E), ∀ k, q k x ≤ R := by
    filter_upwards [hneigh] with x hx k
    rw [hq, div_le_iff₀ (pow_pos (weight_pos k) d)]
    have hax := (interior_subset hx : a + x ∈ A (d, m)) k
    have hak := (interior_subset ha : a ∈ A (d, m)) k
    have hsub : T k x = T k (a + x) - T k a := by simp
    calc
      ‖T k x‖ ≤ ‖T k (a + x)‖ + ‖T k a‖ := hsub ▸ norm_sub_le _ _
      _ ≤ (m : ℝ) * weight k ^ d + (m : ℝ) * weight k ^ d := add_le_add hax hak
      _ ≤ R * weight k ^ d := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (pow_pos (weight_pos k) d).le
        dsimp [R]
        linarith
  have hbdd : BddAbove (range q) :=
    Seminorm.bddAbove_of_absorbent (absorbent_nhds_zero hloc)
      (fun x hx ↦ ⟨R, forall_mem_range.mpr hx⟩)
  refine ⟨d, ⨆ k, q k, Seminorm.continuous' (r := R) ?_, ?_⟩
  · rw [Seminorm.closedBall_iSup hbdd _ hR]
    filter_upwards [hloc] with x hx
    simpa only [mem_iInter, Seminorm.mem_closedBall_zero] using hx
  · intro x k
    rw [← div_le_iff₀ (pow_pos (weight_pos k) d), ← hq]
    exact (le_ciSup hbdd k) x

private def unitInterval : Compacts ℝ := ⟨Icc (-1) 1, isCompact_Icc⟩

/-- Integer translates of this cutoff telescope to a partition of unity. -/
private noncomputable def cutoff : 𝓓_{unitInterval}(ℝ, ℝ) :=
  ⟨fun x ↦ Real.smoothTransition (x + 1) - Real.smoothTransition x,
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
      Real.smoothTransition.contDiff,
    by
      intro x hx
      change x ∉ Icc (-1 : ℝ) 1 at hx
      change Real.smoothTransition (x + 1) - Real.smoothTransition x = 0
      rcases lt_or_ge x (-1) with h | h
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
      · have hx' : 1 < x := lt_of_not_ge fun h' ↦ hx ⟨h, h'⟩
        rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le hx'.le, sub_self]⟩

private noncomputable def localized (φ : Test) (k : ℤ) : 𝓓_{unitInterval}(ℝ, ℝ) :=
  ⟨fun y ↦ cutoff y * φ (y + k),
    cutoff.contDiff.mul (φ.contDiff.comp (contDiff_id.add contDiff_const)),
    fun y hy ↦ by
      have hz : cutoff y = 0 := cutoff.zero_on_compl hy
      change cutoff y * _ = 0
      rw [hz, zero_mul]⟩

private def windowIndex (m : ℕ) : ℕ ↪ ℤ :=
  ⟨fun n ↦ (m : ℤ) - (n : ℤ), by intro a b h; exact_mod_cast sub_right_inj.mp h⟩

private theorem reconstruct (m : ℕ) (φ : Test) (hm : ∀ x ∈ tsupport φ, |x| ≤ (m : ℝ)) :
    ∑ k ∈ (Finset.range (2 * m + 1)).map (windowIndex m),
      translate unitInterval (k : ℝ) (localized φ k) = φ := by
  rw [Finset.sum_map]
  ext x
  have hterm (n : ℕ) :
      translate unitInterval ((windowIndex m n : ℤ) : ℝ) (localized φ (windowIndex m n)) x =
        (Real.smoothTransition (x - (m : ℝ) + (↑(n + 1) : ℝ)) -
          Real.smoothTransition (x - (m : ℝ) + n)) * φ x := by
    rw [translate_apply]
    change (Real.smoothTransition (x - ((m : ℤ) - (n : ℤ) : ℤ) + 1) -
      Real.smoothTransition (x - ((m : ℤ) - (n : ℤ) : ℤ))) * φ (x - _ + _) = _
    have hnext : x - ((m : ℤ) - (n : ℤ) : ℤ) + 1 = x - (m : ℝ) + (↑(n + 1) : ℝ) := by
      push_cast
      ring
    have hprev : x - ((m : ℤ) - (n : ℤ) : ℤ) = x - (m : ℝ) + n := by
      push_cast
      ring
    rw [sub_add_cancel, hnext, hprev]
  simp only [sum_apply, hterm, ← Finset.sum_mul]
  rw [Finset.sum_range_sub (fun n : ℕ ↦ Real.smoothTransition (x - (m : ℝ) + n))]
  by_cases hx : x ∈ tsupport φ
  · have hx' := abs_le.mp (hm x hx)
    have he : x - (m : ℝ) + (↑(2 * m + 1) : ℝ) = x + m + 1 := by push_cast; ring
    rw [he, Real.smoothTransition.one_of_one_le (by linarith [hx'.1]), Nat.cast_zero,
      Real.smoothTransition.zero_of_nonpos (by linarith [hx'.2]), sub_zero, one_mul]
  · have hz : φ x = 0 := by
      by_contra hn
      exact hx (subset_tsupport _ hn)
    simp [hz]

/-- The weighted derivative bound gives inverse polynomial decay for the localized seminorms. -/
private theorem localized_seminorm_bound (p J : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (φ : Test) (M : ℝ), 0 ≤ M →
      (∀ (x : ℝ) (i j : ℕ), i ≤ p → j ≤ J → |x| ^ i * |iteratedDeriv j φ x| ≤ M) →
      ∀ (k : ℤ) (j : ℕ), j ≤ J → N[ℝ]_{unitInterval, j} (localized φ k) ≤
        B * M / weight k ^ p := by
  let A := ContDiffMapSupportedIn.supSeminorm ℝ ℝ ℝ ⊤ unitInterval J cutoff
  have hA : 0 ≤ A := apply_nonneg _ _
  refine ⟨(2 : ℝ) ^ J * A * (3 : ℝ) ^ p, by positivity, ?_⟩
  intro φ M hM hφ k j hj
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ
    (div_nonneg (by positivity) (pow_pos (weight_pos k) p).le) j _).2
  intro y hy
  have hy' : |y| ≤ 1 := abs_le.mpr hy
  have habs : |(k : ℝ)| ≤ |y + (k : ℝ)| + |y| := by
    have h : (k : ℝ) = y + (k : ℝ) + -y := by ring
    calc
      |(k : ℝ)| = |y + (k : ℝ) + -y| := congrArg abs h
      _ ≤ |y + (k : ℝ)| + |y| := by simpa only [abs_neg] using abs_add_le (y + (k : ℝ)) (-y)
  have hw : weight k ≤ (3 : ℝ) * max 1 |y + (k : ℝ)| := by
    unfold weight
    linarith [le_max_left 1 |y + (k : ℝ)|, le_max_right 1 |y + (k : ℝ)|]
  let U := (3 : ℝ) ^ p * M / weight k ^ p
  have hU : 0 ≤ U := div_nonneg (by positivity) (pow_pos (weight_pos k) p).le
  have hφU (r : ℕ) (hr : r ≤ J) : |iteratedDeriv r φ (y + k)| ≤ U := by
    change _ ≤ (3 : ℝ) ^ p * M / weight k ^ p
    rw [le_div_iff₀ (pow_pos (weight_pos k) p)]
    have hmax : max 1 |y + (k : ℝ)| ^ p * |iteratedDeriv r φ (y + k)| ≤ M := by
      rcases le_total 1 |y + (k : ℝ)| with h | h
      · rw [max_eq_right h]
        exact hφ (y + k) p r le_rfl hr
      · rw [max_eq_left h]
        simpa using hφ (y + k) 0 r (Nat.zero_le p) hr
    calc
      |iteratedDeriv r φ (y + k)| * weight k ^ p ≤
          ((3 : ℝ) * max 1 |y + (k : ℝ)|) ^ p * |iteratedDeriv r φ (y + k)| := by
        rw [mul_comm |iteratedDeriv r φ (y + k)|]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_pos k).le hw p) (abs_nonneg _)
      _ = (3 : ℝ) ^ p * (max 1 |y + (k : ℝ)| ^ p * |iteratedDeriv r φ (y + k)|) := by
        rw [mul_pow, mul_assoc]
      _ ≤ (3 : ℝ) ^ p * M := mul_le_mul_of_nonneg_left hmax (by positivity)
  have hcut (r : ℕ) (hr : r ≤ J) : |iteratedDeriv r cutoff y| ≤ A :=
    abs_iteratedDeriv_le_supSeminorm cutoff hr
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  change |iteratedDeriv j (fun z ↦ cutoff z * φ (z + k)) y| ≤ _
  have hc : ContDiff ℝ j (cutoff : ℝ → ℝ) := cutoff.contDiff.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
  have hs : ContDiff ℝ j (fun z : ℝ ↦ φ (z + k)) :=
    (φ.contDiff.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).comp
      (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_fun_mul hc.contDiffAt hs.contDiffAt]
  simp only [iteratedDeriv_comp_add_const]
  have hchoose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  calc
    |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i cutoff y *
        iteratedDeriv (j - i) φ (y + k)| ≤ ∑ i ∈ Finset.range (j + 1),
          |(j.choose i : ℝ) * iteratedDeriv i cutoff y * iteratedDeriv (j - i) φ (y + k)| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range (j + 1))
        (fun i ↦ (j.choose i : ℝ) * iteratedDeriv i cutoff y * iteratedDeriv (j - i) φ (y + k))
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (A * U) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j.choose i : ℝ)), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hcut i (hi'.trans hj)) (hφU _ ((Nat.sub_le j i).trans hj))
          (abs_nonneg _) hA) (by positivity)
    _ = (2 : ℝ) ^ j * (A * U) := by rw [← Finset.sum_mul, hchoose]
    _ ≤ (2 : ℝ) ^ J * (A * U) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hA hU)
    _ = _ := by dsimp [U]; ring

private theorem summable_weight_inv_sq : Summable (fun k : ℤ ↦ (weight k ^ 2)⁻¹) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
  have hn := (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).2 h
  have h' : (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) = fun n : ℕ ↦ (weight (n : ℤ) ^ 2)⁻¹ := by
    funext n
    simp [weight, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), add_comm]
  have hpos : Summable (fun n : ℕ ↦ (weight (n : ℤ) ^ 2)⁻¹) := h' ▸ hn
  refine ⟨hpos, ?_⟩
  simpa only [weight, Int.cast_neg, abs_neg] using hpos

private theorem growth_implies_tempered (f : ComplexDistribution)
    (hf : HasTemperedTranslateSequences f) : IsTempered f := by
  let T (k : ℤ) : 𝓓_{unitInterval}(ℝ, ℝ) →L[ℝ] ℂ :=
    (show Test →L[ℝ] ℂ from f).comp (translate unitInterval (k : ℝ))
  have : BaireSpace 𝓓_{unitInterval}(ℝ, ℝ) := baireSpace_supported unitInterval
  obtain ⟨d, q, hq, hT⟩ := uniform_polynomial_bound T (fun g ↦ by
    obtain ⟨C, d, h⟩ := hf (TestFunction.ofSupportedIn (subset_univ _) g)
    exact ⟨C, d, fun k ↦ h k (translate unitInterval (k : ℝ) g)
      (fun x ↦ translate_apply unitInterval (k : ℝ) g x)⟩)
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ unitInterval) q hq
  let J := s.sup id
  let p := d + 2
  obtain ⟨B, hB, hlocal⟩ := localized_seminorm_bound p J
  let S := ∑' k : ℤ, (weight k ^ 2)⁻¹
  refine ⟨(C : ℝ) * B * S, max p J, ?_⟩
  intro φ M hφ
  have hM : 0 ≤ M := (by positivity : 0 ≤ |(0 : ℝ)| ^ (0 : ℕ) * |iteratedDeriv 0 φ 0|).trans
    (hφ 0 0 0 (Nat.zero_le _) (Nat.zero_le _))
  have hterm (k : ℤ) : ‖f (translate unitInterval (k : ℝ) (localized φ k))‖ ≤
      (C : ℝ) * B * M * (weight k ^ 2)⁻¹ := by
    let g := localized φ k
    change ‖T k g‖ ≤ _
    have hb (j : ℕ) (hj : j ∈ s) : N[ℝ]_{unitInterval, j} g ≤ B * M / weight k ^ p :=
      hlocal φ M hM (fun x i j hi hj ↦ hφ x i j (hi.trans (le_max_left _ _))
        (hj.trans (le_max_right _ _))) k j (Finset.le_sup (f := id) hj)
    have hs := Seminorm.finset_sup_apply_le
      (div_nonneg (mul_nonneg hB hM) (pow_pos (weight_pos k) p).le) hb
    calc
      ‖T k g‖ ≤ q g * weight k ^ d := hT g k
      _ ≤ ((C : ℝ) * (B * M / weight k ^ p)) * weight k ^ d :=
        mul_le_mul_of_nonneg_right ((hC g).trans (mul_le_mul_of_nonneg_left hs C.coe_nonneg))
          ((pow_pos (weight_pos k) d).le)
      _ = _ := by
        dsimp [p]
        rw [pow_add]
        field_simp [(weight_pos k).ne']
  obtain ⟨R, _, hR⟩ := support_bound φ
  obtain ⟨m, hm⟩ := exists_nat_ge R
  let sφ := (Finset.range (2 * m + 1)).map (windowIndex m)
  have hsum : ∑ k ∈ sφ, translate unitInterval (k : ℝ) (localized φ k) = φ :=
    reconstruct m φ (fun x hx ↦ (hR x hx).trans hm)
  calc
    ‖f φ‖ = ‖∑ k ∈ sφ, f (translate unitInterval (k : ℝ) (localized φ k))‖ := by
      rw [← map_sum, hsum]
    _ ≤ ∑ k ∈ sφ, ‖f (translate unitInterval (k : ℝ) (localized φ k))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ sφ, ((C : ℝ) * B * M) * (weight k ^ 2)⁻¹ := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ((C : ℝ) * B * M) * ∑ k ∈ sφ, (weight k ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ ((C : ℝ) * B * M) * S := by
      apply mul_le_mul_of_nonneg_left (summable_weight_inv_sq.sum_le_tsum sφ
        (fun k _ ↦ inv_nonneg.mpr (pow_pos (weight_pos k) 2).le))
      positivity
    _ = ((C : ℝ) * B * S) * M := by ring

end OMA.S_mo_394126

open OMA.S_mo_394126 in
/-- Polynomial bounds on the integer translates of each test function characterize temperedness. -/
theorem OMA.solution : type_of% @OMA.S_mo_394126.main := by
  intro f
  exact ⟨tempered_implies_growth f, growth_implies_tempered f⟩
