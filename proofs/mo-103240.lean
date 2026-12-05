import OMAStatements.S_mo_103240

/-!
# Proof of mo-103240

We refute the statement using `H = ℓ²(ℕ)`, `N = ⊤ : VonNeumannAlgebra H` (`B(H)`), and the
`∗`-subalgebra `A` of operators `T` such that both `T` and `T†` map finitely supported sequences
`c₀₀` to `c₀₀`.
1. `A` contains all rank-1 matrix units `E_{i, j} = |e_i⟩⟨e_j|`, forcing `A' = ℂ·1` and hence
   `A'' = N`. Moreover `P_m T P_m ∈ A` converges ultraweakly to `T` for every `T : B(H)`, so `A`
   is ultraweakly dense in `N`.
2. Take `v ∈ ℓ²(ℕ)` with `v n = (2 : ℂ)⁻¹ ^ n ≠ 0` for all `n`, and `x = |v⟩⟨v| ∈ N⁺`.
3. Any `y ∈ A` satisfying `0 ≤ y ≤ x` vanishes on `v⊥` and maps `H` into `ℂ·v`; evaluating on
   `e₀ ∈ c₀₀` gives `y e₀ ∈ c₀₀ ∩ ℂ·v = {0}`, forcing `y = 0`.
4. Any increasing net `(x_j)` in `A⁺` converging ultraweakly to `x` satisfies `0 ≤ x_j ≤ x` for
   all `j`, hence `x_j = 0`, contradicting `⟪e₀, x_j e₀⟫ → ⟪e₀, x e₀⟫ = 1`.
-/

namespace OMA.Mo103240

open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

def hasFinSupp (f : H) : Prop := Set.Finite {n : ℕ | f n ≠ 0}

private lemma hasFinSupp_zero : hasFinSupp (0 : H) := by
  simp [hasFinSupp]

private lemma hasFinSupp_add {f g : H} (hf : hasFinSupp f) (hg : hasFinSupp g) :
    hasFinSupp (f + g) := by
  refine (hf.union hg).subset fun n hn => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hn (by simp [h.1, h.2])

private lemma hasFinSupp_neg {f : H} (hf : hasFinSupp f) : hasFinSupp (-f) := by
  simpa [hasFinSupp] using hf

private lemma hasFinSupp_smul (c : ℂ) {f : H} (hf : hasFinSupp f) : hasFinSupp (c • f) := by
  refine hf.subset fun n hn => ?_
  intro hf0
  exact hn (by simp [hf0])

private noncomputable def e (i : ℕ) : H := lp.single 2 i 1

private lemma e_apply (i n : ℕ) : (e i) n = if n = i then 1 else 0 := by
  simp [e, Pi.single_apply]

private lemma hasFinSupp_e (i : ℕ) : hasFinSupp (e i) := by
  refine (Set.finite_singleton i).subset fun n hn => ?_
  by_contra hni
  have hne : n ≠ i := fun h => hni (by simp [h])
  exact hn (by simp [e_apply, hne])

private lemma inner_e_left (i : ℕ) (f : H) : ⟪e i, f⟫_ℂ = f i := by
  simpa [e] using lp.inner_single_left (𝕜 := ℂ) i (1 : ℂ) f

private lemma inner_e_right (i : ℕ) (f : H) : ⟪f, e i⟫_ℂ = star (f i) := by
  simpa [e] using lp.inner_single_right (𝕜 := ℂ) i (1 : ℂ) f

private noncomputable def A : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T : H →L[ℂ] H |
    (∀ f, hasFinSupp f → hasFinSupp (T f)) ∧
    (∀ f, hasFinSupp f → hasFinSupp (ContinuousLinearMap.adjoint T f))}
  mul_mem' {S T} hS hT := by
    refine ⟨fun f hf => hS.1 _ (hT.1 f hf), fun f hf => ?_⟩
    change hasFinSupp ((ContinuousLinearMap.adjoint (S ∘L T)) f)
    rw [ContinuousLinearMap.adjoint_comp]
    exact hT.2 _ (hS.2 f hf)
  one_mem' := ⟨fun _ hf => hf, fun f hf => by
    change hasFinSupp ((ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ H)) f)
    simpa [ContinuousLinearMap.adjoint_id] using hf⟩
  add_mem' {S T} hS hT := by
    refine ⟨fun f hf => hasFinSupp_add (hS.1 f hf) (hT.1 f hf), fun f hf => ?_⟩
    rw [map_add]
    exact hasFinSupp_add (hS.2 f hf) (hT.2 f hf)
  zero_mem' := ⟨fun _ _ => hasFinSupp_zero, fun _ _ => by simp [hasFinSupp_zero]⟩
  algebraMap_mem' c := by
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · simpa [Algebra.smul_def] using hasFinSupp_smul c hf
    · have hadj : ContinuousLinearMap.adjoint (algebraMap ℂ (H →L[ℂ] H) c) =
          star c • (1 : H →L[ℂ] H) := by
        rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ]
        change starRingEnd ℂ c • ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ H) = _
        rw [ContinuousLinearMap.adjoint_id]
        rfl
      rw [hadj]
      simpa using hasFinSupp_smul (star c) hf
  star_mem' {T} hT := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ⟨hT.2, fun f hf => ?_⟩
    simpa [ContinuousLinearMap.adjoint_adjoint] using hT.1 f hf

private noncomputable def E (i j : ℕ) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ (e i) (e j)

private lemma E_apply (i j : ℕ) (f : H) : E i j f = (f j) • e i := by
  simp [E, InnerProductSpace.rankOne_apply, inner_e_left]

private lemma E_mem_A (i j : ℕ) : E i j ∈ A := by
  refine ⟨fun f _ => ?_, fun f _ => ?_⟩
  · rw [E_apply]
    exact hasFinSupp_smul _ (hasFinSupp_e i)
  · rw [E, InnerProductSpace.adjoint_rankOne]
    change hasFinSupp (E j i f)
    rw [E_apply]
    exact hasFinSupp_smul _ (hasFinSupp_e j)

private lemma A_bicommutant :
    Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H))) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun T => ?_
  intro S hS
  have hcomm : ∀ i j : ℕ, E i j * S = S * E i j :=
    fun i j => hS (E i j) (E_mem_A i j)
  have hS_eq : S = ((S (e 0)) 0) • (1 : H →L[ℂ] H) := by
    ext f k
    have h0k := congr_arg (fun L : H →L[ℂ] H => (L f) 0) (hcomm 0 k)
    change (E 0 k (S f)) 0 = (S (E 0 k f)) 0 at h0k
    rw [E_apply, E_apply] at h0k
    simpa [e_apply, FunLike.coe_smul, mul_comm] using h0k
  rw [hS_eq]
  simp [Algebra.smul_def, Algebra.commutes]

private noncomputable def proj (m : ℕ) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range m, E k k

private lemma proj_mem_A (m : ℕ) : proj m ∈ A :=
  sum_mem fun k _ => E_mem_A k k

private lemma proj_apply (m : ℕ) (f : H) (n : ℕ) :
    (proj m f) n = if n < m then f n else 0 := by
  simp only [proj, FunLike.coe_sum, lp.coeFn_sum, Finset.sum_apply, E_apply,
    lp.coeFn_smul, Pi.smul_apply, e_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hn : n < m
  · rw [if_pos hn, Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [Ne.symm hkn]
    · intro h; exact (h (Finset.mem_range.mpr hn)).elim
  · rw [if_neg hn, Finset.sum_eq_zero]
    intro k hk
    have hkn : n ≠ k := fun h => hn (h ▸ Finset.mem_range.mp hk)
    simp [hkn]

private lemma proj_norm_le (m : ℕ) (f : H) : ‖proj m f‖ ≤ ‖f‖ := by
  have hp : (0 : ℝ) < ((2 : ℝ≥0∞).toReal) := by simp
  have hsq1 : ‖proj m f‖ ^ ((2 : ℝ≥0∞).toReal) = ∑' n, ‖(proj m f) n‖ ^ ((2 : ℝ≥0∞).toReal) :=
    lp.norm_rpow_eq_tsum hp (proj m f)
  have hsq2 : ‖f‖ ^ ((2 : ℝ≥0∞).toReal) = ∑' n, ‖f n‖ ^ ((2 : ℝ≥0∞).toReal) :=
    lp.norm_rpow_eq_tsum hp f
  have hsum2 : Summable (fun n => ‖f n‖ ^ ((2 : ℝ≥0∞).toReal)) :=
    (lp.hasSum_norm hp f).summable
  have hle : ‖proj m f‖ ^ ((2 : ℝ≥0∞).toReal) ≤ ‖f‖ ^ ((2 : ℝ≥0∞).toReal) := by
    rw [hsq1, hsq2]
    refine Summable.tsum_le_tsum (fun n => ?_) ?_ hsum2
    · rw [proj_apply]
      split_ifs
      · exact le_rfl
      · simp
    · refine hsum2.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      rw [proj_apply]
      split_ifs
      · exact le_rfl
      · simp
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp hle

private lemma proj_opNorm_le (m : ℕ) : ‖proj m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    simpa using proj_norm_le m f

private lemma tsum_eq_sum_range_add_ite (K : ℕ) (g : ℕ → ℝ) (hg : Summable g) :
    ∑' k, g k = (∑ k ∈ Finset.range K, g k) + ∑' k, if k < K then 0 else g k := by
  have h1 : Summable (fun k => if k < K then g k else 0) :=
    summable_of_ne_finset_zero (s := Finset.range K) fun k hk => by
      simp [Finset.mem_range.not.mp hk]
  have h2 : Summable (fun k => if k < K then 0 else g k) := by
    have heq : (fun k => if k < K then 0 else g k) = fun k => g k - if k < K then g k else 0 := by
      ext k; split_ifs <;> ring
    rw [heq]
    exact hg.sub h1
  have hsum1 : ∑' k, (if k < K then g k else 0) = ∑ k ∈ Finset.range K, g k := by
    rw [tsum_eq_sum (s := Finset.range K)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      simp [Finset.mem_range.mp hk]
    · intro k hk
      simp [Finset.mem_range.not.mp hk]
  rw [← hsum1, ← h1.tsum_add h2]
  refine tsum_congr fun k => ?_
  split_ifs <;> ring

private lemma tendsto_proj (f : H) : Filter.Tendsto (fun m => proj m f) Filter.atTop (nhds f) := by
  have hp : (0 : ℝ) < ((2 : ℝ≥0∞).toReal) := by simp
  have hsum : HasSum (fun n => ‖f n‖ ^ ((2 : ℝ≥0∞).toReal)) (‖f‖ ^ ((2 : ℝ≥0∞).toReal)) :=
    lp.hasSum_norm hp f
  have htail : Filter.Tendsto (fun m => ‖f‖ ^ ((2 : ℝ≥0∞).toReal) -
      ∑ n ∈ Finset.range m, ‖f n‖ ^ ((2 : ℝ≥0∞).toReal)) Filter.atTop (nhds 0) := by
    simpa [sub_self] using
      (tendsto_const_nhds (x := ‖f‖ ^ ((2 : ℝ≥0∞).toReal))).sub hsum.tendsto_sum_nat
  have hnorm_sq : ∀ m, ‖f - proj m f‖ ^ ((2 : ℝ≥0∞).toReal) =
      ‖f‖ ^ ((2 : ℝ≥0∞).toReal) - ∑ n ∈ Finset.range m, ‖f n‖ ^ ((2 : ℝ≥0∞).toReal) := fun m => by
    have h1 : ‖f - proj m f‖ ^ ((2 : ℝ≥0∞).toReal) =
        ∑' n, ‖(f - proj m f) n‖ ^ ((2 : ℝ≥0∞).toReal) := lp.norm_rpow_eq_tsum hp _
    have hsplit := tsum_eq_sum_range_add_ite m (fun n => ‖f n‖ ^ ((2 : ℝ≥0∞).toReal)) hsum.summable
    have hite : ∑' n, ‖(f - proj m f) n‖ ^ ((2 : ℝ≥0∞).toReal) =
        ∑' n, (if n < m then (0 : ℝ) else ‖f n‖ ^ ((2 : ℝ≥0∞).toReal)) := by
      refine tsum_congr fun n => ?_
      simp only [lp.coeFn_sub, Pi.sub_apply, proj_apply]
      split_ifs with hn
      · simp
      · simp
    rw [h1, hite]
    linarith [hsum.tsum_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε ^ ((2 : ℝ≥0∞).toReal) := Real.rpow_pos_of_pos hε _
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htail _ hε2
  refine ⟨M, fun m hm => ?_⟩
  rw [dist_comm, dist_eq_norm, ← Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp]
  have hlt := hM m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [← hnorm_sq m]; positivity)] at hlt
  rwa [hnorm_sq m]

private lemma hasFinSupp_proj (m : ℕ) (g : H) : hasFinSupp (proj m g) := by
  refine (Finset.finite_toSet (Finset.range m)).subset fun n hn => ?_
  by_contra hnm
  exact hn (by simp [proj_apply, Finset.mem_range.not.mp hnm])

private lemma proj_adjoint (m : ℕ) : ContinuousLinearMap.adjoint (proj m) = proj m := by
  simp [proj, map_sum, E]

private lemma A_ultraweak_dense (T : H →L[ℂ] H) :
    let uw : TopologicalSpace (H →L[ℂ] H) :=
      ⨅ p : { uv : (ℕ → H) × (ℕ → H) // Summable (fun k => ‖uv.1 k‖ * ‖uv.2 k‖) },
        TopologicalSpace.induced (fun S : H →L[ℂ] H => ∑' k, ⟪p.1.1 k, S (p.1.2 k)⟫_ℂ)
          inferInstance
    T ∈ @closure (H →L[ℂ] H) uw (A : Set (H →L[ℂ] H)) := by
  intro uw
  let Tm : ℕ → H →L[ℂ] H := fun m => proj m ∘L T ∘L proj m
  have hTm_mem : ∀ m, Tm m ∈ (A : Set (H →L[ℂ] H)) := fun m => by
    change proj m ∘L T ∘L proj m ∈ A
    refine ⟨fun f _ => hasFinSupp_proj m _, fun f _ => ?_⟩
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, proj_adjoint]
    exact hasFinSupp_proj m _
  refine @mem_closure_of_tendsto (H →L[ℂ] H) uw ℕ T (A : Set (H →L[ℂ] H))
    Tm Filter.atTop Filter.atTop_neBot ?_ (Filter.Eventually.of_forall hTm_mem)
  rw [@nhds_iInf _ _, Filter.tendsto_iInf]
  intro ⟨⟨u, v⟩, huv⟩
  rw [@nhds_induced _ _ _ _, Filter.tendsto_comap_iff]
  have hterm : ∀ k, Filter.Tendsto (fun m => ⟪u k, Tm m (v k)⟫_ℂ) Filter.atTop
      (nhds ⟪u k, T (v k)⟫_ℂ) := fun k => by
    have hTm_vk : Filter.Tendsto (fun m => Tm m (v k)) Filter.atTop (nhds (T (v k))) := by
      have h1 : Filter.Tendsto (fun m => proj m (T (v k))) Filter.atTop (nhds (T (v k))) :=
        tendsto_proj (T (v k))
      have h2 : Filter.Tendsto (fun m => proj m (T (proj m (v k)) - T (v k)))
          Filter.atTop (nhds 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hdiff : Filter.Tendsto (fun m => ‖T (proj m (v k)) - T (v k)‖)
            Filter.atTop (nhds 0) := by
          have := (T.continuous.tendsto (v k)).comp (tendsto_proj (v k))
          exact tendsto_zero_iff_norm_tendsto_zero.mp (sub_self (T (v k)) ▸ this.sub_const _)
        refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hdiff
        calc ‖proj m (T (proj m (v k)) - T (v k))‖
            ≤ 1 * ‖T (proj m (v k)) - T (v k)‖ :=
              (proj_norm_le m _).trans_eq (one_mul _).symm
          _ = ‖T (proj m (v k)) - T (v k)‖ := one_mul _
      have hsum := h2.add h1
      simpa [Tm, map_sub, sub_add_cancel] using hsum
    exact ((innerSL ℂ (u k)).continuous.tendsto (T (v k))).comp hTm_vk
  have hbound : ∀ m k, ‖⟪u k, Tm m (v k)⟫_ℂ - ⟪u k, T (v k)⟫_ℂ‖ ≤
      2 * (‖T‖ + 1) * (‖u k‖ * ‖v k‖) := fun m k => by
    have hTm_norm : ‖Tm m‖ ≤ ‖T‖ := by
      calc ‖proj m ∘L T ∘L proj m‖
          ≤ ‖proj m‖ * ‖T ∘L proj m‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖T‖ * ‖proj m‖) :=
            mul_le_mul (proj_opNorm_le m) (ContinuousLinearMap.opNorm_comp_le _ _)
              (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖T‖ * 1) := by gcongr; exact proj_opNorm_le m
        _ = ‖T‖ := by ring
    have hb1 : ‖⟪u k, Tm m (v k)⟫_ℂ‖ ≤ ‖T‖ * (‖u k‖ * ‖v k‖) := by
      calc ‖⟪u k, Tm m (v k)⟫_ℂ‖ ≤ ‖u k‖ * ‖Tm m (v k)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u k‖ * (‖Tm m‖ * ‖v k‖) := by gcongr; exact (Tm m).le_opNorm _
        _ ≤ ‖u k‖ * (‖T‖ * ‖v k‖) := by gcongr
        _ = ‖T‖ * (‖u k‖ * ‖v k‖) := by ring
    have hb2 : ‖⟪u k, T (v k)⟫_ℂ‖ ≤ ‖T‖ * (‖u k‖ * ‖v k‖) := by
      calc ‖⟪u k, T (v k)⟫_ℂ‖ ≤ ‖u k‖ * ‖T (v k)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u k‖ * (‖T‖ * ‖v k‖) := by gcongr; exact T.le_opNorm _
        _ = ‖T‖ * (‖u k‖ * ‖v k‖) := by ring
    calc ‖⟪u k, Tm m (v k)⟫_ℂ - ⟪u k, T (v k)⟫_ℂ‖
        ≤ ‖⟪u k, Tm m (v k)⟫_ℂ‖ + ‖⟪u k, T (v k)⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ ‖T‖ * (‖u k‖ * ‖v k‖) + ‖T‖ * (‖u k‖ * ‖v k‖) := add_le_add hb1 hb2
      _ = 2 * ‖T‖ * (‖u k‖ * ‖v k‖) := by ring
      _ ≤ 2 * (‖T‖ + 1) * (‖u k‖ * ‖v k‖) := by
          have hnn : 0 ≤ ‖u k‖ * ‖v k‖ := mul_nonneg (norm_nonneg (u k)) (norm_nonneg (v k))
          nlinarith
  have hB : Summable (fun k => 2 * (‖T‖ + 1) * (‖u k‖ * ‖v k‖)) := huv.mul_left _
  have hs_Tm : ∀ m, Summable (fun k => ⟪u k, Tm m (v k)⟫_ℂ) := fun m => by
    refine .of_norm_bounded (huv.mul_left ‖T‖) fun k => ?_
    calc ‖⟪u k, Tm m (v k)⟫_ℂ‖ ≤ ‖u k‖ * ‖Tm m (v k)‖ := norm_inner_le_norm _ _
      _ ≤ ‖u k‖ * (‖Tm m‖ * ‖v k‖) := by gcongr; exact (Tm m).le_opNorm _
      _ ≤ ‖u k‖ * (‖T‖ * ‖v k‖) := by
          gcongr
          calc ‖proj m ∘L T ∘L proj m‖
              ≤ ‖proj m‖ * ‖T ∘L proj m‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ 1 * (‖T‖ * 1) := by
                gcongr
                · exact proj_opNorm_le m
                · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                    (mul_le_mul_of_nonneg_left (proj_opNorm_le m) (norm_nonneg T))
            _ = ‖T‖ := by ring
      _ = ‖T‖ * (‖u k‖ * ‖v k‖) := by ring
  have hs_T : Summable (fun k => ⟪u k, T (v k)⟫_ℂ) := by
    refine .of_norm_bounded (huv.mul_left ‖T‖) fun k => ?_
    calc ‖⟪u k, T (v k)⟫_ℂ‖ ≤ ‖u k‖ * ‖T (v k)‖ := norm_inner_le_norm _ _
      _ ≤ ‖u k‖ * (‖T‖ * ‖v k‖) := by gcongr; exact T.le_opNorm _
      _ = ‖T‖ * (‖u k‖ * ‖v k‖) := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℕ → ℝ := fun k => 2 * (‖T‖ + 1) * (‖u k‖ * ‖v k‖)
  have htail : Filter.Tendsto (fun K => ∑' k, B k - ∑ k ∈ Finset.range K, B k)
      Filter.atTop (nhds 0) := by
    simpa [B, sub_self] using (tendsto_const_nhds (x := ∑' k, B k)).sub hB.hasSum.tendsto_sum_nat
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (half_pos hε)
  have hK0 := hK K le_rfl
  have hB_tail_nn : 0 ≤ ∑' k, B k - ∑ k ∈ Finset.range K, B k := by
    rw [sub_nonneg]
    exact Summable.sum_le_tsum (Finset.range K) (fun k _ => by
      dsimp only [B]; positivity) hB
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hB_tail_nn] at hK0
  have hfin_tendsto : Filter.Tendsto
      (fun m => ∑ k ∈ Finset.range K, ‖⟪u k, Tm m (v k)⟫_ℂ - ⟪u k, T (v k)⟫_ℂ‖)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_finsetSum (Finset.range K) fun k _ =>
      tendsto_zero_iff_norm_tendsto_zero.mp (sub_self (⟪u k, T (v k)⟫_ℂ) ▸ (hterm k).sub_const _)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hfin_tendsto (ε / 2) (half_pos hε)
  refine ⟨M, fun m hm => ?_⟩
  have hMm := hM m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hMm
  let d : ℕ → ℂ := fun k => ⟪u k, Tm m (v k)⟫_ℂ - ⟪u k, T (v k)⟫_ℂ
  have hd_sum : Summable (fun k => ‖d k‖) :=
    hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hbound m k)
  rw [dist_eq_norm]
  change ‖(∑' k, ⟪u k, Tm m (v k)⟫_ℂ) - ∑' k, ⟪u k, T (v k)⟫_ℂ‖ < ε
  rw [← (hs_Tm m).tsum_sub hs_T]
  calc ‖∑' k, d k‖ ≤ ∑' k, ‖d k‖ := norm_tsum_le_tsum_norm hd_sum
    _ = (∑ k ∈ Finset.range K, ‖d k‖) + ∑' k, (if k < K then (0 : ℝ) else ‖d k‖) :=
        tsum_eq_sum_range_add_ite K (fun k => ‖d k‖) hd_sum
    _ ≤ (∑ k ∈ Finset.range K, ‖d k‖) + (∑' k, B k - ∑ k ∈ Finset.range K, B k) := by
        gcongr
        have htailB : ∑' k, (if k < K then (0 : ℝ) else B k) =
            ∑' k, B k - ∑ k ∈ Finset.range K, B k := by
          linarith [tsum_eq_sum_range_add_ite K B hB]
        rw [← htailB]
        refine Summable.tsum_le_tsum (fun k => ?_) ?_ ?_
        · split_ifs
          · exact le_rfl
          · exact hbound m k
        · exact hd_sum.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
            (fun k => by split_ifs <;> simp [norm_nonneg])
        · refine hB.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun k => ?_)
          split_ifs
          · positivity
          · exact le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hMm hK0
    _ = ε := add_halves ε

private lemma v_memℓp : Memℓp (fun n : ℕ => ((2 : ℂ)⁻¹ ^ n)) 2 := by
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < ((2 : ℝ≥0∞).toReal))]
  simp only [ENNReal.toReal_ofNat, norm_pow, norm_inv, Complex.norm_ofNat]
  have hgeom : Summable (fun n : ℕ => ((4 : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine hgeom.congr fun n => ?_
  rw [show (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  norm_cast

private noncomputable def vVec : H := ⟨fun n : ℕ => ((2 : ℂ)⁻¹ ^ n), v_memℓp⟩

private lemma vVec_apply (n : ℕ) : vVec n = (2 : ℂ)⁻¹ ^ n := rfl

private lemma vVec_ne_zero : vVec ≠ 0 := by
  intro h
  have h0 := congr_arg (fun f : H => f 0) h
  simp [vVec_apply] at h0

private lemma inner_v_e0 : ⟪vVec, e 0⟫_ℂ = 1 := by
  rw [inner_e_right]
  simp [vVec_apply]

private lemma y_eq_zero_of_le (y : H →L[ℂ] H) (hyA : y ∈ A)
    (hy0 : 0 ≤ y) (hyx : y ≤ InnerProductSpace.rankOne ℂ vVec vVec) : y = 0 := by
  have hy_pos : y.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive y).mp hy0
  have hxy_pos : (InnerProductSpace.rankOne ℂ vVec vVec - y).IsPositive := hyx
  have hker : ∀ w : H, ⟪vVec, w⟫_ℂ = 0 → y w = 0 := fun w hw => by
    have hxw : ⟪w, InnerProductSpace.rankOne ℂ vVec vVec w⟫_ℂ = 0 := by
      simp [InnerProductSpace.rankOne_apply, hw]
    have h0_le : 0 ≤ (⟪w, y w⟫_ℂ).re := hy_pos.re_inner_nonneg_right w
    have hle_0 : (⟪w, y w⟫_ℂ).re ≤ 0 := by
      have hsub := hxy_pos.re_inner_nonneg_right w
      rw [FunLike.coe_sub, Pi.sub_apply, inner_sub_right, hxw, zero_sub, map_neg,
        neg_nonneg] at hsub
      exact hsub
    have hre0 : (⟪w, y w⟫_ℂ).re = 0 := le_antisymm hle_0 h0_le
    have hsym : ∀ u : H, ⟪y w, u⟫_ℂ = ⟪w, y u⟫_ℂ := hy_pos.isSymmetric w
    have hquad : ∀ t : ℝ, 0 ≤
        2 * t * (⟪y w, y w⟫_ℂ).re + t ^ 2 * (⟪y w, y (y w)⟫_ℂ).re := fun t => by
      have hpos := hy_pos.re_inner_nonneg_right (w + (t : ℂ) • y w)
      have h_inner : ⟪w + (t : ℂ) • y w, y (w + (t : ℂ) • y w)⟫_ℂ =
          ⟪w, y w⟫_ℂ + (t : ℂ) * ⟪w, y (y w)⟫_ℂ + (t : ℂ) * ⟪y w, y w⟫_ℂ +
            ((t : ℂ) ^ 2) * ⟪y w, y (y w)⟫_ℂ := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal]
        ring
      have hwy : ⟪w, y (y w)⟫_ℂ = ⟪y w, y w⟫_ℂ := (hsym (y w)).symm
      rw [h_inner, hwy] at hpos
      change 0 ≤ (⟪w, y w⟫_ℂ + (t : ℂ) * ⟪y w, y w⟫_ℂ + (t : ℂ) * ⟪y w, y w⟫_ℂ +
        ((t : ℂ) ^ 2) * ⟪y w, y (y w)⟫_ℂ).re at hpos
      rw [Complex.add_re, Complex.add_re, Complex.add_re, hre0, zero_add] at hpos
      have hre1 : ((t : ℂ) * ⟪y w, y w⟫_ℂ).re = t * (⟪y w, y w⟫_ℂ).re := by simp
      have hre2 : (((t : ℂ) ^ 2) * ⟪y w, y (y w)⟫_ℂ).re =
          t ^ 2 * (⟪y w, y (y w)⟫_ℂ).re := by
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
      rw [hre1, hre2] at hpos
      linarith
    let R : ℝ := (⟪y w, y (y w)⟫_ℂ).re
    have hR : 0 ≤ R := hy_pos.re_inner_nonneg_right (y w)
    let D : ℝ := R + 1
    have hD : 0 < D := by linarith
    have hval := hquad (-(‖y w‖ ^ 2 / D))
    have hnorm : (⟪y w, y w⟫_ℂ).re = ‖y w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hnorm] at hval
    have hneg : 2 * -(‖y w‖ ^ 2 / D) * ‖y w‖ ^ 2 + (-(‖y w‖ ^ 2 / D)) ^ 2 * R =
        -(‖y w‖ ^ 4 * (R + 2) / D ^ 2) := by
      have : D ≠ 0 := hD.ne'
      field_simp [D]
      ring
    rw [hneg] at hval
    have hsq0 : ‖y w‖ ^ 4 * ((R + 2) / D ^ 2) ≤ 0 := by
      rw [← mul_div_assoc]
      linarith
    have hpos_fac : 0 < (R + 2) / D ^ 2 := by positivity
    have h4 : ‖y w‖ ^ 4 ≤ 0 := nonpos_of_mul_nonpos_left hsq0 hpos_fac
    have hnorm0 : ‖y w‖ = 0 := eq_zero_of_pow_eq_zero (le_antisymm h4 (by positivity))
    exact norm_eq_zero.mp hnorm0
  have hv_norm2 : (‖vVec‖ : ℂ) ^ 2 ≠ 0 := by
    norm_cast
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr vVec_ne_zero)
  have h_orth_proj : ∀ u : H, ⟪vVec, u - (⟪vVec, u⟫_ℂ / (‖vVec‖ : ℂ) ^ 2) • vVec⟫_ℂ = 0 := fun u => by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change ⟪vVec, u⟫_ℂ - (⟪vVec, u⟫_ℂ / (‖vVec‖ : ℂ) ^ 2) * (‖vVec‖ : ℂ) ^ 2 = 0
    rw [div_mul_cancel₀ _ hv_norm2, sub_self]
  have hy_col : ∀ u : H, y u = (⟪vVec, u⟫_ℂ / (‖vVec‖ : ℂ) ^ 2) • y vVec := fun u => by
    have h0 := hker _ (h_orth_proj u)
    rw [map_sub, map_smul, sub_eq_zero] at h0
    exact h0
  let β : ℂ := ⟪vVec, y vVec⟫_ℂ / (‖vVec‖ : ℂ) ^ 2
  have hyv : y vVec = β • vVec := by
    let w' : H := y vVec - β • vVec
    have hw'_orth : ⟪vVec, w'⟫_ℂ = 0 := h_orth_proj (y vVec)
    have hinner_w' : ⟪w', y vVec⟫_ℂ = 0 := by
      have hsym_w' : ⟪y w', vVec⟫_ℂ = ⟪w', y vVec⟫_ℂ := hy_pos.isSymmetric w' vVec
      rw [← hsym_w', hker w' hw'_orth, inner_zero_left]
    have hnorm_w' : ⟪w', w'⟫_ℂ = 0 := by
      change ⟪w', y vVec - β • vVec⟫_ℂ = 0
      rw [inner_sub_right, inner_smul_right, hinner_w', zero_sub, ← inner_conj_symm, hw'_orth]
      simp
    have hw'0 : w' = 0 := inner_self_eq_zero.mp hnorm_w'
    exact sub_eq_zero.mp hw'0
  have hye0 : y (e 0) = ((1 : ℂ) / (‖vVec‖ : ℂ) ^ 2 * β) • vVec := by
    rw [hy_col (e 0), inner_v_e0, hyv, smul_smul]
  have hfs : hasFinSupp (y (e 0)) := hyA.1 (e 0) (hasFinSupp_e 0)
  rw [hye0] at hfs
  have hβ0 : β = 0 := by
    by_contra hne
    have hcoeff : (1 : ℂ) / (‖vVec‖ : ℂ) ^ 2 * β ≠ 0 := by
      simp [hv_norm2, hne]
    have huniv : {n : ℕ | (((1 : ℂ) / (‖vVec‖ : ℂ) ^ 2 * β) • vVec) n ≠ 0} = Set.univ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ne_eq]
      exact mul_ne_zero hcoeff (by simp [vVec_apply])
    rw [hasFinSupp, huniv] at hfs
    exact Set.infinite_univ hfs
  refine ContinuousLinearMap.ext fun u => ?_
  rw [hy_col u, hyv, hβ0, zero_smul, smul_zero, zero_apply]

private lemma solution_aux {ι : Type} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
    (net : ι → H →L[ℂ] H) (hmono : Monotone net)
    (hnetA : ∀ j, net j ∈ A ∧ 0 ≤ net j)
    (htend : @Filter.Tendsto ι (H →L[ℂ] H) net Filter.atTop
      (@nhds (H →L[ℂ] H)
        (⨅ p : { uv : (ℕ → H) × (ℕ → H) // Summable (fun k => ‖uv.1 k‖ * ‖uv.2 k‖) },
          TopologicalSpace.induced (fun T : H →L[ℂ] H => ∑' k, ⟪p.1.1 k, T (p.1.2 k)⟫_ℂ)
            inferInstance)
        (InnerProductSpace.rankOne ℂ vVec vVec))) : False := by
  let uw : TopologicalSpace (H →L[ℂ] H) :=
    ⨅ p : { uv : (ℕ → H) × (ℕ → H) // Summable (fun k => ‖uv.1 k‖ * ‖uv.2 k‖) },
      TopologicalSpace.induced (fun T : H →L[ℂ] H => ∑' k, ⟪p.1.1 k, T (p.1.2 k)⟫_ℂ)
        inferInstance
  let x : H →L[ℂ] H := InnerProductSpace.rankOne ℂ vVec vVec
  have hx_pos : 0 ≤ x :=
    (ContinuousLinearMap.nonneg_iff_isPositive x).mpr (InnerProductSpace.isPositive_rankOne_self vVec)
  have : Filter.NeBot (Filter.atTop : Filter ι) := Filter.atTop_neBot
  have htend_eval : ∀ w : H,
      Filter.Tendsto (fun j => ⟪w, net j w⟫_ℂ) Filter.atTop (nhds ⟪w, x w⟫_ℂ) := fun w => by
    let uv : (ℕ → H) × (ℕ → H) :=
      (fun k => if k = 0 then w else 0, fun k => if k = 0 then w else 0)
    have huv : Summable (fun k => ‖uv.1 k‖ * ‖uv.2 k‖) := by
      refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      have hk0 : k ≠ 0 := by simpa using hk
      simp [uv, hk0]
    let p : { uv : (ℕ → H) × (ℕ → H) // Summable (fun k => ‖uv.1 k‖ * ‖uv.2 k‖) } := ⟨uv, huv⟩
    have hcont : @Continuous (H →L[ℂ] H) ℂ uw _
        (fun T : H →L[ℂ] H => ∑' k, ⟪p.1.1 k, T (p.1.2 k)⟫_ℂ) :=
      continuous_iInf_dom (i := p) continuous_induced_dom
    have htsum : ∀ T : H →L[ℂ] H, (∑' k, ⟪p.1.1 k, T (p.1.2 k)⟫_ℂ) = ⟪w, T w⟫_ℂ := fun T => by
      rw [tsum_eq_single 0]
      · simp [p, uv]
      · intro k hk
        simp [p, uv, hk]
    have ht : Filter.Tendsto (fun j => ∑' k, ⟪p.1.1 k, net j (p.1.2 k)⟫_ℂ) Filter.atTop
        (nhds (∑' k, ⟪p.1.1 k, x (p.1.2 k)⟫_ℂ)) := (hcont.tendsto x).comp htend
    simpa [htsum] using ht
  have hle_x : ∀ j₀ : ι, net j₀ ≤ x := fun j₀ => by
    have hsym_x : x.IsSymmetric := ((ContinuousLinearMap.nonneg_iff_isPositive x).mp hx_pos).isSymmetric
    have hsym_j : (net j₀).IsSymmetric :=
      ((ContinuousLinearMap.nonneg_iff_isPositive (net j₀)).mp (hnetA j₀).2).isSymmetric
    refine ⟨hsym_x.sub hsym_j, fun w => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm, FunLike.coe_sub, Pi.sub_apply,
      inner_sub_right, map_sub, sub_nonneg]
    have ht_re : Filter.Tendsto (fun j => (⟪w, net j w⟫_ℂ).re) Filter.atTop
        (nhds (⟪w, x w⟫_ℂ).re) :=
      (Complex.continuous_re.tendsto _).comp (htend_eval w)
    have hev : ∀ᶠ j in (Filter.atTop : Filter ι),
        (⟪w, net j₀ w⟫_ℂ).re ≤ (⟪w, net j w⟫_ℂ).re := by
      refine Filter.eventually_atTop.mpr ⟨j₀, fun j hj => ?_⟩
      have hre := (hmono hj : (net j - net j₀).IsPositive).re_inner_nonneg_right w
      simpa [inner_sub_right, Complex.sub_re] using hre
    exact ge_of_tendsto ht_re hev
  have hnet0 : ∀ j : ι, net j = 0 := fun j =>
    y_eq_zero_of_le (net j) (hnetA j).1 (hnetA j).2 (hle_x j)
  have ht0 := htend_eval (e 0)
  have hlim : (0 : ℂ) = ⟪e 0, x (e 0)⟫_ℂ := by
    simpa [hnet0] using ht0
  have hx_e0 : ⟪e 0, x (e 0)⟫_ℂ = 1 := by
    change ⟪e 0, ⟪vVec, e 0⟫_ℂ • vVec⟫_ℂ = 1
    rw [inner_smul_right, inner_v_e0, inner_e_left]
    simp [vVec_apply]
  rw [hx_e0] at hlim
  exact zero_ne_one hlim

end OMA.Mo103240

open OMA.Mo103240 in
open scoped InnerProductSpace ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_103240.main := by
  intro hAll
  let N : VonNeumannAlgebra H := { toStarSubalgebra := ⊤, centralizer_centralizer' := by simp }
  let x : H →L[ℂ] H := InnerProductSpace.rankOne ℂ vVec vVec
  have hx_pos : 0 ≤ x :=
    (ContinuousLinearMap.nonneg_iff_isPositive x).mpr (InnerProductSpace.isPositive_rankOne_self vVec)
  obtain ⟨ι, hne, hpo, hdir, net, hmono, hnetA, htend⟩ :=
    hAll H N A (fun _ _ => trivial)
      (by simpa [N] using A_bicommutant) (fun T _ => A_ultraweak_dense T) x trivial hx_pos
  exact @solution_aux ι hne hpo hdir net hmono hnetA htend

