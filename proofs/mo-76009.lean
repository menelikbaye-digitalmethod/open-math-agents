import OMAStatements.S_mo_76009
import Mathlib

namespace MO76009Proof

open Filter Topology
open scoped ENNReal

/-- Bounded complex sequences `ℓ^∞(ℕ, ℂ)` as a complex unital `C⋆`-algebra. -/
noncomputable abbrev EllInf := lp (fun _ : ℕ => ℂ) ∞

/-- Absolutely summable complex sequences `ℓ¹(ℕ, ℂ)`, the predual of `ℓ^∞(ℕ, ℂ)`. -/
noncomputable abbrev EllOne := lp (fun _ : ℕ => ℂ) 1

private lemma norm_mulCLM_le_one : ‖ContinuousLinearMap.mul ℂ ℂ‖ ≤ (1 : NNReal) := by
  simp

/-- The canonical pairing `ℓ^∞(ℕ, ℂ) →L[ℂ] (ℓ¹(ℕ, ℂ))^*` given by `(x, f) ↦ ∑' n, x n * f n`. -/
noncomputable def ellInfToDual : EllInf →L[ℂ] StrongDual ℂ EllOne :=
  lp.dualPairing ∞ 1 (fun _ : ℕ => ContinuousLinearMap.mul ℂ ℂ) (K := 1)
    (fun _ => norm_mulCLM_le_one)

private lemma ellInfToDual_apply (x : EllInf) (f : EllOne) :
    ellInfToDual x f = ∑' n : ℕ, x n * f n := by
  simp [ellInfToDual, lp.dualPairing_apply]

private lemma norm_ellInfToDual_le (x : EllInf) : ‖ellInfToDual x‖ ≤ ‖x‖ := by
  have h1 : ‖ellInfToDual‖ ≤ (1 : NNReal) :=
    lp.norm_dualPairing (p := ∞) (q := 1) (fun _ : ℕ => ContinuousLinearMap.mul ℂ ℂ) (K := 1)
      (fun _ => norm_mulCLM_le_one)
  have h2 := ellInfToDual.le_opNorm x
  have h3 : (‖ellInfToDual‖ : ℝ) ≤ 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg x]

/-- Recover a bounded sequence from a continuous linear functional on `ℓ¹(ℕ, ℂ)` by evaluating
on the standard basis vectors `e_n = lp.single 1 n 1`. -/
noncomputable def dualToEllInfFun (Λ : StrongDual ℂ EllOne) : EllInf :=
  ⟨fun n => Λ (lp.single 1 n (1 : ℂ)), by
    change Memℓp (fun n => Λ (lp.single 1 n (1 : ℂ))) ∞
    rw [memℓp_infty_iff]
    refine ⟨‖Λ‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc
      ‖Λ (lp.single 1 n (1 : ℂ))‖ ≤ ‖Λ‖ * ‖lp.single (E := fun _ : ℕ => ℂ) 1 n (1 : ℂ)‖ :=
        Λ.le_opNorm _
      _ = ‖Λ‖ * ‖(1 : ℂ)‖ := by rw [lp.norm_single (by norm_num)]
      _ = ‖Λ‖ := by simp⟩

private lemma dualToEllInfFun_apply (Λ : StrongDual ℂ EllOne) (n : ℕ) :
    dualToEllInfFun Λ n = Λ (lp.single 1 n (1 : ℂ)) :=
  rfl

private lemma dualToEllInfFun_left_inv (Λ : StrongDual ℂ EllOne) :
    ellInfToDual (dualToEllInfFun Λ) = Λ := by
  ext f
  rw [ellInfToDual_apply]
  have hsum : HasSum (fun n : ℕ => lp.single (E := fun _ : ℕ => ℂ) 1 n (f n)) f :=
    lp.hasSum_single (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) f
  have hmap : HasSum (fun n : ℕ => Λ (lp.single (E := fun _ : ℕ => ℂ) 1 n (f n))) (Λ f) :=
    hsum.map Λ.toLinearMap.toAddMonoidHom Λ.continuous
  have hterm : (fun n : ℕ => Λ (lp.single (E := fun _ : ℕ => ℂ) 1 n (f n))) =
      (fun n : ℕ => dualToEllInfFun Λ n * f n) := by
    funext n
    have hs : lp.single (E := fun _ : ℕ => ℂ) 1 n (f n) =
        f n • lp.single (E := fun _ : ℕ => ℂ) 1 n (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hs, map_smul, smul_eq_mul, dualToEllInfFun_apply, mul_comm]
  rw [hterm] at hmap
  exact hmap.tsum_eq

private lemma dualToEllInfFun_right_inv (x : EllInf) :
    dualToEllInfFun (ellInfToDual x) = x := by
  ext n
  rw [dualToEllInfFun_apply, ellInfToDual_apply]
  rw [tsum_eq_single n]
  · simp
  · intro k hk
    simp [Pi.single_eq_of_ne hk]

/-- The canonical complex-linear isometric equivalence `(ℓ¹(ℕ, ℂ))^* ≃ₗᵢ[ℂ] ℓ^∞(ℕ, ℂ)`. -/
noncomputable def eA : StrongDual ℂ EllOne ≃ₗᵢ[ℂ] EllInf where
  toFun := dualToEllInfFun
  invFun := ellInfToDual
  map_add' Λ₁ Λ₂ := by ext n; simp [dualToEllInfFun_apply]
  map_smul' c Λ := by ext n; simp [dualToEllInfFun_apply]
  left_inv := dualToEllInfFun_left_inv
  right_inv := dualToEllInfFun_right_inv
  norm_map' Λ := by
    apply le_antisymm
    · refine lp.norm_le_of_forall_le (norm_nonneg Λ) fun n => ?_
      change ‖dualToEllInfFun Λ n‖ ≤ ‖Λ‖
      rw [dualToEllInfFun_apply]
      calc
        ‖Λ (lp.single 1 n (1 : ℂ))‖ ≤ ‖Λ‖ * ‖lp.single (E := fun _ : ℕ => ℂ) 1 n (1 : ℂ)‖ :=
          Λ.le_opNorm _
        _ = ‖Λ‖ * ‖(1 : ℂ)‖ := by rw [lp.norm_single (by norm_num)]
        _ = ‖Λ‖ := by simp
    · change ‖Λ‖ ≤ ‖dualToEllInfFun Λ‖
      calc
        ‖Λ‖ = ‖ellInfToDual (dualToEllInfFun Λ)‖ := by rw [dualToEllInfFun_left_inv]
        _ ≤ ‖dualToEllInfFun Λ‖ := norm_ellInfToDual_le _

/-- The canonical complex-linear isometric equivalence `ℂ^* ≃ₗᵢ[ℂ] ℂ`. -/
noncomputable def eB : StrongDual ℂ ℂ ≃ₗᵢ[ℂ] ℂ where
  toFun Λ := Λ 1
  invFun c := c • ContinuousLinearMap.id ℂ ℂ
  map_add' Λ₁ Λ₂ := by simp
  map_smul' c Λ := by simp
  left_inv Λ := by
    ext
    simp
  right_inv c := by simp
  norm_map' Λ := by
    apply le_antisymm
    · simpa using Λ.le_opNorm (1 : ℂ)
    · change ‖Λ‖ ≤ ‖Λ 1‖
      refine ContinuousLinearMap.opNorm_le_bound Λ (norm_nonneg (Λ 1)) fun z => ?_
      have hz : Λ z = z * Λ 1 := by
        have h1 : z = z • (1 : ℂ) := by simp
        conv_lhs => rw [h1, map_smul, smul_eq_mul]
      rw [hz, norm_mul, mul_comm]

private lemma eB_symm_apply_one (c : ℂ) : (eB.symm c) (1 : ℂ) = c := by
  change (c • ContinuousLinearMap.id ℂ ℂ) (1 : ℂ) = c
  simp

/-- A free ultrafilter on `ℕ` extending the cofinite / `atTop` filter. -/
noncomputable def hyperU : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

private lemma exists_tendsto_hyperU (x : EllInf) :
    ∃ c : ℂ, Tendsto (fun n : ℕ => x n) hyperU (𝓝 c) := by
  have hle : (((Filter.hyperfilter ℕ).map (fun n : ℕ => x n) : Ultrafilter ℂ) : Filter ℂ) ≤
      Filter.principal (Metric.closedBall (0 : ℂ) ‖x‖) := by
    rw [Filter.le_principal_iff]
    change (fun n : ℕ => x n) ⁻¹' Metric.closedBall (0 : ℂ) ‖x‖ ∈ Filter.hyperfilter ℕ
    refine Filter.mem_of_superset Filter.univ_mem fun n _ => ?_
    change x n ∈ Metric.closedBall (0 : ℂ) ‖x‖
    rw [Metric.mem_closedBall, dist_zero_right]
    exact lp.norm_apply_le_norm (by simp) x n
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) ‖x‖).ultrafilter_le_nhds _ hle
  exact ⟨c, hc⟩

/-- Ultrafilter limit functional `x ↦ lim_{n → U} x n` on `ℓ^∞(ℕ, ℂ)`. -/
noncomputable def phiFun (x : EllInf) : ℂ :=
  limUnder hyperU (fun n : ℕ => x n)

private lemma tendsto_phiFun (x : EllInf) :
    Tendsto (fun n : ℕ => x n) hyperU (𝓝 (phiFun x)) :=
  tendsto_nhds_limUnder (exists_tendsto_hyperU x)

/-- The ultrafilter limit is a unital `⋆`-algebra homomorphism `ℓ^∞(ℕ, ℂ) →⋆ₐ[ℂ] ℂ`. -/
noncomputable def phi : EllInf →⋆ₐ[ℂ] ℂ where
  toFun := phiFun
  map_one' := by
    have : NeBot hyperU := (Filter.hyperfilter ℕ).neBot
    exact tendsto_nhds_unique (tendsto_phiFun 1) tendsto_const_nhds
  map_mul' x y := by
    have : NeBot hyperU := (Filter.hyperfilter ℕ).neBot
    exact tendsto_nhds_unique (tendsto_phiFun (x * y))
      ((tendsto_phiFun x).mul (tendsto_phiFun y))
  map_zero' := by
    have : NeBot hyperU := (Filter.hyperfilter ℕ).neBot
    exact tendsto_nhds_unique (tendsto_phiFun 0) tendsto_const_nhds
  map_add' x y := by
    have : NeBot hyperU := (Filter.hyperfilter ℕ).neBot
    exact tendsto_nhds_unique (tendsto_phiFun (x + y))
      ((tendsto_phiFun x).add (tendsto_phiFun y))
  commutes' c := by
    have : NeBot hyperU := (Filter.hyperfilter ℕ).neBot
    have hfun : (fun n : ℕ => (algebraMap ℂ EllInf c) n) = fun _ => c := by
      funext n
      rw [Algebra.algebraMap_eq_smul_one]
      simp
    have ht : Tendsto (fun n : ℕ => (algebraMap ℂ EllInf c) n) hyperU (𝓝 c) := by
      rw [hfun]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (tendsto_phiFun (algebraMap ℂ EllInf c)) ht
  map_star' x := by
    have : NeBot hyperU := (Filter.hyperfilter ℕ).neBot
    exact tendsto_nhds_unique (tendsto_phiFun (star x)) (tendsto_phiFun x).star

/-- Tail projection `p_N ∈ ℓ^∞(ℕ, ℂ)` with `(p_N)_n = 1` for `n ≥ N` and `0` for `n < N`. -/
noncomputable def tailProj (N : ℕ) : EllInf :=
  ⟨fun n => if N ≤ n then (1 : ℂ) else 0, by
    change Memℓp (fun n => if N ≤ n then (1 : ℂ) else 0) ∞
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases h : N ≤ n <;> simp [h]⟩

private lemma phi_tailProj (N : ℕ) : phi (tailProj N) = 1 := by
  have : NeBot hyperU := (Filter.hyperfilter ℕ).neBot
  have hev : (fun n : ℕ => tailProj N n) =ᶠ[hyperU] (fun _ : ℕ => (1 : ℂ)) := by
    have hge : ∀ᶠ n : ℕ in hyperU, N ≤ n :=
      (Filter.eventually_ge_atTop N).filter_mono Nat.hyperfilter_le_atTop
    filter_upwards [hge] with n hn
    simp [tailProj, hn]
  have ht : Tendsto (fun n : ℕ => tailProj N n) hyperU (𝓝 1) :=
    tendsto_const_nhds.congr' hev.symm
  exact tendsto_nhds_unique (tendsto_phiFun (tailProj N)) ht

private lemma tendsto_tail_tsum {g : ℕ → ℂ} (hgn : Summable (fun n : ℕ => ‖g n‖)) :
    Tendsto (fun N : ℕ => ∑' n : ℕ, if N ≤ n then g n else 0) atTop (𝓝 0) := by
  have hg : Summable g := Summable.of_norm hgn
  have htail : ∀ N : ℕ,
      (∑' n : ℕ, if N ≤ n then g n else 0) = (∑' n : ℕ, g n) - ∑ n ∈ Finset.range N, g n := by
    intro N
    have h1 : Summable (fun n : ℕ => if n < N then g n else 0) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by
        simp [Finset.mem_range.not.mp hn]
    have h2 : Summable (fun n : ℕ => if N ≤ n then g n else 0) :=
      Summable.of_norm_bounded hgn fun n => by
        by_cases h : N ≤ n <;> simp [h]
    have hadd : (∑' n : ℕ, if n < N then g n else 0) + (∑' n : ℕ, if N ≤ n then g n else 0) =
        ∑' n : ℕ, g n := by
      rw [← h1.tsum_add h2]
      congr 1
      funext n
      by_cases h : n < N
      · have h' : ¬ N ≤ n := not_le.mpr h
        simp [h, h']
      · have h' : N ≤ n := le_of_not_gt h
        simp [h, h']
    have hfin : (∑' n : ℕ, if n < N then g n else 0) = ∑ n ∈ Finset.range N, g n := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · refine Finset.sum_congr rfl fun n hn => ?_
        simp [Finset.mem_range.mp hn]
      · intro n hn
        simp [Finset.mem_range.not.mp hn]
    rw [hfin] at hadd
    exact eq_sub_of_add_eq' hadd
  simp_rw [htail]
  have hlim := hg.hasSum.tendsto_sum_nat
  simpa [sub_self] using (tendsto_const_nhds (x := ∑' n : ℕ, g n)).sub hlim

private lemma tendsto_tailProj_weakStar :
    Tendsto (fun N : ℕ => StrongDual.toWeakDual (eA.symm (tailProj N))) atTop
      (𝓝 (0 : WeakDual ℂ EllOne)) := by
  rw [tendsto_iff_forall_eval_tendsto_topDualPairing]
  intro f
  have hfg : Summable (fun n : ℕ => ‖f n‖) := by
    have hmem := lp.memℓp f
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)] at hmem
    simpa using hmem
  have heq : (fun N : ℕ => (topDualPairing ℂ EllOne)
      (StrongDual.toWeakDual (eA.symm (tailProj N))) f) =
      (fun N : ℕ => ∑' n : ℕ, if N ≤ n then f n else 0) := by
    funext N
    change ellInfToDual (tailProj N) f = _
    rw [ellInfToDual_apply]
    congr 1
    funext n
    by_cases h : N ≤ n <;> simp [tailProj, h]
  rw [heq]
  exact tendsto_tail_tsum hfg

private lemma not_isWStarHom_phi : ¬ OMA.S_mo_76009.IsWStarHom eA eB phi := by
  intro hcont
  have h1 : Tendsto (fun N : ℕ =>
      StrongDual.toWeakDual (eB.symm (phi (eA (WeakDual.toStrongDual
        (StrongDual.toWeakDual (eA.symm (tailProj N))))))))
      atTop
      (𝓝 (StrongDual.toWeakDual (eB.symm (phi (eA (WeakDual.toStrongDual
        (0 : WeakDual ℂ EllOne))))))) :=
    (hcont.tendsto 0).comp tendsto_tailProj_weakStar
  have h2 := ((WeakDual.eval_continuous (𝕜 := ℂ) (E := ℂ) (1 : ℂ)).tendsto _).comp h1
  have hlhs : (fun N : ℕ =>
      (StrongDual.toWeakDual (eB.symm (phi (eA (WeakDual.toStrongDual
        (StrongDual.toWeakDual (eA.symm (tailProj N)))))))) (1 : ℂ)) =
      fun _ : ℕ => (1 : ℂ) := by
    funext N
    change (eB.symm (phi (eA (eA.symm (tailProj N))))) (1 : ℂ) = 1
    rw [eA.apply_symm_apply, phi_tailProj, eB_symm_apply_one]
  have hrhs : (StrongDual.toWeakDual (eB.symm (phi (eA (WeakDual.toStrongDual
      (0 : WeakDual ℂ EllOne)))))) (1 : ℂ) = 0 := by
    change (eB.symm (phi (eA 0))) (1 : ℂ) = 0
    simp
  have h3 : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    rw [← hlhs, ← hrhs]
    exact h2
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h3)

end MO76009Proof

theorem OMA.solution : type_of% @OMA.S_mo_76009.main := by
  intro hall
  exact MO76009Proof.not_isWStarHom_phi
    (hall MO76009Proof.EllInf ℂ MO76009Proof.EllOne ℂ
      MO76009Proof.eA MO76009Proof.eB MO76009Proof.phi)
