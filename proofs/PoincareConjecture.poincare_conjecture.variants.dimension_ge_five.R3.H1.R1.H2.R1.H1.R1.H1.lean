import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step PoincareConjecture.poincare_conjecture.variants.dimension_ge_five.R3.H1.R1.H2.R1.H1.R1.H1:
-- the unit sphere of ℝ^(n+1) is simply connected for n ≥ 2. The sphere is path connected
-- (isPathConnected_sphere). For two paths with the same endpoints:
-- 1. each path γ is homotopic to the normalisation of a piecewise-linear interpolation of γ at the
--    points k / N, with N so large that the interpolation stays within 1/2 of γ (the straight-line
--    homotopy then never passes through 0); the new path lies in finitely many planes through 0;
-- 2. finitely many planes have measure zero in dimension at least 3, so some unit vector v lies on
--    none of them, and both new paths avoid v;
-- 3. two paths that avoid v are homotopic: stereographic projection from v sends them into a vector
--    space, where the straight-line homotopy joins them (stereoToFun, stereoInvFun, stereo_left_inv).

namespace OMASphereSC

open Metric Set Topology unitInterval

open scoped InnerProductSpace

section general

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem eq_of_inner_eq_one {x v : E} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (h : ⟪v, x⟫_ℝ = 1) : x = v := by
  have h2 := norm_sub_sq_real x v
  rw [hx, hv, real_inner_comm, h] at h2
  have h3 : ‖x - v‖ ^ 2 = 0 := by linarith
  have : ‖x - v‖ = 0 := by
    have := norm_nonneg (x - v)
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- Two paths in the unit sphere with the same endpoints are homotopic when both avoid a point `v`:
stereographic projection from `v` sends them into a vector space, where the straight-line homotopy
joins them. -/
theorem homotopic_of_avoid {v : E} (hv : ‖v‖ = 1) {x y : sphere (0 : E) 1}
    (p q : Path x y) (hp : ∀ t, (p t : E) ≠ v) (hq : ∀ t, (q t : E) ≠ v) : p.Homotopic q := by
  have hU : ∀ z : sphere (0 : E) 1, (z : E) ≠ v → innerSL ℝ v (z : E) ≠ 1 := by
    intro z hz h
    apply hz
    have hz1 : ‖(z : E)‖ = 1 := by simp
    exact eq_of_inner_eq_one hz1 hv (by rwa [innerSL_apply_apply] at h)
  have cp : Continuous fun t : I => stereoToFun v (p t : E) :=
    continuousOn_stereoToFun.comp_continuous (continuous_subtype_val.comp p.continuous)
      (fun t => hU (p t) (hp t))
  have cq : Continuous fun t : I => stereoToFun v (q t : E) :=
    continuousOn_stereoToFun.comp_continuous (continuous_subtype_val.comp q.continuous)
      (fun t => hU (q t) (hq t))
  have hx : (x : E) ≠ v := by simpa using hp 0
  have hy : (y : E) ≠ v := by simpa using hp 1
  refine ⟨{
    toFun := fun s => stereoInvFun hv ((1 - (s.1 : ℝ)) • stereoToFun v (p s.2 : E) +
      (s.1 : ℝ) • stereoToFun v (q s.2 : E))
    continuous_toFun := by
      apply (continuous_stereoInvFun hv).comp
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (cp.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (cq.comp continuous_snd))
    map_zero_left := fun t => by
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero,
        Path.coe_toContinuousMap]
      exact stereo_left_inv hv (hp t)
    map_one_left := fun t => by
      simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add,
        Path.coe_toContinuousMap]
      exact stereo_left_inv hv (hq t)
    prop' := fun s t ht => by
      rcases ht with rfl | ht
      · simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Path.source]
        rw [← add_smul, sub_add_cancel, one_smul]
        exact stereo_left_inv hv hx
      · rw [Set.mem_singleton_iff] at ht
        subst ht
        simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Path.target]
        rw [← add_smul, sub_add_cancel, one_smul]
        exact stereo_left_inv hv hy }⟩

/-- The hat function centred at `k / N`. -/
def hat (N k : ℕ) (t : ℝ) : ℝ := max 0 (1 - |(N : ℝ) * t - k|)

theorem hat_nonneg (N k : ℕ) (t : ℝ) : 0 ≤ hat N k t := le_max_left _ _

theorem continuous_hat (N k : ℕ) : Continuous (hat N k) := by
  unfold hat
  fun_prop

theorem hat_eq_zero {N k : ℕ} {t : ℝ} (h : 1 ≤ |(N : ℝ) * t - k|) : hat N k t = 0 := by
  unfold hat
  apply max_eq_left
  linarith

theorem abs_lt_of_hat_ne_zero {N k : ℕ} {t : ℝ} (h : hat N k t ≠ 0) : |(N : ℝ) * t - k| < 1 := by
  by_contra h'
  push Not at h'
  exact h (hat_eq_zero h')

/-- Only the hats at `j = ⌊N t⌋` and `j + 1` are nonzero at `t ≥ 0`, and they add up to one. -/
theorem hat_split (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) :
    (∀ k : ℕ, k ≠ ⌊(N : ℝ) * t⌋₊ → k ≠ ⌊(N : ℝ) * t⌋₊ + 1 → hat N k t = 0) ∧
    hat N ⌊(N : ℝ) * t⌋₊ t + hat N (⌊(N : ℝ) * t⌋₊ + 1) t = 1 := by
  set j := ⌊(N : ℝ) * t⌋₊ with hj
  have hu0 : 0 ≤ (N : ℝ) * t := mul_nonneg (Nat.cast_nonneg N) ht0
  have h1 : (j : ℝ) ≤ N * t := Nat.floor_le hu0
  have h2 : (N : ℝ) * t < j + 1 := Nat.lt_floor_add_one _
  constructor
  · intro k hk1 hk2
    apply hat_eq_zero
    rcases lt_or_gt_of_ne hk1 with hk | hk
    · have hk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
      rw [abs_of_nonneg (show (0 : ℝ) ≤ N * t - k by linarith)]
      linarith
    · have hk' : (j : ℝ) + 2 ≤ k := by exact_mod_cast (show j + 2 ≤ k by omega)
      rw [abs_of_neg (show (N : ℝ) * t - k < 0 by linarith)]
      linarith
  · unfold hat
    push_cast
    rw [abs_of_nonneg (show (0 : ℝ) ≤ N * t - j by linarith),
      abs_of_nonpos (show (N : ℝ) * t - (j + 1) ≤ 0 by linarith),
      max_eq_right (show (0 : ℝ) ≤ 1 - (N * t - j) by linarith),
      max_eq_right (show (0 : ℝ) ≤ 1 - -(N * t - (j + 1)) by linarith)]
    ring

/-- The point of `g` at `k / N`, clamped to `[0, 1]`. -/
noncomputable def node (g : I → E) (N k : ℕ) : E := g (Set.projIcc 0 1 zero_le_one ((k : ℝ) / N))

/-- The piecewise-linear interpolation of the nodes. -/
noncomputable def lin (g : I → E) (N : ℕ) (t : ℝ) : E :=
  ∑ k ∈ Finset.range (N + 2), hat N k t • node g N k

theorem continuous_lin (g : I → E) (N : ℕ) : Continuous (lin g N) := by
  unfold lin
  exact continuous_finsetSum _ fun k _ => (continuous_hat N k).smul continuous_const

theorem lin_eq (g : I → E) (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    lin g N t = hat N ⌊(N : ℝ) * t⌋₊ t • node g N ⌊(N : ℝ) * t⌋₊ +
      hat N (⌊(N : ℝ) * t⌋₊ + 1) t • node g N (⌊(N : ℝ) * t⌋₊ + 1) := by
  have hjN : ⌊(N : ℝ) * t⌋₊ ≤ N := by
    apply Nat.floor_le_of_le
    calc (N : ℝ) * t ≤ N * 1 := by gcongr
      _ = N := mul_one _
  unfold lin
  rw [Finset.sum_eq_add ⌊(N : ℝ) * t⌋₊ (⌊(N : ℝ) * t⌋₊ + 1) (by omega)]
  · intro c _ hc
    rw [(hat_split N ht0).1 c hc.1 hc.2, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

theorem lin_zero (g : I → E) (N : ℕ) : lin g N 0 = g 0 := by
  rw [lin_eq g N le_rfl zero_le_one]
  have h0 : ⌊(N : ℝ) * 0⌋₊ = 0 := by simp
  rw [h0]
  have a : hat N 0 0 = 1 := by simp [hat]
  have b : hat N (0 + 1) 0 = 0 := by simp [hat]
  rw [a, b, one_smul, zero_smul, add_zero]
  simp [node]

theorem lin_one (g : I → E) {N : ℕ} (hN : 0 < N) : lin g N 1 = g 1 := by
  rw [lin_eq g N zero_le_one le_rfl]
  have h0 : ⌊(N : ℝ) * 1⌋₊ = N := by simp
  rw [h0]
  have a : hat N N 1 = 1 := by simp [hat]
  have b : hat N (N + 1) 1 = 0 := by simp [hat]
  rw [a, b, one_smul, zero_smul, add_zero]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp [node, div_self hN']

theorem dist_node_lt {N k : ℕ} (hN : 0 < N) (t : I) (h : hat N k t ≠ 0) :
    dist t (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / N)) < 1 / N := by
  have h1 := abs_lt_of_hat_ne_zero h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (t : ℝ) - k / N = ((N : ℝ) * t - k) / N := by field_simp
  calc dist t (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / N))
      = |(t : ℝ) - (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / N) : ℝ)| := by
        rw [Subtype.dist_eq, Real.dist_eq]
    _ = |(Set.projIcc (0 : ℝ) 1 zero_le_one (t : ℝ) : ℝ) -
          (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / N) : ℝ)| := by
        rw [Set.projIcc_val]
    _ ≤ |(t : ℝ) - k / N| := Set.abs_projIcc_sub_projIcc zero_le_one
    _ = |(N : ℝ) * t - k| / N := by rw [e, abs_div, abs_of_pos hN']
    _ < 1 / N := div_lt_div_of_pos_right h1 hN'

theorem norm_normalize {z : E} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

/-- The normalisation of a nonvanishing curve, as a path in the unit sphere. -/
noncomputable def nPath {x y : sphere (0 : E) 1} (f : I → E) (hf : Continuous f)
    (h0 : ∀ t, f t ≠ 0) (hx : ‖f 0‖⁻¹ • f 0 = x) (hy : ‖f 1‖⁻¹ • f 1 = y) : Path x y where
  toFun t := ⟨‖f t‖⁻¹ • f t, mem_sphere_zero_iff_norm.2 (norm_normalize (h0 t))⟩
  continuous_toFun :=
    (((continuous_norm.comp hf).inv₀ fun t => norm_ne_zero_iff.2 (h0 t)).smul hf).subtype_mk _
  source' := Subtype.ext hx
  target' := Subtype.ext hy

theorem nPath_apply {x y : sphere (0 : E) 1} (f : I → E) (hf : Continuous f)
    (h0 : ∀ t, f t ≠ 0) (hx : ‖f 0‖⁻¹ • f 0 = x) (hy : ‖f 1‖⁻¹ • f 1 = y) (t : I) :
    (nPath f hf h0 hx hy t : E) = ‖f t‖⁻¹ • f t := rfl

theorem finrank_span_pair_le (a b : E) :
    Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E)) ≤ 2 := by
  classical
  calc Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set E)) ≤ ({a, b} : Set E).toFinset.card :=
        finrank_span_le_card _
    _ ≤ 2 := by
        rw [Set.toFinset_insert, Set.toFinset_singleton]
        exact Finset.card_le_two

/-- Every path in the unit sphere is homotopic to a path that stays in finitely many planes through
the origin: normalise a piecewise-linear interpolation of it at the points `k / N`, with `N` so large
that the interpolation stays within `1 / 2` of the path. -/
theorem approx {x y : sphere (0 : E) 1} (γ : Path x y) :
    ∃ F : Finset (Submodule ℝ E), (∀ s ∈ F, Module.finrank ℝ s ≤ 2) ∧
      ∃ Γ : Path x y, γ.Homotopic Γ ∧ ∀ t, ∃ s ∈ F, (Γ t : E) ∈ s := by
  classical
  set g : I → E := fun t => (γ t : E) with hg
  have gc : Continuous g := continuous_subtype_val.comp γ.continuous
  have g1 : ∀ t, ‖g t‖ = 1 := fun t => by simp [hg]
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous gc) (1 / 2) (by norm_num)
  obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt hδ
  set N := n0 + 1 with hN
  have hN0 : 0 < N := Nat.succ_pos n0
  have hNδ : 1 / (N : ℝ) < δ := by
    rw [hN]
    push_cast
    exact hn0
  have close : ∀ t : I, ‖g t - lin g N t‖ ≤ 1 / 2 := by
    intro t
    have ht0 := t.2.1
    have ht1 := t.2.2
    obtain ⟨-, hsum⟩ := hat_split N ht0
    rw [lin_eq g N ht0 ht1]
    have key : ∀ k, hat N k t * ‖g t - node g N k‖ ≤ hat N k t * (1 / 2) := by
      intro k
      by_cases hk : hat N k t = 0
      · rw [hk, zero_mul, zero_mul]
      · apply mul_le_mul_of_nonneg_left _ (hat_nonneg N k t)
        have := hδg (lt_trans (dist_node_lt hN0 t hk) hNδ)
        rw [dist_eq_norm] at this
        exact this.le
    set j := ⌊(N : ℝ) * t⌋₊
    calc ‖g t - (hat N j t • node g N j + hat N (j + 1) t • node g N (j + 1))‖
        = ‖hat N j t • (g t - node g N j) + hat N (j + 1) t • (g t - node g N (j + 1))‖ := by
          congr 1
          rw [smul_sub, smul_sub]
          have e : g t = hat N j t • g t + hat N (j + 1) t • g t := by
            rw [← add_smul, hsum, one_smul]
          conv_lhs => rw [e]
          abel
      _ ≤ ‖hat N j t • (g t - node g N j)‖ + ‖hat N (j + 1) t • (g t - node g N (j + 1))‖ :=
          norm_add_le _ _
      _ = hat N j t * ‖g t - node g N j‖ + hat N (j + 1) t * ‖g t - node g N (j + 1)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hat_nonneg _ _ _),
            Real.norm_of_nonneg (hat_nonneg _ _ _)]
      _ ≤ hat N j t * (1 / 2) + hat N (j + 1) t * (1 / 2) := add_le_add (key j) (key (j + 1))
      _ = 1 / 2 := by rw [← add_mul, hsum, one_mul]
  have nz : ∀ s t : I, (1 - (s : ℝ)) • g t + (s : ℝ) • lin g N t ≠ 0 := by
    intro s t h0
    have hle : ‖(1 - (s : ℝ)) • g t + (s : ℝ) • lin g N t - g t‖ ≤ 1 / 2 := by
      have e : (1 - (s : ℝ)) • g t + (s : ℝ) • lin g N t - g t = (s : ℝ) • (lin g N t - g t) := by
        rw [smul_sub, sub_smul, one_smul]
        abel
      rw [e, norm_smul, Real.norm_of_nonneg s.2.1, norm_sub_rev]
      calc (s : ℝ) * ‖g t - lin g N t‖ ≤ 1 * (1 / 2) :=
            mul_le_mul s.2.2 (close t) (norm_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    rw [h0, zero_sub, norm_neg, g1] at hle
    norm_num at hle
  have linc : Continuous fun t : I => lin g N t := (continuous_lin g N).comp continuous_subtype_val
  have linnz : ∀ t : I, lin g N t ≠ 0 := by
    intro t
    have := nz 1 t
    simpa using this
  have hx0 : ‖lin g N (0 : I)‖⁻¹ • lin g N (0 : I) = x := by
    rw [Set.Icc.coe_zero, lin_zero, g1, inv_one, one_smul, hg]
    simp
  have hy1 : ‖lin g N (1 : I)‖⁻¹ • lin g N (1 : I) = y := by
    rw [Set.Icc.coe_one, lin_one g hN0, g1, inv_one, one_smul, hg]
    simp
  set Γ : Path x y := nPath (fun t : I => lin g N t) linc linnz hx0 hy1 with hΓ
  refine ⟨(Finset.range (N + 1)).image
      (fun j => Submodule.span ℝ ({node g N j, node g N (j + 1)} : Set E)), ?_, Γ, ?_, ?_⟩
  · intro s hs
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
    exact finrank_span_pair_le _ _
  · have hc : Continuous fun s : I × I => (1 - (s.1 : ℝ)) • g s.2 + (s.1 : ℝ) • lin g N s.2 := by
      have h1 : Continuous fun s : I × I => (s.1 : ℝ) := continuous_subtype_val.comp continuous_fst
      have h2 : Continuous fun s : I × I => g s.2 := gc.comp continuous_snd
      have h3 : Continuous fun s : I × I => lin g N s.2 := linc.comp continuous_snd
      exact ((continuous_const.sub h1).smul h2).add (h1.smul h3)
    refine ⟨{
      toFun := fun s => ⟨‖(1 - (s.1 : ℝ)) • g s.2 + (s.1 : ℝ) • lin g N s.2‖⁻¹ •
          ((1 - (s.1 : ℝ)) • g s.2 + (s.1 : ℝ) • lin g N s.2),
        mem_sphere_zero_iff_norm.2 (norm_normalize (nz s.1 s.2))⟩
      continuous_toFun :=
        (((continuous_norm.comp hc).inv₀ fun s => norm_ne_zero_iff.2 (nz s.1 s.2)).smul hc).subtype_mk _
      map_zero_left := fun t => by
        apply Subtype.ext
        show ‖(1 - ((0 : I) : ℝ)) • g t + ((0 : I) : ℝ) • lin g N t‖⁻¹ •
            ((1 - ((0 : I) : ℝ)) • g t + ((0 : I) : ℝ) • lin g N t) = g t
        rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, g1, inv_one, one_smul]
      map_one_left := fun t => by
        apply Subtype.ext
        simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add,
          Path.coe_toContinuousMap, hΓ, nPath_apply]
      prop' := fun s t ht => by
        apply Subtype.ext
        rcases ht with rfl | ht
        · simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Set.Icc.coe_zero, lin_zero]
          rw [← add_smul, sub_add_cancel, one_smul, g1, inv_one, one_smul]
        · rw [Set.mem_singleton_iff] at ht
          subst ht
          simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Set.Icc.coe_one, lin_one g hN0]
          rw [← add_smul, sub_add_cancel, one_smul, g1, inv_one, one_smul] }⟩
  · intro t
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hjN : ⌊(N : ℝ) * t⌋₊ ≤ N := by
      apply Nat.floor_le_of_le
      calc (N : ℝ) * t ≤ N * 1 := by gcongr
        _ = N := mul_one _
    refine ⟨Submodule.span ℝ ({node g N ⌊(N : ℝ) * t⌋₊, node g N (⌊(N : ℝ) * t⌋₊ + 1)} : Set E),
      Finset.mem_image.2 ⟨_, Finset.mem_range.2 (by omega), rfl⟩, ?_⟩
    rw [hΓ, nPath_apply, lin_eq g N ht0 ht1]
    apply Submodule.smul_mem
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end general

/-- Finitely many subspaces of dimension at most two do not cover the unit sphere of a space of
dimension at least three: they have measure zero. -/
theorem exists_unit_not_mem (m : ℕ) (hm : 3 ≤ m)
    (F : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin m)))) (hF : ∀ s ∈ F, Module.finrank ℝ s ≤ 2) :
    ∃ v : EuclideanSpace ℝ (Fin m), ‖v‖ = 1 ∧ ∀ s ∈ F, v ∉ s := by
  classical
  have hF' : ∀ s ∈ insert ⊥ F, Module.finrank ℝ s ≤ 2 := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · rw [finrank_bot]
      omega
    · exact hF s hs
  have hne : ∀ s ∈ insert ⊥ F, s ≠ ⊤ := by
    intro s hs htop
    have := hF' s hs
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at this
    omega
  have h0 : MeasureTheory.volume (⋃ s ∈ insert ⊥ F, (s : Set (EuclideanSpace ℝ (Fin m)))) = 0 := by
    refine le_antisymm ?_ (by positivity)
    calc MeasureTheory.volume (⋃ s ∈ insert ⊥ F, (s : Set (EuclideanSpace ℝ (Fin m))))
        ≤ ∑ s ∈ insert ⊥ F, MeasureTheory.volume (s : Set (EuclideanSpace ℝ (Fin m))) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = 0 := Finset.sum_eq_zero fun s hs =>
          MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume s (hne s hs)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ ⋃ s ∈ insert ⊥ F, (s : Set (EuclideanSpace ℝ (Fin m))) := by
    by_contra h
    push Not at h
    have huniv : (⋃ s ∈ insert ⊥ F, (s : Set (EuclideanSpace ℝ (Fin m)))) = univ :=
      eq_univ_of_forall h
    rw [huniv] at h0
    exact (isOpen_univ.measure_ne_zero MeasureTheory.volume univ_nonempty) h0
  simp only [mem_iUnion, SetLike.mem_coe, not_exists] at hw
  have hw0 : w ≠ 0 := fun h => hw ⊥ (Finset.mem_insert_self _ _) (h ▸ Submodule.zero_mem _)
  refine ⟨‖w‖⁻¹ • w, norm_normalize hw0, fun s hs hv => ?_⟩
  apply hw s (Finset.mem_insert_of_mem hs)
  have := Submodule.smul_mem s ‖w‖ hv
  rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_smul] at this

/-- The unit sphere of `ℝ^m` is simply connected for `m ≥ 3`. -/
theorem sphere_simplyConnected (m : ℕ) (hm : 3 ≤ m) :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨?_, fun {x y} p q => ?_⟩
  · have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin m)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (show 1 < m by omega)
    exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere h 0 zero_le_one)
  · obtain ⟨F1, hF1, Γ1, h1, hΓ1⟩ := approx p
    obtain ⟨F2, hF2, Γ2, h2, hΓ2⟩ := approx q
    classical
    obtain ⟨v, hv, hvF⟩ := exists_unit_not_mem m hm (F1 ∪ F2) (by
      intro s hs
      rcases Finset.mem_union.1 hs with hs | hs
      · exact hF1 s hs
      · exact hF2 s hs)
    have a1 : ∀ t, (Γ1 t : EuclideanSpace ℝ (Fin m)) ≠ v := by
      intro t h
      obtain ⟨s, hs, hts⟩ := hΓ1 t
      exact hvF s (Finset.mem_union_left _ hs) (h ▸ hts)
    have a2 : ∀ t, (Γ2 t : EuclideanSpace ℝ (Fin m)) ≠ v := by
      intro t h
      obtain ⟨s, hs, hts⟩ := hΓ2 t
      exact hvF s (Finset.mem_union_right _ hs) (h ▸ hts)
    exact h1.trans ((homotopic_of_avoid hv Γ1 Γ2 a1 a2).trans h2.symm)

end OMASphereSC

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1.H1 :=
  fun n hn => OMASphereSC.sphere_simplyConnected (n + 1) (by omega)
