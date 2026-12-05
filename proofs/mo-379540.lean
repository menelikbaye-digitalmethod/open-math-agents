import OMAStatements.S_mo_379540

/-!
# Proof of mo-379540: L^2 uniform integrability in terms of Fourier coefficients
-/

namespace OMA.Proof_mo379540

open scoped Topology ENNReal NNReal
open MeasureTheory Filter AddCircle

noncomputable section

private abbrev h1 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

private abbrev μ : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle 1 h1

private abbrev fc (u : Lp ℂ 2 μ) (k : ℤ) : ℂ := @fourierCoeff 1 h1 ℂ _ _ (u : AddCircle (1 : ℝ) → ℂ) k

private lemma repr_eq_fc (u : Lp ℂ 2 μ) (k : ℤ) :
    (@fourierBasis 1 h1).repr u k = fc u k :=
  fourierBasis_repr u k

private def tail (u : Lp ℂ 2 μ) (N : ℕ) : ℝ :=
  ∑' k : ℤ, if N ≤ k.natAbs then ‖fc u k‖ ^ 2 else 0

private def modeSet (N : ℕ) : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)

private lemma mem_modeSet_iff {N : ℕ} {k : ℤ} : k ∈ modeSet N ↔ k.natAbs < N := by
  simp only [modeSet, Finset.mem_Ioo]
  omega

private def proj (N : ℕ) (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ∑ k ∈ modeSet N, fc u k • @fourierBasis 1 h1 k

private lemma summable_sq_fc (u : Lp ℂ 2 μ) : Summable (fun k : ℤ => ‖fc u k‖ ^ 2) := by
  have h := (lp.memℓp ((@fourierBasis 1 h1).repr u)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, repr_eq_fc] using h

private lemma summable_tail (u : Lp ℂ 2 μ) (N : ℕ) :
    Summable (fun k : ℤ => if N ≤ k.natAbs then ‖fc u k‖ ^ 2 else 0) :=
  (summable_sq_fc u).of_nonneg_of_le (fun k => by split_ifs <;> positivity)
    (fun k => by split_ifs <;> [exact le_rfl; exact sq_nonneg _])

private lemma tail_nonneg (u : Lp ℂ 2 μ) (N : ℕ) : 0 ≤ tail u N :=
  tsum_nonneg fun k => by split_ifs <;> positivity

private lemma tsum_sq_fc_eq_norm_sq (u : Lp ℂ 2 μ) :
    ∑' k : ℤ, ‖fc u k‖ ^ 2 = ‖u‖ ^ 2 := by
  have h1' : ‖(@fourierBasis 1 h1).repr u‖ ^ (2 : ℝ≥0∞).toReal =
      ∑' k : ℤ, ‖(@fourierBasis 1 h1).repr u k‖ ^ (2 : ℝ≥0∞).toReal :=
    lp.norm_rpow_eq_tsum (by norm_num) ((@fourierBasis 1 h1).repr u)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    repr_eq_fc] at h1'
  exact h1'.symm

private lemma repr_sub_proj (u : Lp ℂ 2 μ) (N : ℕ) (j : ℤ) :
    (@fourierBasis 1 h1).repr (u - proj N u) j = if N ≤ j.natAbs then fc u j else 0 := by
  have hsingle : ∀ k : ℤ, (@fourierBasis 1 h1).repr (@fourierBasis 1 h1 k) j =
      if k = j then 1 else 0 := fun k => by
    rw [HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]
    simp [eq_comm]
  have hproj : (@fourierBasis 1 h1).repr (proj N u) j =
      if j.natAbs < N then fc u j else 0 := by
    simp only [proj, map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hsingle]
    have hsum : (∑ k ∈ modeSet N, fc u k * if k = j then (1 : ℂ) else 0) =
        ∑ k ∈ modeSet N, if k = j then fc u j else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hkj
      · subst hkj; simp
      · simp
    simp only [hsum, Finset.sum_ite_eq', mem_modeSet_iff]
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_eq_fc, hproj]
  split_ifs with h1' h2'
  · omega
  · exact sub_self _
  · exact sub_zero _
  · omega

private lemma norm_sub_proj_sq (u : Lp ℂ 2 μ) (N : ℕ) :
    ‖u - proj N u‖ ^ 2 = tail u N := by
  rw [← tsum_sq_fc_eq_norm_sq (u - proj N u)]
  refine tsum_congr fun j => ?_
  rw [← repr_eq_fc (u - proj N u) j, repr_sub_proj]
  split_ifs <;> simp

private lemma tail_le_norm_sq (u : Lp ℂ 2 μ) (N : ℕ) : tail u N ≤ ‖u‖ ^ 2 := by
  rw [tail, ← tsum_sq_fc_eq_norm_sq u]
  exact (summable_tail u N).tsum_le_tsum
    (fun k => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) (summable_sq_fc u)

private lemma tail_antitone (u : Lp ℂ 2 μ) {M N : ℕ} (hMN : M ≤ N) : tail u N ≤ tail u M := by
  refine (summable_tail u N).tsum_le_tsum (fun k => ?_) (summable_tail u M)
  split_ifs with hN hM
  · exact le_rfl
  · omega
  · exact sq_nonneg _
  · exact le_rfl

private lemma tail_add_le (u v : Lp ℂ 2 μ) (N : ℕ) :
    tail (u + v) N ≤ 2 * tail u N + 2 * tail v N := by
  rw [← norm_sub_proj_sq (u + v) N, ← norm_sub_proj_sq u N, ← norm_sub_proj_sq v N]
  have hlin : (u + v) - proj N (u + v) = (u - proj N u) + (v - proj N v) := by
    simp only [proj]
    have hadd : ∀ k : ℤ, fc (u + v) k = fc u k + fc v k := fun k => by
      rw [← repr_eq_fc (u + v) k, map_add, lp.coeFn_add, Pi.add_apply, repr_eq_fc, repr_eq_fc]
    simp_rw [hadd, add_smul, Finset.sum_add_distrib]
    abel
  rw [hlin]
  have htr : ‖(u - proj N u) + (v - proj N v)‖ ≤ ‖u - proj N u‖ + ‖v - proj N v‖ :=
    norm_add_le _ _
  have hsq : (‖u - proj N u‖ + ‖v - proj N v‖) ^ 2 ≤
      2 * ‖u - proj N u‖ ^ 2 + 2 * ‖v - proj N v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u - proj N u‖ - ‖v - proj N v‖)]
  calc
    ‖(u - proj N u) + (v - proj N v)‖ ^ 2 ≤ (‖u - proj N u‖ + ‖v - proj N v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htr 2
    _ ≤ 2 * ‖u - proj N u‖ ^ 2 + 2 * ‖v - proj N v‖ ^ 2 := hsq

private lemma tail_eq_norm_sq_sub_sum (u : Lp ℂ 2 μ) (N : ℕ) :
    tail u N = ‖u‖ ^ 2 - ∑ k ∈ modeSet N, ‖fc u k‖ ^ 2 := by
  have hfin : (∑' k : ℤ, if k ∈ modeSet N then ‖fc u k‖ ^ 2 else 0) =
      ∑ k ∈ modeSet N, ‖fc u k‖ ^ 2 := by
    rw [tsum_eq_sum (s := modeSet N) (fun k hk => if_neg hk)]
    exact Finset.sum_congr rfl fun k hk => if_pos hk
  have hs1 : Summable (fun k : ℤ => if k ∈ modeSet N then ‖fc u k‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero fun k hk => if_neg hk
  have hadd := hs1.tsum_add (summable_tail u N)
  have hcongr : (∑' k : ℤ, ((if k ∈ modeSet N then ‖fc u k‖ ^ 2 else 0) +
      if N ≤ k.natAbs then ‖fc u k‖ ^ 2 else 0)) = ‖u‖ ^ 2 := by
    rw [← tsum_sq_fc_eq_norm_sq u]
    refine tsum_congr fun k => ?_
    simp only [mem_modeSet_iff]
    split_ifs with h1' h2'
    · omega
    · exact add_zero _
    · exact zero_add _
    · omega
  rw [hcongr, hfin] at hadd
  unfold tail
  linarith

private lemma tendsto_tail_zero (u : Lp ℂ 2 μ) :
    Tendsto (fun N : ℕ => tail u N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhas : HasSum (fun k : ℤ => ‖fc u k‖ ^ 2) (‖u‖ ^ 2) := by
    rw [← tsum_sq_fc_eq_norm_sq u]
    exact (summable_sq_fc u).hasSum
  have hhas_atTop : Tendsto (fun s : Finset ℤ => ∑ k ∈ s, ‖fc u k‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
    simpa [HasSum] using hhas
  rw [Metric.tendsto_atTop] at hhas_atTop
  obtain ⟨s, hs⟩ := hhas_atTop ε hε
  refine ⟨1 + s.sup Int.natAbs, fun N hN => ?_⟩
  have hs_sub : s ⊆ modeSet N := fun k hk => by
    rw [mem_modeSet_iff]
    exact Nat.lt_of_le_of_lt (Finset.le_sup hk) (by omega)
  have hsum_le : ∑ k ∈ s, ‖fc u k‖ ^ 2 ≤ ∑ k ∈ modeSet N, ‖fc u k‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => sq_nonneg _
  have hle_norm : ∑ k ∈ s, ‖fc u k‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← tsum_sq_fc_eq_norm_sq u]
    exact (summable_sq_fc u).sum_le_tsum s (fun _ _ => sq_nonneg _)
  have hs' := hs s le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hle_norm)] at hs'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tail_nonneg u N), tail_eq_norm_sq_sub_sum]
  linarith

private lemma fc_norm_le_norm (u : Lp ℂ 2 μ) (k : ℤ) : ‖fc u k‖ ≤ ‖u‖ := by
  have h1' : ‖fc u k‖ ^ 2 ≤ ∑' j : ℤ, ‖fc u j‖ ^ 2 :=
    (summable_sq_fc u).le_tsum k (fun _ _ => sq_nonneg _)
  rw [tsum_sq_fc_eq_norm_sq] at h1'
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1'

private lemma part1 (f : ℕ → Lp ℂ 2 μ) (hf_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖f n‖ ≤ C) :
    IsCompact (closure (Set.range f)) ↔
      Tendsto (fun N : ℕ => ⨆ n : ℕ, tail (f n) N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hC0 : ∀ n : ℕ, ‖f n‖ ≤ max C 0 := fun n => (hC n).trans (le_max_left _ _)
  have htail_bdd : ∀ N : ℕ, BddAbove (Set.range fun n : ℕ => tail (f n) N) := fun N =>
    ⟨(max C 0) ^ 2, by
      rintro _ ⟨n, rfl⟩
      exact (tail_le_norm_sq (f n) N).trans (pow_le_pow_left₀ (norm_nonneg _) (hC0 n) 2)⟩
  have hsup_nonneg : ∀ N : ℕ, 0 ≤ ⨆ n : ℕ, tail (f n) N := fun N =>
    (tail_nonneg (f 0) N).trans (le_ciSup (htail_bdd N) 0)
  constructor
  · intro hcomp
    have htb : TotallyBounded (Set.range f) := hcomp.totallyBounded.subset subset_closure
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < Real.sqrt (ε / 8) := Real.sqrt_pos.2 (by positivity)
    obtain ⟨t, htfin_set, htcov⟩ := Metric.totallyBounded_iff.1 htb (Real.sqrt (ε / 8)) hδ
    let tf : Finset (Lp ℂ 2 μ) := htfin_set.toFinset
    have htfin : ∀ u ∈ tf, ∃ N_u : ℕ, tail u N_u < ε / 8 := fun u _ => by
      have hu := Metric.tendsto_atTop.1 (tendsto_tail_zero u) (ε / 8) (by positivity)
      obtain ⟨N_u, hN_u⟩ := hu
      refine ⟨N_u, ?_⟩
      have h0 := hN_u N_u le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tail_nonneg u N_u)] at h0
      exact h0
    choose N_of hN_of using htfin
    let N₀ : ℕ := tf.attach.sup (fun u => N_of u.1 u.2)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsup_nonneg N)]
    have hle_half : (⨆ n : ℕ, tail (f n) N) ≤ ε / 2 := by
      refine ciSup_le fun n => ?_
      obtain ⟨u, hut, hdist⟩ := Set.mem_iUnion₂.1 (htcov (Set.mem_range_self n))
      have hut' : u ∈ tf := htfin_set.mem_toFinset.2 hut
      rw [Metric.mem_ball, dist_eq_norm] at hdist
      have h1' : tail (f n) N ≤ 2 * tail (f n - u) N + 2 * tail u N := by
        have hsum : f n = (f n - u) + u := by abel
        conv_lhs => rw [hsum]
        exact tail_add_le _ _ N
      have h2' : tail (f n - u) N ≤ ‖f n - u‖ ^ 2 := tail_le_norm_sq _ _
      have h3' : ‖f n - u‖ ^ 2 < (Real.sqrt (ε / 8)) ^ 2 :=
        pow_lt_pow_left₀ hdist (norm_nonneg _) (by norm_num)
      rw [Real.sq_sqrt (by positivity)] at h3'
      have h4' : tail u N ≤ tail u (N_of u hut') :=
        tail_antitone u ((Finset.le_sup (Finset.mem_attach tf ⟨u, hut'⟩)).trans hN)
      have h5' := hN_of u hut'
      linarith
    linarith
  · intro htend
    have htb : TotallyBounded (Set.range f) := by
      rw [Metric.totallyBounded_iff]
      intro ε hε
      have htend' := Metric.tendsto_atTop.1 htend ((ε / 4) ^ 2) (by positivity)
      obtain ⟨N, hN⟩ := htend'
      have hsupN : (⨆ n : ℕ, tail (f n) N) < (ε / 4) ^ 2 := by
        have h0 := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsup_nonneg N)] at h0
        exact h0
      have htailN : ∀ n : ℕ, ‖f n - proj N (f n)‖ < ε / 4 := fun n => by
        have hsq : ‖f n - proj N (f n)‖ ^ 2 < (ε / 4) ^ 2 := by
          rw [norm_sub_proj_sq]
          exact (le_ciSup (htail_bdd N) n).trans_lt hsupN
        nlinarith [norm_nonneg (f n - proj N (f n))]
      let φ : (modeSet N → ℂ) → Lp ℂ 2 μ :=
        fun c => ∑ k : modeSet N, c k • @fourierBasis 1 h1 k.1
      have hφ_cont : Continuous φ :=
        continuous_finsetSum Finset.univ fun k _ => (continuous_apply k).smul continuous_const
      let K : Set (modeSet N → ℂ) := Metric.closedBall 0 (max C 0)
      have hK_comp : IsCompact K := isCompact_closedBall 0 (max C 0)
      have hφK_tb : TotallyBounded (φ '' K) := (hK_comp.image hφ_cont).totallyBounded
      obtain ⟨t, ht_fin, htcov⟩ := Metric.totallyBounded_iff.1 hφK_tb (ε / 2) (by positivity)
      refine ⟨t, ht_fin, ?_⟩
      rintro _ ⟨n, rfl⟩
      let cn : modeSet N → ℂ := fun k => fc (f n) k.1
      have hcn_mem : cn ∈ K := by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right C 0)]
        intro k
        exact (fc_norm_le_norm (f n) k.1).trans (hC0 n)
      have hφcn_eq : φ cn = proj N (f n) := by
        simp only [φ, cn, proj]
        rw [← Finset.sum_attach (modeSet N) fun k => fc (f n) k • @fourierBasis 1 h1 k]
        rfl
      obtain ⟨y, hyt, hydist⟩ := Set.mem_iUnion₂.1 (htcov ⟨cn, hcn_mem, hφcn_eq⟩)
      rw [Metric.mem_ball] at hydist
      refine Set.mem_iUnion₂.2 ⟨y, hyt, ?_⟩
      rw [Metric.mem_ball]
      have htri : dist (f n) y ≤ dist (f n) (proj N (f n)) + dist (proj N (f n)) y :=
        dist_triangle _ _ _
      have hdist1 : dist (f n) (proj N (f n)) < ε / 4 := by
        rw [dist_eq_norm]
        exact htailN n
      linarith
    exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩

private lemma lp_eLpNorm_eq_ofReal_norm (u : Lp ℂ 2 μ) :
    eLpNorm (u : AddCircle (1 : ℝ) → ℂ) 2 μ = ENNReal.ofReal ‖u‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]

private lemma part2 (f : ℕ → Lp ℂ 2 μ) (hf_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖f n‖ ≤ C)
    (g : AddCircle (1 : ℝ) → ℂ)
    (hg : ∀ᵐ t ∂μ, Tendsto (fun n : ℕ => (f n : AddCircle (1 : ℝ) → ℂ) t) atTop (𝓝 (g t))) :
    UniformIntegrable (fun n : ℕ => (f n : AddCircle (1 : ℝ) → ℂ)) 2 μ ↔
      Tendsto (fun N : ℕ => ⨆ n : ℕ, tail (f n) N) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC⟩ := hf_bdd
  have hC0 : ∀ n : ℕ, ‖f n‖ ≤ max C 0 := fun n => (hC n).trans (le_max_left _ _)
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n : AddCircle (1 : ℝ) → ℂ) μ :=
    fun n => Lp.aestronglyMeasurable (f n)
  let Cnn : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hf_eLp : ∀ n : ℕ, eLpNorm (f n : AddCircle (1 : ℝ) → ℂ) 2 μ ≤ (Cnn : ℝ≥0∞) :=
    fun n => by
      calc
        eLpNorm (f n : AddCircle (1 : ℝ) → ℂ) 2 μ = ENNReal.ofReal ‖f n‖ :=
          lp_eLpNorm_eq_ofReal_norm (f n)
        _ ≤ ENNReal.ofReal (max C 0) := ENNReal.ofReal_le_ofReal (hC0 n)
        _ = (Cnn : ℝ≥0∞) := by rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have hg_meas : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hf_meas hg
  have hg_eLp : eLpNorm g 2 μ ≤ (Cnn : ℝ≥0∞) :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hf_eLp) hf_meas hg
  have hg_memLp : MemLp g 2 μ :=
    ⟨hg_meas, lt_of_le_of_lt hg_eLp ENNReal.coe_lt_top⟩
  let gLp : Lp ℂ 2 μ := hg_memLp.toLp g
  have h_norm_eq : ∀ n : ℕ, ENNReal.ofReal ‖f n - gLp‖ =
      eLpNorm ((f n : AddCircle (1 : ℝ) → ℂ) - g) 2 μ := fun n => by
    rw [← lp_eLpNorm_eq_ofReal_norm]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (f n) gLp, hg_memLp.coeFn_toLp] with t ht1 ht2
    rw [ht1, Pi.sub_apply, Pi.sub_apply]
    change (f n : AddCircle (1 : ℝ) → ℂ) t - (gLp : AddCircle (1 : ℝ) → ℂ) t =
      (f n : AddCircle (1 : ℝ) → ℂ) t - g t
    rw [ht2]
  have h_tendsto_iff : Tendsto f atTop (𝓝 gLp) ↔
      Tendsto (fun n : ℕ => eLpNorm ((f n : AddCircle (1 : ℝ) → ℂ) - g) 2 μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    constructor
    · intro h
      rw [ENNReal.tendsto_atTop_zero]
      intro ε hε
      rcases eq_or_ne ε ⊤ with rfl | hεtop
      · exact ⟨0, fun _ _ => le_top⟩
      · obtain ⟨N, hN⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' hεtop)
        refine ⟨N, fun n hn => ?_⟩
        rw [← h_norm_eq n]
        have hlt : ‖f n - gLp‖ < ε.toReal := by simpa [dist_eq_norm] using hN n hn
        exact (ENNReal.ofReal_le_ofReal hlt.le).trans_eq (ENNReal.ofReal_toReal hεtop)
    · intro h ε hε
      rw [ENNReal.tendsto_atTop_zero] at h
      obtain ⟨N, hN⟩ := h (ENNReal.ofReal (ε / 2)) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      have hle := hN n hn
      rw [← h_norm_eq n, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
      rw [dist_eq_norm]
      linarith
  constructor
  · intro hUI
    have htend_eLp : Tendsto (fun n : ℕ => eLpNorm ((f n : AddCircle (1 : ℝ) → ℂ) - g) 2 μ)
        atTop (𝓝 0) :=
      tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by norm_num) hf_meas hg_memLp hUI.unifIntegrable hg
    have htend_Lp : Tendsto f atTop (𝓝 gLp) := h_tendsto_iff.2 htend_eLp
    have htb : TotallyBounded (Set.range f) := by
      rw [Metric.totallyBounded_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend_Lp ε hε
      let t : Finset (Lp ℂ 2 μ) := insert gLp ((Finset.range N).image f)
      refine ⟨(t : Set (Lp ℂ 2 μ)), t.finite_toSet, ?_⟩
      rintro _ ⟨n, rfl⟩
      by_cases hn : n < N
      · refine Set.mem_iUnion₂.2 ⟨f n, Finset.mem_coe.2
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_range.2 hn))), ?_⟩
        simp [hε]
      · refine Set.mem_iUnion₂.2 ⟨gLp, Finset.mem_coe.2 (Finset.mem_insert_self _ _), ?_⟩
        exact Metric.mem_ball.2 (hN n (Nat.le_of_not_lt hn))
    have hcomp : IsCompact (closure (Set.range f)) :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩
    exact (part1 f ⟨C, hC⟩).1 hcomp
  · intro htail
    have hcomp : IsCompact (closure (Set.range f)) := (part1 f ⟨C, hC⟩).2 htail
    have htend_Lp : Tendsto f atTop (𝓝 gLp) := by
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      obtain ⟨ε, hε, hnot⟩ := hnot
      choose next hnext_ge hnext_dist using hnot
      let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ k => next (k + 1))
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
        dsimp [φ]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnext_ge (φ k + 1))
      have hφ_dist : ∀ k : ℕ, ε ≤ dist (f (φ k)) gLp := fun k => by
        cases k with
        | zero => exact hnext_dist 0
        | succ k => exact hnext_dist (φ k + 1)
      obtain ⟨hLp, _, ψ, hψ_mono, hψ_tend⟩ :=
        hcomp.tendsto_subseq (fun k => subset_closure (Set.mem_range_self (φ k)))
      have h_sub_eLp : Tendsto
          (fun k : ℕ => eLpNorm ((f (φ (ψ k)) : AddCircle (1 : ℝ) → ℂ) - (hLp : AddCircle (1 : ℝ) → ℂ)) 2 μ)
          atTop (𝓝 0) := by
        rw [ENNReal.tendsto_atTop_zero]
        intro δ hδ
        rcases eq_or_ne δ ⊤ with rfl | hδtop
        · exact ⟨0, fun _ _ => le_top⟩
        · obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hψ_tend δ.toReal (ENNReal.toReal_pos hδ.ne' hδtop)
          refine ⟨K, fun k hk => ?_⟩
          have h1' : eLpNorm ((f (φ (ψ k)) : AddCircle (1 : ℝ) → ℂ) - (hLp : AddCircle (1 : ℝ) → ℂ)) 2 μ =
              ENNReal.ofReal ‖f (φ (ψ k)) - hLp‖ := by
            rw [← lp_eLpNorm_eq_ofReal_norm]
            refine eLpNorm_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (f (φ (ψ k))) hLp] with t ht
            exact ht.symm
          rw [h1']
          have hlt : ‖f (φ (ψ k)) - hLp‖ < δ.toReal := by simpa [dist_eq_norm] using hK k hk
          exact (ENNReal.ofReal_le_ofReal hlt.le).trans_eq (ENNReal.ofReal_toReal hδtop)
      have h_inMeas : TendstoInMeasure μ (fun k : ℕ => (f (φ (ψ k)) : AddCircle (1 : ℝ) → ℂ))
          atTop (hLp : AddCircle (1 : ℝ) → ℂ) :=
        tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (fun k => hf_meas _)
          (Lp.aestronglyMeasurable hLp) h_sub_eLp
      obtain ⟨χ, hχ_mono, hχ_ae⟩ := h_inMeas.exists_seq_tendsto_ae
      have h_ae_eq : (hLp : AddCircle (1 : ℝ) → ℂ) =ᵐ[μ] (gLp : AddCircle (1 : ℝ) → ℂ) := by
        have hg_sub : ∀ᵐ t ∂μ,
            Tendsto (fun k : ℕ => (f (φ (ψ (χ k))) : AddCircle (1 : ℝ) → ℂ) t) atTop (𝓝 (g t)) := by
          filter_upwards [hg] with t ht
          exact ht.comp ((hφ_mono.comp (hψ_mono.comp hχ_mono)).tendsto_atTop)
        filter_upwards [hχ_ae, hg_sub, hg_memLp.coeFn_toLp] with t ht1 ht2 ht3
        rw [tendsto_nhds_unique ht1 ht2, ht3]
      have hh_eq : hLp = gLp := Lp.ext h_ae_eq
      rw [hh_eq] at hψ_tend
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hψ_tend ε hε
      exact absurd (hK K le_rfl) (not_lt.2 (hφ_dist (ψ K)))
    have htend_eLp : Tendsto (fun n : ℕ => eLpNorm ((f n : AddCircle (1 : ℝ) → ℂ) - g) 2 μ)
        atTop (𝓝 0) := h_tendsto_iff.1 htend_Lp
    have hunif : UnifIntegrable (fun n : ℕ => (f n : AddCircle (1 : ℝ) → ℂ)) 2 μ :=
      unifIntegrable_of_tendsto_Lp (by norm_num) (by norm_num)
        (fun n => Lp.memLp (f n)) hg_memLp htend_eLp
    exact ⟨hf_meas, hunif, Cnn, hf_eLp⟩

end

end OMA.Proof_mo379540

theorem OMA.solution : type_of% @OMA.S_mo_379540.main := by
  intro h1 μ f hf_bdd
  exact ⟨OMA.Proof_mo379540.part1 f hf_bdd, OMA.Proof_mo379540.part2 f hf_bdd⟩
