import OMAStatements.S_arxiv_2504_04778

namespace OMA.S_arxiv_2504_04778

open Function Set Filter
open scoped Topology

private noncomputable def ω : ℂ := Complex.exp Complex.I

private lemma norm_ω : ‖ω‖ = 1 := by
  simpa [ω] using Complex.norm_exp_ofReal_mul_I 1

private lemma ω_pow_ne_one {k : ℕ} (hk : 0 < k) : ω ^ k ≠ 1 := by
  intro h
  rw [ω, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h1 : ((k : ℂ) - (n : ℂ) * (2 * Real.pi)) * Complex.I = 0 := by
    linear_combination hn
  have h2 : (k : ℂ) = (n : ℂ) * (2 * Real.pi) :=
    sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hI)
  have hre := congrArg Complex.re h2
  simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero,
    sub_zero, zero_mul] at hre
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Int.cast_zero, zero_mul, Nat.cast_eq_zero] at hre
    omega
  · let q : ℚ := (k : ℚ) / (2 * (n : ℚ))
    have hpi : (q : ℝ) = Real.pi := by
      have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
      simp only [q, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast]
      field_simp [hn_ne]
      linarith
    exact irrational_pi ⟨q, hpi⟩

private noncomputable def L0 : Phase →ₗ[ℝ] Phase := (1 / 2 : ℝ) • LinearMap.id

private noncomputable def L1 : Phase →ₗ[ℝ] Phase where
  toFun p := (ω * p.1, -p.2)
  map_add' p q := by
    ext
    · simp [mul_add]
    · dsimp only [Prod.snd_add]; ring
  map_smul' r p := by
    ext
    · simp only [Prod.smul_fst, Complex.real_smul, RingHom.id_apply]
      ring
    · simp

private lemma L1_dist (p q : Phase) : dist (L1 p) (L1 q) = dist p q := by
  rw [Prod.dist_eq, Prod.dist_eq]
  congr 1
  · rw [dist_eq_norm, dist_eq_norm]
    change ‖ω * p.1 - ω * q.1‖ = ‖p.1 - q.1‖
    rw [← mul_sub, norm_mul, norm_ω, one_mul]
  · rw [dist_eq_norm, dist_eq_norm]
    change ‖-p.2 - -q.2‖ = ‖p.2 - q.2‖
    have : -p.2 - -q.2 = -(p.2 - q.2) := by ring
    rw [this, norm_neg]

private noncomputable def Tmap (p : Phase) : Phase :=
  if ‖p‖ < 1 / 2 then L0 p else L1 p

private def Scirc : Set Phase := {p : Phase | ‖p.1‖ = 1 ∧ p.2 = 0}

private lemma norm_of_mem_Scirc {p : Phase} (hp : p ∈ Scirc) : ‖p‖ = 1 := by
  rw [Prod.norm_def, hp.1, hp.2, norm_zero]
  norm_num

private lemma Tmap_eq_L1_of_mem_Scirc {p : Phase} (hp : p ∈ Scirc) : Tmap p = L1 p := by
  unfold Tmap
  rw [norm_of_mem_Scirc hp]
  norm_num

private lemma Tmap_iter_Scirc {p : Phase} (hp : p ∈ Scirc) :
    ∀ k : ℕ, (Tmap^[k]) p = (ω ^ k * p.1, 0) ∧ (Tmap^[k]) p ∈ Scirc := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, hp⟩
    ext
    · simp
    · simp [hp.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Tmap_eq_L1_of_mem_Scirc ih.2, ih.1]
    refine ⟨?_, ?_⟩
    · simp only [L1, LinearMap.coe_mk, AddHom.coe_mk, neg_zero, pow_succ', mul_assoc]
    · refine ⟨?_, ?_⟩
      · simp only [L1, LinearMap.coe_mk, AddHom.coe_mk, norm_mul, norm_pow, norm_ω, one_pow,
          one_mul, hp.1]
      · simp [L1]

private lemma w_main : ∃ (T : Phase → Phase) (a : Phase),
    Admissible T ∧ HyperbolicSink T ∧
    Bornology.IsBounded (Omega T a) ∧ (0 : Phase) ∉ Omega T a ∧
    T '' Omega T a = Omega T a ∧ ¬ DenseCycles T (Omega T a) ∧
    ¬ Sensitive T (Omega T a) := by
  let a : Phase := (1, 0)
  have ha : a ∈ Scirc := ⟨by simp [a], rfl⟩
  have hsub : Omega Tmap a ⊆ Scirc := by
    intro p hp
    have hclosed : IsClosed Scirc :=
      (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).inter
        (isClosed_eq continuous_snd continuous_const)
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, _, hk⟩ := hp ε hε 0
    exact ⟨(Tmap^[k]) a, (Tmap_iter_Scirc ha k).2, by rwa [dist_comm]⟩
  have hne : (Omega Tmap a).Nonempty := by
    have hcomp : IsCompact Scirc := by
      have hEq : Scirc = Metric.sphere (0 : ℂ) 1 ×ˢ ({(0 : ℝ)} : Set ℝ) := by
        ext p; simp [Scirc]
      rw [hEq]
      exact (isCompact_sphere (0 : ℂ) 1).prod isCompact_singleton
    obtain ⟨p, -, φ, hφ_mono, hφ_lim⟩ :=
      hcomp.tendsto_subseq (fun k => (Tmap_iter_Scirc ha k).2)
    refine ⟨p, ?_⟩
    intro ε hε N
    rw [Metric.tendsto_atTop] at hφ_lim
    obtain ⟨M, hM⟩ := hφ_lim ε hε
    refine ⟨φ (max M N), le_trans (le_max_right M N) (hφ_mono.id_le _),
      hM (max M N) (le_max_left M N)⟩
  refine ⟨Tmap, a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨2, ![L0, L1], ?_, ?_⟩, ?_⟩
    · intro i p
      fin_cases i
      · change L0 p = p ↔ p = 0
        constructor
        · intro h
          have h1 : ((1 / 2 : ℝ) - 1) • p = 0 := by
            rw [sub_smul, one_smul]
            change L0 p - p = 0
            rw [h, sub_self]
          exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
        · rintro rfl; simp [L0]
      · change L1 p = p ↔ p = 0
        constructor
        · intro h
          have h1 : ω * p.1 = p.1 := congrArg Prod.fst h
          have h2 : -p.2 = p.2 := congrArg Prod.snd h
          have hz : (ω - 1) * p.1 = 0 := by linear_combination h1
          have hω1 : ω - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using ω_pow_ne_one zero_lt_one)
          ext
          · exact (mul_eq_zero.mp hz).resolve_left hω1
          · change p.2 = 0
            linarith
        · rintro rfl; simp [L1]
    · intro p
      unfold Tmap
      split_ifs
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · intro hcont
      let u : ℕ → Phase := fun n => (((1 / 2 - 1 / (n + 3 : ℝ) : ℝ) : ℂ), (0 : ℝ))
      let p₀ : Phase := (((1 / 2 : ℝ) : ℂ), (0 : ℝ))
      have hu_lim : Tendsto u atTop (nhds p₀) := by
        have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - 1 / (n + 3 : ℝ)) atTop (nhds (1 / 2)) := by
          have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 3)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub hinv
        have h2 : Tendsto (fun n : ℕ => (((1 / 2 - 1 / (n + 3 : ℝ) : ℝ) : ℂ)))
            atTop (nhds (((1 / 2 : ℝ) : ℂ))) :=
          (Complex.continuous_ofReal.tendsto (1 / 2)).comp h1
        rw [nhds_prod_eq]
        exact h2.prodMk tendsto_const_nhds
      have hu_lt : ∀ n : ℕ, ‖u n‖ < 1 / 2 := by
        intro n
        have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
        have hpos : 0 ≤ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 3) := by
          have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
          linarith
        have hlt : (1 / 2 : ℝ) - 1 / ((n : ℝ) + 3) < 1 / 2 := by
          have : 0 < 1 / ((n : ℝ) + 3) := div_pos one_pos hn
          linarith
        rw [Prod.norm_def, Complex.norm_real, Real.norm_of_nonneg hpos, norm_zero,
          max_eq_left hpos]
        exact hlt
      have hTu : ∀ n : ℕ, Tmap (u n) = L0 (u n) := fun n => if_pos (hu_lt n)
      have hlim1 : Tendsto (fun n => Tmap (u n)) atTop (nhds (Tmap p₀)) :=
        (hcont.tendsto p₀).comp hu_lim
      have hlim2 : Tendsto (fun n => Tmap (u n)) atTop (nhds (L0 p₀)) := by
        simp_rw [hTu]
        exact ((continuous_const.smul continuous_id).tendsto p₀).comp hu_lim
      have heq : Tmap p₀ = L0 p₀ := tendsto_nhds_unique hlim1 hlim2
      have hp₀_norm : ‖p₀‖ = 1 / 2 := by
        rw [Prod.norm_def, Complex.norm_real, Real.norm_of_nonneg (by norm_num), norm_zero]
        norm_num
      have hTp₀ : Tmap p₀ = L1 p₀ := by
        unfold Tmap
        rw [hp₀_norm]
        norm_num
      rw [hTp₀] at heq
      have hfst := congrArg (fun p : Phase => ‖p.1‖) heq
      simp only [L1, L0, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        LinearMap.id_apply, Prod.smul_fst, norm_mul, norm_ω, one_mul, p₀,
        Complex.real_smul, Complex.norm_real] at hfst
      norm_num at hfst
  · refine ⟨1 / 2, by norm_num, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    intro p hp
    exact if_pos hp
  · refine (Metric.isBounded_closedBall (x := (0 : Phase)) (r := 1)).subset ?_
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, norm_of_mem_Scirc (hsub hp)]
  · intro h0
    obtain ⟨k, _, hk⟩ := h0 (1 / 2) (by norm_num) 0
    rw [dist_zero_right, norm_of_mem_Scirc (Tmap_iter_Scirc ha k).2] at hk
    linarith
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [Tmap_eq_L1_of_mem_Scirc (hsub hq)]
      intro ε hε N
      obtain ⟨k, hkN, hk⟩ := hq ε hε N
      refine ⟨k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', Tmap_eq_L1_of_mem_Scirc (Tmap_iter_Scirc ha k).2, L1_dist]
      exact hk
    · intro hp
      have hpS : p ∈ Scirc := hsub hp
      let q : Phase := (ω⁻¹ * p.1, 0)
      have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
      have hqS : q ∈ Scirc := by
        refine ⟨?_, rfl⟩
        simp only [q, norm_mul, norm_inv, norm_ω, inv_one, one_mul, hpS.1]
      have hTq : Tmap q = p := by
        rw [Tmap_eq_L1_of_mem_Scirc hqS]
        ext
        · simp only [L1, LinearMap.coe_mk, AddHom.coe_mk, q, ← mul_assoc, mul_inv_cancel₀ hω_ne,
            one_mul]
        · simp [L1, q, hpS.2]
      refine ⟨q, ?_, hTq⟩
      intro ε hε N
      obtain ⟨k, hkN, hk⟩ := hp ε hε (N + 1)
      have hk1 : 1 ≤ k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      refine ⟨m, by omega, ?_⟩
      have hdist : dist ((Tmap^[m]) a) q = dist ((Tmap^[m + 1]) a) p := by
        rw [← L1_dist ((Tmap^[m]) a) q, ← Tmap_eq_L1_of_mem_Scirc (Tmap_iter_Scirc ha m).2,
          ← Function.iterate_succ_apply' Tmap m a, ← Tmap_eq_L1_of_mem_Scirc hqS, hTq]
      rwa [hdist]
  · intro hdense
    unfold DenseCycles at hdense
    have hempty : {p ∈ Omega Tmap a | ∃ k > 0, (Tmap^[k]) p = p} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro hp k hk heq
      have hpS := hsub hp
      rw [(Tmap_iter_Scirc hpS k).1] at heq
      have hfst : ω ^ k * p.1 = p.1 := congrArg Prod.fst heq
      have hp1_ne : p.1 ≠ 0 := by
        intro h0
        have := hpS.1
        rw [h0, norm_zero] at this
        norm_num at this
      have h1 : (ω ^ k - 1) * p.1 = 0 := by linear_combination hfst
      exact ω_pow_ne_one hk (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hp1_ne))
    rw [hempty, closure_empty] at hdense
    rcases hne with ⟨p, hp⟩
    exact hdense hp
  · rintro ⟨δ, hδ, hsens⟩
    rcases hne with ⟨p, hp⟩
    obtain ⟨q, hq, hqp, k, hk⟩ := hsens p hp (δ / 2) (by linarith)
    have hdist : dist ((Tmap^[k]) q) ((Tmap^[k]) p) = dist q p := by
      have hpS := hsub hp
      have hqS := hsub hq
      rw [(Tmap_iter_Scirc hqS k).1, (Tmap_iter_Scirc hpS k).1, Prod.dist_eq, Prod.dist_eq,
        hpS.2, hqS.2]
      congr 1
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_pow, norm_ω, one_pow, one_mul]
    linarith

end OMA.S_arxiv_2504_04778

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04778.main := OMA.S_arxiv_2504_04778.w_main
