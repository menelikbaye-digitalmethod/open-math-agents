import OMAReductions.R_Mandelbrot_MLC_general_exponent_R1_H2_R1

-- Credit: @Oceanswave

/-!
Proves `Mandelbrot.MLC_general_exponent.R1.H2.R1.H1`: establishes complex-conjugation
invariance of `Mandelbrot.multibrotSet n` for `n ≥ 2` to extend ambient preconnected ball
neighborhoods from `0 ≤ c.im` to all `c ∈ multibrotSet n`, then transfers to subtype
`LocallyConnectedSpace` via `locallyConnectedSpace_iff_connected_subsets` and
`Topology.IsInducing.subtypeVal.isPreconnected_image`.
-/

open Filter Topology

private lemma iter_conj_multibrot (n : ℕ) (c : ℂ) (k : ℕ) :
    (fun z : ℂ => z ^ n + Complex.conjLIE c)^[k] 0 =
      Complex.conjLIE ((fun z : ℂ => z ^ n + c)^[k] 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp only [Complex.conjLIE_apply, map_add, map_pow]

private lemma conj_mem_multibrotSet {n : ℕ} (hn : 2 ≤ n) {c : ℂ}
    (hc : c ∈ Mandelbrot.multibrotSet n) :
    Complex.conjLIE c ∈ Mandelbrot.multibrotSet n := by
  rw [Mandelbrot.multibrotSet_eq hn] at hc ⊢
  intro k
  rw [iter_conj_multibrot, Complex.conjLIE.norm_map]
  exact hc k

private lemma conj_conjLIE (z : ℂ) : Complex.conjLIE (Complex.conjLIE z) = z := by
  apply Complex.ext <;> simp [Complex.conjLIE_apply]

theorem OMA.solution : OMA.R_Mandelbrot_MLC_general_exponent_R1_H2_R1.H1 := by
  intro h2 n hn
  have hfull : ∀ c : ℂ, c ∈ Mandelbrot.multibrotSet n →
      ∀ m : ℕ, ∃ (U : Set ℂ) (δ : ℝ), 0 < δ ∧
        IsPreconnected U ∧
        Mandelbrot.multibrotSet n ∩ Metric.ball c δ ⊆ U ∧
        U ⊆ Mandelbrot.multibrotSet n ∩ Metric.ball c (1 / ((m : ℝ) + 1)) := by
    intro c hc m
    rcases le_or_gt 0 c.im with him | him
    · exact h2 n hn c hc him m
    · set c' : ℂ := Complex.conjLIE c
      have hc' : c' ∈ Mandelbrot.multibrotSet n := conj_mem_multibrotSet hn hc
      have hc'_im : 0 ≤ c'.im := by
        simp only [c', Complex.conjLIE_apply, Complex.conj_im]
        linarith
      obtain ⟨U', δ, hδ, hU'_conn, hsub_U', hU'_sub⟩ := h2 n hn c' hc' hc'_im m
      refine ⟨Complex.conjLIE '' U', δ, hδ,
        hU'_conn.image Complex.conjLIE Complex.conjLIE.continuous.continuousOn, ?_, ?_⟩
      · rintro z ⟨hzM, hzball⟩
        refine ⟨Complex.conjLIE z, hsub_U' ⟨conj_mem_multibrotSet hn hzM, ?_⟩, conj_conjLIE z⟩
        rw [Metric.mem_ball] at hzball ⊢
        rwa [Complex.conjLIE.dist_map]
      · rintro _ ⟨w, hwU', rfl⟩
        obtain ⟨hwM, hwball⟩ := hU'_sub hwU'
        refine ⟨conj_mem_multibrotSet hn hwM, ?_⟩
        rw [Metric.mem_ball] at hwball ⊢
        calc dist (Complex.conjLIE w) c
            = dist (Complex.conjLIE w) (Complex.conjLIE c') := by rw [conj_conjLIE]
          _ = dist w c' := Complex.conjLIE.dist_map w c'
          _ < 1 / ((m : ℝ) + 1) := hwball
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x W hW
  obtain ⟨ε, hε, hball_W⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨U, δ, hδ, hU_conn, hsub_U, hU_sub⟩ := hfull x.val x.property m
  let V : Set (Mandelbrot.multibrotSet n) := Subtype.val ⁻¹' U
  refine ⟨V, ?_, ?_, ?_⟩
  · rw [Metric.mem_nhds_iff]
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq] at hy
    exact hsub_U ⟨y.property, hy⟩
  · refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
    rw [Subtype.image_preimage_val, Set.inter_eq_right.mpr (hU_sub.trans Set.inter_subset_left)]
    exact hU_conn
  · intro y hy
    have hyball : y.val ∈ Metric.ball x.val (1 / ((m : ℝ) + 1)) := (hU_sub hy).2
    apply hball_W
    rw [Metric.mem_ball, Subtype.dist_eq]
    exact lt_trans hyball hm
