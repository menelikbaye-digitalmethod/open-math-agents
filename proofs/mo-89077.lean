import OMAStatements.S_mo_89077
import Mathlib

open OMA.S_mo_89077

private def toComplex : RatI →+* ℂ where
  toFun z := ⟨(z.re : ℝ), (z.im : ℝ)⟩
  map_one' := by
    apply Complex.ext
    · change ((1 : ℚ) : ℝ) = 1
      simp
    · change ((0 : ℚ) : ℝ) = 0
      simp
  map_mul' x y := by
    apply Complex.ext
    · simp [Complex.mul_re]
      ring
    · simp [Complex.mul_im]
  map_zero' := by
    apply Complex.ext <;> simp
  map_add' x y := by
    apply Complex.ext <;> simp

private lemma toComplex_qEval (p : Polynomial ℤ) (u v : ℚ) :
    toComplex (qEval p u v) =
      (p.map (Int.castRingHom ℂ)).eval (⟨(u : ℝ), (v : ℝ)⟩ : ℂ) := by
  rw [qEval, Polynomial.hom_eval₂, Polynomial.eval_map]
  have hcomp : toComplex.comp (Int.castRingHom RatI) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  rw [hcomp]
  rfl

private lemma qEval_normSq (p : Polynomial ℤ) (u v : ℚ) :
    (((qEval p u v).re ^ 2 + (qEval p u v).im ^ 2 : ℚ) : ℝ) =
      ‖(p.map (Int.castRingHom ℂ)).eval (⟨(u : ℝ), (v : ℝ)⟩ : ℂ)‖ ^ 2 := by
  rw [← toComplex_qEval, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [toComplex, sq]

private lemma continuous_evalNormSq (p : Polynomial ℤ) :
    Continuous (fun x : ℝ × ℝ =>
      ‖(p.map (Int.castRingHom ℂ)).eval (⟨x.1, x.2⟩ : ℂ)‖ ^ 2) := by
  have hmk : Continuous (fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ)) := by
    have heq : (fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ)) =
        fun x => (x.1 : ℂ) + (x.2 : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  exact (((p.map (Int.castRingHom ℂ)).continuous.comp hmk).norm).pow 2

private lemma test_iff_exists_root (p : Polynomial ℤ) (a b r : ℚ) :
    test p a b r ↔ ∃ x : ℝ × ℝ, max |x.1 - (a : ℝ)| |x.2 - (b : ℝ)| < (r : ℝ) ∧ root p x := by
  let f : ℝ × ℝ → ℝ := fun y => ‖(p.map (Int.castRingHom ℂ)).eval (⟨y.1, y.2⟩ : ℂ)‖ ^ 2
  have hf_cont : Continuous f := continuous_evalNormSq p
  constructor
  · rintro ⟨s, hs0, hsr, hε⟩
    have hchoose : ∀ n : ℕ, ∃ uv : ℚ × ℚ,
        max |uv.1 - a| |uv.2 - b| < s ∧
        (qEval p uv.1 uv.2).re ^ 2 + (qEval p uv.1 uv.2).im ^ 2 < 1 / ((n : ℚ) + 1) := by
      intro n
      obtain ⟨u, v, huv1, huv2⟩ := hε (1 / ((n : ℚ) + 1)) (by positivity)
      exact ⟨(u, v), huv1, huv2⟩
    choose uv huv using hchoose
    let seq : ℕ → ℝ × ℝ := fun n => (((uv n).1 : ℝ), ((uv n).2 : ℝ))
    let K : Set (ℝ × ℝ) :=
      Set.Icc ((a : ℝ) - (s : ℝ)) ((a : ℝ) + (s : ℝ)) ×ˢ
      Set.Icc ((b : ℝ) - (s : ℝ)) ((b : ℝ) + (s : ℝ))
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hmem : ∀ n : ℕ, seq n ∈ K := by
      intro n
      have hmax : max |((uv n).1 : ℝ) - (a : ℝ)| |((uv n).2 : ℝ) - (b : ℝ)| < (s : ℝ) := by
        exact_mod_cast (huv n).1
      have h1 : |((uv n).1 : ℝ) - (a : ℝ)| < (s : ℝ) := (le_max_left _ _).trans_lt hmax
      have h2 : |((uv n).2 : ℝ) - (b : ℝ)| < (s : ℝ) := (le_max_right _ _).trans_lt hmax
      rw [abs_lt] at h1 h2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨x, hxK, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
    refine ⟨x, ?_, ?_⟩
    · have hs_lt_r : (s : ℝ) < (r : ℝ) := by exact_mod_cast hsr
      have h1 : |x.1 - (a : ℝ)| ≤ (s : ℝ) := abs_le.mpr ⟨by linarith [hxK.1.1], by linarith [hxK.1.2]⟩
      have h2 : |x.2 - (b : ℝ)| ≤ (s : ℝ) := abs_le.mpr ⟨by linarith [hxK.2.1], by linarith [hxK.2.2]⟩
      exact (max_le h1 h2).trans_lt hs_lt_r
    · have hf_lim : Filter.Tendsto (f ∘ seq ∘ φ) Filter.atTop (nhds (f x)) :=
        (hf_cont.tendsto x).comp hlim
      have h0_lim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hle_ev : ∀ n : ℕ, (f ∘ seq ∘ φ) n ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
        intro n
        have hlt : (((qEval p (uv (φ n)).1 (uv (φ n)).2).re ^ 2 +
            (qEval p (uv (φ n)).1 (uv (φ n)).2).im ^ 2 : ℚ) : ℝ) <
            (1 : ℝ) / ((φ n : ℝ) + 1) := by
          have h := (Rat.cast_lt (K := ℝ)).mpr (huv (φ n)).2
          simpa using h
        have heq : (f ∘ seq ∘ φ) n =
            (((qEval p (uv (φ n)).1 (uv (φ n)).2).re ^ 2 +
              (qEval p (uv (φ n)).1 (uv (φ n)).2).im ^ 2 : ℚ) : ℝ) := by
          exact (qEval_normSq p (uv (φ n)).1 (uv (φ n)).2).symm
        rw [heq]
        have hφ_le : (n : ℝ) + 1 ≤ (φ n : ℝ) + 1 := by
          have : n ≤ φ n := hφ.id_le n
          exact_mod_cast Nat.add_le_add_right this 1
        have hdiv : (1 : ℝ) / ((φ n : ℝ) + 1) ≤ (1 : ℝ) / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hφ_le
        exact hlt.le.trans hdiv
      have hfx_le : f x ≤ 0 :=
        le_of_tendsto_of_tendsto hf_lim h0_lim (Filter.Eventually.of_forall hle_ev)
      have hfx_nonneg : 0 ≤ f x := sq_nonneg _
      have hfx_zero : f x = 0 := le_antisymm hfx_le hfx_nonneg
      have hnorm : ‖(p.map (Int.castRingHom ℂ)).eval (⟨x.1, x.2⟩ : ℂ)‖ = 0 :=
        sq_eq_zero_iff.mp hfx_zero
      exact norm_eq_zero.mp hnorm
  · rintro ⟨x, hxr, hroot⟩
    obtain ⟨s, hs_gt, hs_lt⟩ := exists_rat_btwn hxr
    have hs0 : (0 : ℚ) < s := by
      have : (0 : ℝ) < (s : ℝ) :=
        (abs_nonneg (x.1 - (a : ℝ))).trans_lt ((le_max_left _ _).trans_lt hs_gt)
      exact_mod_cast this
    have hsr : s < r := by exact_mod_cast hs_lt
    refine ⟨s, hs0, hsr, ?_⟩
    intro ε hε
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    have hfx : f x = 0 := by
      simp [f, root] at hroot ⊢
      exact hroot
    obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (ε : ℝ) hεR
    set δ := min δ₁ ((s : ℝ) - max |x.1 - (a : ℝ)| |x.2 - (b : ℝ)|) with hδ_def
    have hδ_pos : 0 < δ := lt_min hδ₁ (sub_pos.mpr hs_gt)
    obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show x.1 - δ < x.1 + δ by linarith)
    obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show x.2 - δ < x.2 + δ by linarith)
    have hu_dist : |(u : ℝ) - x.1| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hv_dist : |(v : ℝ) - x.2| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨u, v, ?_, ?_⟩
    · have hu_a : |(u : ℝ) - (a : ℝ)| < (s : ℝ) := by
        have htri : |(u : ℝ) - (a : ℝ)| ≤ |(u : ℝ) - x.1| + |x.1 - (a : ℝ)| := by
          have : (u : ℝ) - (a : ℝ) = ((u : ℝ) - x.1) + (x.1 - (a : ℝ)) := by ring
          rw [this]
          exact abs_add_le _ _
        have hle1 : |x.1 - (a : ℝ)| ≤ max |x.1 - (a : ℝ)| |x.2 - (b : ℝ)| := le_max_left _ _
        have hle2 : δ ≤ (s : ℝ) - max |x.1 - (a : ℝ)| |x.2 - (b : ℝ)| := min_le_right _ _
        linarith
      have hv_b : |(v : ℝ) - (b : ℝ)| < (s : ℝ) := by
        have htri : |(v : ℝ) - (b : ℝ)| ≤ |(v : ℝ) - x.2| + |x.2 - (b : ℝ)| := by
          have : (v : ℝ) - (b : ℝ) = ((v : ℝ) - x.2) + (x.2 - (b : ℝ)) := by ring
          rw [this]
          exact abs_add_le _ _
        have hle1 : |x.2 - (b : ℝ)| ≤ max |x.1 - (a : ℝ)| |x.2 - (b : ℝ)| := le_max_right _ _
        have hle2 : δ ≤ (s : ℝ) - max |x.1 - (a : ℝ)| |x.2 - (b : ℝ)| := min_le_right _ _
        linarith
      have hmax : max |(u : ℝ) - (a : ℝ)| |(v : ℝ) - (b : ℝ)| < (s : ℝ) := max_lt hu_a hv_b
      exact_mod_cast hmax
    · have hdist : dist ((u : ℝ), (v : ℝ)) x < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact (max_lt hu_dist hv_dist).trans_le (min_le_left _ _)
      have hfuv : dist (f ((u : ℝ), (v : ℝ))) (f x) < (ε : ℝ) := hcont hdist
      rw [hfx, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hfuv
      have hfuv' : (((qEval p u v).re ^ 2 + (qEval p u v).im ^ 2 : ℚ) : ℝ) < (ε : ℝ) := by
        rwa [qEval_normSq]
      exact_mod_cast hfuv'

theorem OMA.solution : type_of% @OMA.S_mo_89077.main := by
  intro S q
  constructor
  · intro h a b r hq
    obtain ⟨x, hxr, hqroot⟩ := (test_iff_exists_root q a b r).mp hq
    have hxcl : x ∈ closure {y | ∃ p ∈ S, root p y} := h hqroot
    have hxball : x ∈ Metric.ball ((a : ℝ), (b : ℝ)) (r : ℝ) := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact hxr
    obtain ⟨y, hyball, p, hpS, hproot⟩ :=
      mem_closure_iff.mp hxcl (Metric.ball ((a : ℝ), (b : ℝ)) (r : ℝ)) Metric.isOpen_ball hxball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hyball
    exact ⟨p, hpS, (test_iff_exists_root p a b r).mpr ⟨y, hyball, hproot⟩⟩
  · intro h x hqroot
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x.1 - (r : ℝ) < x.1 + (r : ℝ) by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x.2 - (r : ℝ) < x.2 + (r : ℝ) by linarith)
    have hxab : max |x.1 - (a : ℝ)| |x.2 - (b : ℝ)| < (r : ℝ) := by
      apply max_lt
      · exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hqtest : test q a b r := (test_iff_exists_root q a b r).mpr ⟨x, hxab, hqroot⟩
    obtain ⟨p, hpS, hptest⟩ := h a b r hqtest
    obtain ⟨y, hyr, hproot⟩ := (test_iff_exists_root p a b r).mp hptest
    refine ⟨y, ⟨p, hpS, hproot⟩, ?_⟩
    have h1 : dist x ((a : ℝ), (b : ℝ)) < (r : ℝ) := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact hxab
    have h2 : dist ((a : ℝ), (b : ℝ)) y < (r : ℝ) := by
      rw [dist_comm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact hyr
    calc dist x y
        ≤ dist x ((a : ℝ), (b : ℝ)) + dist ((a : ℝ), (b : ℝ)) y := dist_triangle _ _ _
      _ < (r : ℝ) + (r : ℝ) := add_lt_add h1 h2
      _ < ε := by linarith
