import OMAStatements.S_mo_369426
import Mathlib

open Filter Topology Polynomial

namespace OMA

theorem m369_pow_le_prod {K : Type*} [NormedField K] (Y : K) (e : ℝ) (he : 0 ≤ e)
    (s : Multiset K) (h : ∀ b ∈ s, e ≤ ‖Y - b‖) :
    e ^ Multiset.card s ≤ ‖(s.map (fun b => Y - b)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    have h1 : e ≤ ‖Y - b‖ := h b (Multiset.mem_cons_self b s)
    have h2 := ih (fun c hc => h c (Multiset.mem_cons_of_mem hc))
    calc e ^ Multiset.card s * e ≤ ‖(s.map (fun b => Y - b)).prod‖ * ‖Y - b‖ :=
          mul_le_mul h2 h1 he (norm_nonneg _)
      _ = ‖Y - b‖ * ‖(s.map (fun b => Y - b)).prod‖ := mul_comm _ _

theorem m369_open_image (p : ℕ) [Fact p.Prime] (R : ENNReal)
    (f : PadicComplex p → PadicComplex p)
    (a : FormalMultilinearSeries (PadicComplex p) (PadicComplex p) (PadicComplex p))
    (hf : HasFPowerSeriesOnBall f a 0 R)
    (hnc : ∃ x ∈ Metric.eball (0 : PadicComplex p) R, ∃ y ∈ Metric.eball (0 : PadicComplex p) R,
      f x ≠ f y) :
    ∃ z0 ∈ Metric.eball (0 : PadicComplex p) R,
      f '' (Metric.eball (0 : PadicComplex p) R) ∈ 𝓝 (f z0) := by
  have hDopen : IsOpen (Metric.eball (0 : PadicComplex p) R) := Metric.isOpen_eball
  have h0 : (0 : PadicComplex p) ∈ Metric.eball (0 : PadicComplex p) R :=
    Metric.mem_eball_self hf.r_pos
  have hana0 : AnalyticAt (PadicComplex p) f 0 := hf.analyticAt_of_mem h0
  have hd : AnalyticAt (PadicComplex p) (deriv f) 0 := hana0.deriv
  rcases hd.eventually_eq_zero_or_eventually_ne_zero with h1 | h2
  · exfalso
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    have hcoef : ∀ n, 1 ≤ n → ∀ v : PadicComplex p, a n (fun _ => v) = 0 := by
      intro n hn v
      have e1 := hf.factorial_smul v n
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at e1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have e2 : iteratedDeriv (m + 1) f 0 = 0 := by
        rw [iteratedDeriv_succ']
        have e3 : iteratedDeriv m (deriv f) 0 =
            iteratedDeriv m (fun _ : PadicComplex p => (0 : PadicComplex p)) 0 :=
          Filter.EventuallyEq.iteratedDeriv_eq m h1
        rw [e3]
        simp
      rw [e2, smul_zero] at e1
      have hfac : ((m + 1).factorial : PadicComplex p) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (m + 1)).ne'
      rw [nsmul_eq_mul] at e1
      exact (mul_eq_zero.mp e1).resolve_left hfac
    have hconst : ∀ z ∈ Metric.eball (0 : PadicComplex p) R, f z = f 0 := by
      intro z hz
      have hs := hf.hasSum hz
      rw [zero_add] at hs
      have hs2 : HasSum (fun n => a n (fun _ => z)) (a 0 (fun _ => z)) := by
        apply hasSum_single 0
        intro n hn
        exact hcoef n (by omega) z
      rw [hs.unique hs2, hf.coeff_zero]
    exact hxy ((hconst x hx).trans (hconst y hy).symm)
  · have hev : ∀ᶠ z in 𝓝[≠] (0 : PadicComplex p),
        z ∈ Metric.eball (0 : PadicComplex p) R ∧ deriv f z ≠ 0 :=
      (eventually_nhdsWithin_of_eventually_nhds (hDopen.mem_nhds h0)).and h2
    obtain ⟨z0, hz0D, hz0d⟩ := hev.exists
    refine ⟨z0, hz0D, ?_⟩
    have hstrict := (hf.analyticAt_of_mem hz0D).hasStrictDerivAt
    have hmap := hstrict.map_nhds_eq hz0d
    rw [← hmap]
    exact image_mem_map (hDopen.mem_nhds hz0D)

theorem m369_approx_alg (p : ℕ) [Fact p.Prime] (y : PadicAlgCl p) (e : ℝ) (he : 0 < e)
    (he1 : e ≤ 1) :
    ∃ v : PadicComplex p, IsAlgebraic ℚ v ∧ ‖(y : PadicComplex p) - v‖ < e := by
  set Y : PadicComplex p := (y : PadicComplex p) with hY
  have hint : IsIntegral ℚ_[p] y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  set P := minpoly ℚ_[p] y with hP
  have hPm : P.Monic := minpoly.monic hint
  set d := P.natDegree with hd
  have hPY : aeval Y P = 0 := by
    rw [hY, PadicComplex.coe_eq, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  set B : ℝ := (1 + ‖Y‖) ^ d with hB
  have hBpos : 0 < B := by positivity
  set δ : ℝ := e ^ d / (2 * ((d : ℝ) + 1) * B) with hδ
  have hδpos : 0 < δ := by positivity
  have hr : ∀ i : ℕ, ∃ q : ℚ, ‖P.coeff i - (q : ℚ_[p])‖ < δ :=
    fun i => Padic.rat_dense p (P.coeff i) hδpos
  choose r hr using hr
  set S : ℚ[X] := ∑ i ∈ Finset.range d, C (r i) * X ^ i with hS
  have hSdeg : S.degree < d := by
    rw [hS, Finset.sum_range (fun i => C (r i) * X ^ i)]
    exact degree_sum_fin_lt _
  set Q : ℚ[X] := X ^ d + S with hQ
  have hQm : Q.Monic := monic_X_pow_add hSdeg
  have hQnat : Q.natDegree = d := by
    rw [hQ, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have h1 : aeval Y P = Y ^ d +
      ∑ i ∈ Finset.range d, algebraMap ℚ_[p] (PadicComplex p) (P.coeff i) * Y ^ i := by
    conv_lhs => rw [hPm.as_sum]
    simp [map_add, map_sum, aeval_X_pow, aeval_C, map_mul] <;> rfl
  have h2 : aeval Y Q = Y ^ d +
      ∑ i ∈ Finset.range d, algebraMap ℚ (PadicComplex p) (r i) * Y ^ i := by
    simp [hQ, hS, map_add, map_sum, aeval_X_pow, aeval_C, map_mul]
  have hQY : aeval Y Q = ∑ i ∈ Finset.range d,
      (algebraMap ℚ_[p] (PadicComplex p) ((r i : ℚ_[p]) - P.coeff i)) * Y ^ i := by
    have h3 : aeval Y Q = aeval Y Q - aeval Y P := by rw [hPY, sub_zero]
    rw [h3, h1, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sub, map_ratCast, eq_ratCast (algebraMap ℚ (PadicComplex p)) (r i), sub_mul]
  have hnorm : ‖aeval Y Q‖ < e ^ d := by
    rw [hQY]
    have hle : ‖∑ i ∈ Finset.range d,
        (algebraMap ℚ_[p] (PadicComplex p) ((r i : ℚ_[p]) - P.coeff i)) * Y ^ i‖ ≤
        ∑ i ∈ Finset.range d, δ * B := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
      intro i hi
      rw [norm_mul, norm_pow, norm_algebraMap']
      have hri : ‖(r i : ℚ_[p]) - P.coeff i‖ ≤ δ := by
        rw [norm_sub_rev]; exact (hr i).le
      have hYi : ‖Y‖ ^ i ≤ B := by
        rw [hB]
        calc ‖Y‖ ^ i ≤ (1 + ‖Y‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
          _ ≤ (1 + ‖Y‖) ^ d := pow_le_pow_right₀ (by linarith [norm_nonneg Y])
              (Finset.mem_range.mp hi).le
      exact mul_le_mul hri hYi (by positivity) hδpos.le
    refine lt_of_le_of_lt hle ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδ]
    have hep : 0 < e ^ d := by positivity
    have hdp : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [show (d : ℝ) * (e ^ d / (2 * ((d : ℝ) + 1) * B) * B) = e ^ d * ((d : ℝ) / (2 * ((d : ℝ) + 1)))
      by field_simp]
    have : (d : ℝ) / (2 * ((d : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    calc e ^ d * ((d : ℝ) / (2 * ((d : ℝ) + 1))) < e ^ d * 1 := mul_lt_mul_of_pos_left this hep
      _ = e ^ d := mul_one _
  set Q' : (PadicComplex p)[X] := Q.map (algebraMap ℚ (PadicComplex p)) with hQ'
  have hQ'm : Q'.Monic := hQm.map _
  have hsplit : Q'.Splits := IsAlgClosed.splits Q'
  have heval : Q'.eval Y = (Q'.roots.map (fun b => Y - b)).prod :=
    hsplit.eval_eq_prod_roots_of_monic hQ'm Y
  have hcard : Multiset.card Q'.roots ≤ d := by
    have := card_roots' Q'
    rwa [hQ', natDegree_map, hQnat] at this
  by_contra hcon
  push_neg at hcon
  have hall : ∀ b ∈ Q'.roots, e ≤ ‖Y - b‖ := by
    intro b hb
    have hb' : Q'.IsRoot b := isRoot_of_mem_roots hb
    have halg : IsAlgebraic ℚ b := by
      refine ⟨Q, hQm.ne_zero, ?_⟩
      rw [← eval_map_algebraMap]
      exact hb'
    exact hcon b halg
  have hlow := m369_pow_le_prod Y e he.le Q'.roots hall
  rw [← heval, hQ', eval_map_algebraMap] at hlow
  have hpow : e ^ d ≤ e ^ Multiset.card Q'.roots := pow_le_pow_of_le_one he.le he1 hcard
  linarith

theorem m369_dense (p : ℕ) [Fact p.Prime] (w : PadicComplex p) (e : ℝ) (he : 0 < e) :
    ∃ v : PadicComplex p, IsAlgebraic ℚ v ∧ ‖w - v‖ < e := by
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt w
    (half_pos he)
  obtain ⟨v, hv, hv2⟩ := m369_approx_alg p y (min (e / 2) 1) (by positivity) (min_le_right _ _)
  refine ⟨v, hv, ?_⟩
  have hy' : ‖w - (y : PadicComplex p)‖ < e / 2 := by rwa [← dist_eq_norm]
  have hv3 : ‖(y : PadicComplex p) - v‖ < e / 2 := lt_of_lt_of_le hv2 (min_le_left _ _)
  calc ‖w - v‖ = ‖(w - (y : PadicComplex p)) + ((y : PadicComplex p) - v)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖w - (y : PadicComplex p)‖ + ‖(y : PadicComplex p) - v‖ := norm_add_le _ _
    _ < e / 2 + e / 2 := add_lt_add hy' hv3
    _ = e := by ring

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_369426.main := by
  intro p _ r f a hf
  dsimp only
  intro hnc
  rw [← Metric.eball_ofReal] at hnc ⊢
  obtain ⟨z0, _, himg⟩ := OMA.m369_open_image p _ f a hf hnc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp himg
  obtain ⟨v, hv, hdist⟩ := OMA.m369_dense p (f z0) ε hε
  have hvmem : v ∈ Metric.ball (f z0) ε := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact hdist
  obtain ⟨z, hz, hfz⟩ := hball hvmem
  exact ⟨z, hz, hfz ▸ hv⟩
