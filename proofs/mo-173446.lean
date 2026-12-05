import OMAStatements.S_mo_173446

-- Problem: Subspaces of l₁ are not Lipschitz complemented in l₁
-- Upstream declaration OMA.S_mo_173446.main in statements/mo-173446.lean.
-- Credit: @UlteriorAI
-- The finite-dimensional L₁ lifting principle is classical. See N. J. Kalton,
-- The uniform structure of Banach spaces, Math. Ann. 354 (2012), §2.
-- Lemma 6.7 of that paper gives a related Lipschitz tail truncation on positive ℓ₁.
-- https://doi.org/10.1007/s00208-011-0743-3
-- We prove the needed approximation directly using disjoint measurable sets.

noncomputable section
open Filter Finset
open OMA.S_mo_173446
open scoped Topology

namespace ChenRetraction

/-- The mass retained from the interval between two consecutive tail sums. -/
private def slice (r u v : ℝ) := min r u - min r v

private theorem slice_balance {u v u' v' r s : ℝ} (hu : v ≤ u) (hu' : v' ≤ u') :
    |slice r u v - slice s u' v'| + |max (v - r) 0 - max (v' - s) 0| ≤
      |(u - v) - (u' - v')| + |max (u - r) 0 - max (u' - s) 0| := by
  have hsplit (a b : ℝ) :
      |max a 0 - max b 0| + |max (-a) 0 - max (-b) 0| = |a - b| := by
    grind [abs_of_nonneg, abs_of_nonpos]
  have heq (u v r : ℝ) (h : v ≤ u) :
      slice r u v = max (u - v - max (u - r) 0) 0 ∧
        max (v - r) 0 = max (-(u - v - max (u - r) 0)) 0 := by
    grind [slice]
  rw [(heq u v r hu).1, (heq u' v' s hu').1, (heq u v r hu).2,
    (heq u' v' s hu').2, hsplit]
  calc
    _ = |((u - v) - (u' - v')) - (max (u - r) 0 - max (u' - s) 0)| := by congr 1; ring
    _ ≤ _ := abs_sub _ _

private theorem slice_sum_abs (t u : ℕ → ℝ) (ht : ∀ i, t (i + 1) ≤ t i)
    (hu : ∀ i, u (i + 1) ≤ u i) (r s : ℝ) (N : ℕ) :
    (∑ i ∈ range N, |slice r (t i) (t (i + 1)) - slice s (u i) (u (i + 1))|) +
      |max (t N - r) 0 - max (u N - s) 0| ≤
      (∑ i ∈ range N, |(t i - t (i + 1)) - (u i - u (i + 1))|) +
      |max (t 0 - r) 0 - max (u 0 - s) 0| := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith [slice_balance (r := r) (s := s) (ht n) (hu n)]

/-- The length of the overlap of one tail interval with the band from r to 2r. -/
private def band (t : ℕ → ℝ) (r : ℝ) (i : ℕ) :=
  slice (2 * r) (t i) (t (i + 1)) - slice r (t i) (t (i + 1))

private theorem band_nonneg {t : ℕ → ℝ} {r : ℝ} {i : ℕ}
    (hr : 0 ≤ r) (ht : t (i + 1) ≤ t i) : 0 ≤ band t r i := by
  grind [band, slice]

private theorem band_small {t : ℕ → ℝ} {r : ℝ} {i : ℕ}
    (hr : 0 ≤ r) (ht : t (i + 1) ≤ t i) (h : band t r i ≠ 0) : t (i + 1) ≤ 2 * r := by
  grind [band, slice]

private theorem band_end {t : ℕ → ℝ} {r : ℝ} {i : ℕ}
    (hr : 0 ≤ r) (ht : t (i + 1) ≤ t i) (h : t i ≤ r) : band t r i = 0 := by
  grind [band, slice]

private theorem slice_sum (t : ℕ → ℝ) (r : ℝ) (N : ℕ) :
    ∑ i ∈ range N, slice r (t i) (t (i + 1)) = min r (t 0) - min r (t N) := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, slice]; ring

private theorem band_sum {t : ℕ → ℝ} {r : ℝ} {N : ℕ}
    (hr : 0 ≤ r) (h0 : 2 * r ≤ t 0) (hN : t N ≤ r) :
    ∑ i ∈ range N, band t r i = r := by
  simp only [band, sum_sub_distrib, slice_sum]
  grind

private theorem band_variation {t u : ℕ → ℝ} (ht : ∀ i, t (i + 1) ≤ t i)
    (hu : ∀ i, u (i + 1) ≤ u i) {r s D : ℝ} (N : ℕ)
    (h0 : |t 0 - u 0| ≤ 2 * D) (hr : |r - s| ≤ D)
    (hinc : (∑ i ∈ range N, |(t i - t (i + 1)) - (u i - u (i + 1))|) ≤ 2 * D) :
    ∑ i ∈ range N, |band t r i - band u s i| ≤ 11 * D := by
  have aux (a b : ℝ) :
      (∑ i ∈ range N, |slice a (t i) (t (i + 1)) - slice b (u i) (u (i + 1))|) ≤
        4 * D + |a - b| := by
    have h := slice_sum_abs t u ht hu a b N
    have habs : |max (t 0 - a) 0 - max (u 0 - b) 0| ≤ |t 0 - u 0| + |a - b| := by
      calc
        _ ≤ |(t 0 - a) - (u 0 - b)| := abs_max_sub_max_le_abs _ _ _
        _ = |(t 0 - u 0) - (a - b)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    linarith [abs_nonneg (max (t N - a) 0 - max (u N - b) 0)]
  have hD := (abs_nonneg _).trans hr
  have h₂ : |2 * r - 2 * s| ≤ 2 * D := by rw [← mul_sub, abs_mul]; norm_num; linarith
  calc
    _ ≤ ∑ i ∈ range N, (|slice (2 * r) (t i) (t (i + 1)) - slice (2 * s) (u i) (u (i + 1))| +
        |slice r (t i) (t (i + 1)) - slice s (u i) (u (i + 1))|) := by
      apply sum_le_sum; intro i hi
      unfold band
      convert abs_sub (slice (2 * r) (t i) (t (i + 1)) - slice (2 * s) (u i) (u (i + 1)))
        (slice r (t i) (t (i + 1)) - slice s (u i) (u (i + 1))) using 1; ring_nf
    _ ≤ _ := by rw [sum_add_distrib]; linarith [aux (2 * r) (2 * s), aux r s]


private theorem weighted_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q M D : ℝ} {u v : E} (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hu : 0 < p → ‖u‖ ≤ M) (hv : 0 < q → ‖v‖ ≤ M) (hd : ‖u - v‖ ≤ D) :
    ‖p • u - q • v‖ ≤ |p - q| *M + (p + q) * D := by
  have oneSide (p q : ℝ) (u v : E) (hp : 0 ≤ p) (hle : p ≤ q)
      (hv : 0 < q → ‖v‖ ≤ M) (hd : ‖u - v‖ ≤ D) :
      ‖p • u - q • v‖ ≤ |p - q| *M + (p + q) * D := by
    by_cases hq : 0 < q
    · calc
        _ = ‖p • (u - v) + (p - q) • v‖ := by rw [smul_sub, sub_smul]; abel_nf
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp]
          nlinarith [mul_le_mul_of_nonneg_left hd hp,
            mul_le_mul_of_nonneg_left (hv hq) (abs_nonneg (p - q)), mul_nonneg hq.le hD]
    · have hp0 : p = 0 := by linarith
      have hq0 : q = 0 := by linarith
      simp [hp0, hq0]
  rcases le_total p q with h | h
  · exact oneSide p q u v hp h hv hd
  · simpa only [norm_sub_rev (q • v) (p • u), abs_sub_comm q p, add_comm q p] using
      oneSide q p v u hq h hu (by simpa only [norm_sub_rev v u] using hd)

/-- At scale d(x), average the kernel points x + Eᵢ(x) according to their tail intervals.
The intervals partition the band, so the normalized coefficients sum to one off the kernel.
The variation bound compensates for normalization close to the kernel. -/
private theorem glue (U : Submodule ℝ L1) (d : L1 → ℝ) (t : L1 → ℕ → ℝ)
    (hd : ∀ x, 0 ≤ d x) (hdU : ∀ x, d x = 0 ↔ x ∈ U)
    (hdLip : ∀ x y, |d x - d y| ≤ ‖x - y‖)
    (ht0 : ∀ x, 2 * d x ≤ t x 0) (htLip : ∀ x y, |t x 0 - t y 0| ≤ 2 * ‖x - y‖)
    (ht : ∀ x i, t x (i + 1) ≤ t x i)
    (htend : ∀ x, Tendsto (t x) atTop (𝓝 0))
    (hvar : ∀ x y N, (∑ i ∈ range N, |(t x i - t x (i + 1)) - (t y i - t y (i + 1))|) ≤ 2 * ‖x - y‖)
    (E : ℕ → L1 → L1) (hU : ∀ i x, x + E i x ∈ U)
    (A : ℝ) (hA : 0 ≤ A) (hELip : ∀ i x y, ‖E i x - E i y‖ ≤ A * ‖x - y‖)
    (hE : ∀ i x, t x (i + 1) ≤ 2 * d x → ‖E i x‖ ≤ A * d x) :
    ∃ (K : NNReal) (r : L1 → U), LipschitzWith K r ∧ ∀ u : U, r u = u := by
  classical
  let b (x : L1) (i : ℕ) := band (t x) (d x) i
  let p (x : L1) (i : ℕ) := b x i / d x
  have bp x i : 0 ≤ b x i := band_nonneg (hd x) (ht x i)
  have pp x i : 0 ≤ p x i := div_nonneg (bp x i) (hd x)
  have bzero x (hx : d x = 0) (i : ℕ) : b x i = 0 := by simp [b, band, hx]
  have pb x i : d x * p x i = b x i := by
    by_cases hx : d x = 0
    · simp [hx, bzero x hx]
    · dsimp [p]; field_simp
  have cut (x : L1) : ∃ n : ℕ, ∀ m ≥ n, d x = 0 ∨ t x m ≤ d x := by
    by_cases hx : d x = 0
    · exact ⟨0, fun _ _ => Or.inl hx⟩
    · have hpos := (hd x).lt_of_ne' hx
      obtain ⟨n, hn⟩ := eventually_atTop.1 ((htend x).eventually_le_const hpos)
      exact ⟨n, fun m hm => Or.inr (hn m hm)⟩
  choose n hn using cut
  have p_end (x : L1) (i : ℕ) (hi : n x ≤ i) : p x i = 0 := by
    rcases hn x i hi with h | h
    · simp [p, h]
    · simp [p, b, band_end (hd x) (ht x i) h]
  have p_sum (x : L1) (N : ℕ) (hN : n x ≤ N) :
      ∑ i ∈ range N, p x i = if d x = 0 then 0 else 1 := by
    by_cases h : d x = 0
    · simp [p, h]
    · rcases hn x N hN with h' | h'
      · contradiction
      · simp only [p, ← sum_div, b, band_sum (hd x) (ht0 x) h', div_self h, if_neg h]
  let R (x : L1) := x + ∑ i ∈ range (n x), p x i • E i x
  have R_eq (x : L1) (N : ℕ) (hN : n x ≤ N) :
      R x = x + ∑ i ∈ range N, p x i • E i x := by
    apply congrArg (x + ·)
    apply sum_subset (range_mono hN)
    intro i hi h
    simp [p_end x i (by simpa using h)]
  have R_zero (x : L1) (hx : d x = 0) : R x = x := by simp [R, p, hx]
  have R_mem (x : L1) : R x ∈ U := by
    by_cases hx : d x = 0
    · rw [R_zero x hx]; exact (hdU x).mp hx
    · have hs : ∑ i ∈ range (n x), p x i = 1 := by simpa [hx] using p_sum x (n x) le_rfl
      have he : (∑ i ∈ range (n x), p x i • (x + E i x)) = R x := by
        simp only [smul_add, sum_add_distrib, ← sum_smul, hs, one_smul, R]
      rw [← he]
      exact U.sum_mem fun i _ => U.smul_mem _ (hU i x)
  -- The larger scale controls both active corrections. Multiplication by that scale
  -- also removes the denominator from the total variation of the normalized weights.
  have bound (x y : L1) (hxy : d y ≤ d x) : ‖R x - R y‖ ≤ (1 + 14 * A) * ‖x - y‖ := by
    let N := max (n x) (n y)
    let D := ‖x - y‖
    have Nx : n x ≤ N := le_max_left ..
    have Ny : n y ≤ N := le_max_right ..
    have sx : ∑ i ∈ range N, p x i ≤ 1 := by rw [p_sum x N Nx]; split <;> norm_num
    have sy : ∑ i ∈ range N, p y i ≤ 1 := by rw [p_sum y N Ny]; split <;> norm_num
    have variation : d x * (∑ i ∈ range N, |p x i - p y i|) ≤ 12 * D := by
      have each (i : ℕ) : d x * |p x i - p y i| ≤ |b x i - b y i| + |d x - d y| *p y i := by
        rw [show d x * |p x i - p y i| = |d x * (p x i - p y i)| by
          rw [abs_mul, abs_of_nonneg (hd x)]]
        rw [show d x * (p x i - p y i) = (b x i - b y i) - (d x - d y) * p y i by
          rw [← pb x i, ← pb y i]; ring]
        simpa [abs_mul, abs_of_nonneg (pp y i)] using
          abs_sub (b x i - b y i) ((d x - d y) * p y i)
      rw [mul_sum]
      apply (sum_le_sum (fun i (_ : i ∈ range N) => each i)).trans
      rw [sum_add_distrib, ← mul_sum]
      have hv := band_variation (ht x) (ht y) N (htLip x y) (hdLip x y) (hvar x y N)
      change (∑ i ∈ range N, |b x i - b y i|) ≤ 11 * D at hv
      nlinarith [mul_le_mul_of_nonneg_left sy (abs_nonneg (d x - d y)), hdLip x y]
    have near (z : L1) (hz : d z ≤ d x) (i : ℕ) (hi : 0 < p z i) :
        ‖E i z‖ ≤ A * d x := by
      have hb : b z i ≠ 0 := by intro hb; simp [p, hb] at hi
      exact (hE i z (band_small (hd z) (ht z i) hb)).trans (by gcongr)
    have term (i : ℕ) : ‖p x i • E i x - p y i • E i y‖ ≤
        |p x i - p y i| *(A * d x) + (p x i + p y i) * (A * D) :=
      weighted_sub_le (pp x i) (pp y i)
        (mul_nonneg hA (norm_nonneg _)) (near x le_rfl i) (near y hxy i) (hELip i x y)
    rw [R_eq x N Nx, R_eq y N Ny, add_sub_add_comm, ← sum_sub_distrib]
    calc
      _ ≤ D + ‖∑ i ∈ range N, (p x i • E i x - p y i • E i y)‖ := norm_add_le _ _
      _ ≤ D + ∑ i ∈ range N, ‖p x i • E i x - p y i • E i y‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ D + ∑ i ∈ range N, (|p x i - p y i| *(A * d x) + (p x i + p y i) * (A * D)) := by
        gcongr with i hi; exact term i
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_add_distrib]
        have hD : 0 ≤ D := norm_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left variation hA,
          mul_le_mul_of_nonneg_right (add_le_add sx sy) (mul_nonneg hA hD)]
  refine ⟨⟨1 + 14 * A, by positivity⟩, fun x => ⟨R x, R_mem x⟩, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (R x) (R y) ≤ (1 + 14 * A) * dist x y
    rw [dist_eq_norm, dist_eq_norm]
    rcases le_total (d y) (d x) with h | h
    · exact bound x y h
    · simpa only [norm_sub_rev (R y) (R x), norm_sub_rev y x] using bound y x h
  · intro u
    exact Subtype.ext (R_zero u ((hdU u).mpr u.property))

section
open MeasureTheory

/-- Approximate a finite tuple at once, so that all coordinates use the same disjoint atoms. -/
private theorem partition_approx {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (f : ι → Lp ℝ 1 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (ι → ℝ)) (H : (ι → ℝ) → Lp ℝ 1 μ),
      (∀ a : (ι → ℝ) → ℝ, ‖∑ v ∈ s, a v • H v‖ = ∑ v ∈ s, |a v| * ‖H v‖) ∧
      ∀ i, ‖f i - ∑ v ∈ s, v i • H v‖ ≤ ε := by
  classical
  let F (ω : Ω) (i : ι) := f i ω
  have hF : Integrable F μ := integrable_pi_iff.mpr fun i => MeasureTheory.L1.integrable_coeFn (f i)
  let Y := hF.toL1 F
  obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp
    (Lp.simpleFunc.denseRange (μ := μ) (E := ι → ℝ) (p := 1) (by simp)) Y ε hε
  let g := Lp.simpleFunc.toSimpleFunc u
  let s := g.range.erase 0
  have mset (v : ι → ℝ) : MeasurableSet (g ⁻¹' {v}) := g.measurableSet_fiber v
  have mfin (v : ι → ℝ) (hv : v ≠ 0) : μ (g ⁻¹' {v}) ≠ ⊤ :=
    (g.measure_preimage_lt_top_of_integrable (MeasureTheory.L1.SimpleFunc.integrable u) hv).ne
  let H (v : ι → ℝ) : Lp ℝ 1 μ :=
    if h : v = 0 then 0 else indicatorConstLp 1 (mset v) (mfin v h) (1 : ℝ)
  have indicator (v : ι → ℝ) (h : v ∈ s) :
      ∀ᵐ ω ∂μ, H v ω = if g ω = v then 1 else 0 := by
    have hv : v ≠ 0 := (mem_erase.mp h).1
    dsimp [H]; rw [dif_neg hv]
    filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := mset v) (hμs := mfin v hv)
      (c := (1 : ℝ))] with ω hω
    simpa [Set.indicator_apply] using hω
  have allH : ∀ᵐ ω ∂μ, ∀ v ∈ s, H v ω = if g ω = v then 1 else 0 :=
    (s.eventually_all).mpr indicator
  have sum_eval (a : (ι → ℝ) → ℝ) :
      ∀ᵐ ω ∂μ, (∑ v ∈ s, a v • H v : Lp ℝ 1 μ) ω = if g ω ∈ s then a (g ω) else 0 := by
    have smul_ae : ∀ᵐ ω ∂μ, ∀ v ∈ s, (a v • H v : Lp ℝ 1 μ) ω = a v * H v ω :=
      (s.eventually_all).mpr fun v _ => Lp.coeFn_smul (a v) (H v)
    filter_upwards [Lp.coeFn_finsetSum s (fun v => a v • H v), smul_ae, allH] with ω h₁ h₂ h₃
    rw [h₁, Finset.sum_apply]
    calc
      _ = ∑ v ∈ s, (if g ω = v then a v else 0) := by
        apply sum_congr rfl; intro v hv; rw [h₂ v hv, h₃ v hv]; split <;> simp
      _ = _ := by simp
  refine ⟨s, H, ?_, ?_⟩
  · intro a
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    calc
      _ = ∫ ω, ∑ v ∈ s, |a v| * ‖H v ω‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [sum_eval a, allH] with ω he hh
        rw [he]
        have hs : (∑ v ∈ s, |a v| * ‖H v ω‖) = ∑ v ∈ s, (if g ω = v then |a v| else 0) := by
          apply sum_congr rfl; intro v hv; rw [hh v hv]; split <;> simp
        rw [hs]; by_cases h : g ω ∈ s <;> simp [h]
      _ = _ := by
        rw [integral_finsetSum]
        · simp [integral_const_mul, MeasureTheory.L1.norm_eq_integral_norm]
        · exact fun v _ => ((MeasureTheory.L1.integrable_coeFn (H v)).norm).const_mul _
  · intro i
    let P : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    let B := P.compLpL 1 μ
    have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one (fun y => by
      simpa [P] using norm_le_pi_norm y i)
    have hB : ‖B‖ ≤ 1 := (P.norm_compLpL_le (p := 1) (μ := μ)).trans hP
    have hy : B Y = f i := by
      apply Lp.ext
      filter_upwards [P.coeFn_compLp Y, hF.coeFn_toL1] with ω hp hf
      exact hp.trans (congrArg (fun z : ι → ℝ => z i) hf)
    have hg : B (u : Lp (ι → ℝ) 1 μ) = ∑ v ∈ s, v i • H v := by
      apply Lp.ext
      filter_upwards [P.coeFn_compLp (u : Lp (ι → ℝ) 1 μ),
        Lp.simpleFunc.toSimpleFunc_eq_toFun u, sum_eval (fun v => v i)] with ω hp hu' hs
      rw [hs]
      change (P.compLp (u : Lp (ι → ℝ) 1 μ)) ω = _
      rw [hp]
      change (u : Lp (ι → ℝ) 1 μ) ω i = _
      change g ω = (u : Lp (ι → ℝ) 1 μ) ω at hu'
      rw [← hu']
      by_cases h : g ω = 0
      · simp [s, h]
      · simp [s, h, g.mem_range_self]
    rw [← hy, ← hg, ← map_sub]
    calc
      _ ≤ ‖B‖ * ‖Y - (u : Lp (ι → ℝ) 1 μ)‖ := B.le_opNorm _
      _ ≤ 1 * ‖Y - (u : Lp (ι → ℝ) 1 μ)‖ := by gcongr
      _ ≤ ε := by simpa [dist_eq_norm] using hu.le

private theorem swap_sum {ι J E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (s : Finset J) (H : J → E) (a : J → ι → ℝ) (c : ι → ℝ) :
    ∑ i, c i • (∑ j ∈ s, a j i • H j) = ∑ j ∈ s, (∑ i, c i * a j i) • H j := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_smul]

/-- Lift disjoint atoms once and lift the small error on each coordinate separately.
This preserves each column exactly and bounds all their linear combinations. -/
private theorem lift_family {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    (Q : OMA.S_mo_173446.L1 →L[ℝ] Lp ℝ 1 μ) {C : ℝ} (hC : 0 ≤ C)
    (lift : Lp ℝ 1 μ → OMA.S_mo_173446.L1) (hl : ∀ v, Q (lift v) = v)
    (hl_norm : ∀ v, ‖lift v‖ ≤ C * ‖v‖) (f : ι → Lp ℝ 1 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ι → OMA.S_mo_173446.L1, (∀ i, Q (z i) = f i) ∧
      ∀ c : ι → ℝ, ‖∑ i, c i • z i‖ ≤ C * (‖∑ i, c i • f i‖ + 2 * ε*∑ i, |c i|) := by
  classical
  obtain ⟨s, H, hsum, happ⟩ := partition_approx μ f hε
  let G (i : ι) := ∑ v ∈ s, v i • H v
  let Z (i : ι) := ∑ v ∈ s, v i • lift (H v)
  refine ⟨fun i => Z i + lift (f i - G i), ?_, ?_⟩
  · intro i; simp [Z, G, hl]
  · intro c
    have err (V : ι → OMA.S_mo_173446.L1) (h : ∀ i, ‖V i‖ ≤ C * ε) :
        ‖∑ i, c i • V i‖ ≤ (C * ε)*∑ i, |c i| := by
      apply (norm_sum_le _ _).trans; rw [mul_sum]
      apply sum_le_sum; intro i _; rw [norm_smul, Real.norm_eq_abs, mul_comm (C * ε)]; gcongr; exact h i
    have errG : ‖∑ i, c i • (f i - G i)‖ ≤ ε*∑ i, |c i| := by
      apply (norm_sum_le _ _).trans; rw [mul_sum]
      apply sum_le_sum; intro i _; rw [norm_smul, Real.norm_eq_abs, mul_comm ε]; gcongr; exact happ i
    have gnorm : ‖∑ i, c i • G i‖ ≤ ‖∑ i, c i • f i‖ + ε*∑ i, |c i| := by
      simp_rw [smul_sub, sum_sub_distrib] at errG
      linarith [norm_sub_norm_le (∑ i, c i • G i) (∑ i, c i • f i),
        norm_sub_rev (∑ i, c i • f i) (∑ i, c i • G i)]
    have znorm : ‖∑ i, c i • Z i‖ ≤ C * ‖∑ i, c i • G i‖ := by
      dsimp [Z, G]
      rw [swap_sum, swap_sum, hsum, mul_sum]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum; intro v hv; rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hl_norm (H v)) (abs_nonneg _)).trans_eq (by ring)
    simp_rw [smul_add, sum_add_distrib]
    have re := err (fun i => lift (f i - G i)) (fun i => (hl_norm _).trans
      (mul_le_mul_of_nonneg_left (happ i) hC))
    nlinarith [norm_add_le (∑ i, c i • Z i) (∑ i, c i • lift (f i - G i)),
      mul_le_mul_of_nonneg_left gnorm hC]

end

private def unitVec (i : ℕ) : L1 := lp.single 1 i (1 : ℝ)

private def headVec (n : ℕ) (x : L1) : L1 := ∑ i : Fin n, x i • unitVec i

private def headMass (n : ℕ) (x : L1) := ∑ i ∈ range n, |x i|

private theorem headVec_eq (n : ℕ) (x : L1) :
    headVec n x = ∑ i ∈ range n, lp.single 1 i (x i) := by
  dsimp [headVec, unitVec]
  simp_rw [← lp.single_smul, smul_eq_mul, mul_one]
  exact Fin.sum_univ_eq_sum_range (fun i => lp.single 1 i (x i)) n

private theorem headMass_add_tail (n : ℕ) (x : L1) :
    headMass n x + ‖x - headVec n x‖ = ‖x‖ := by
  have h := lp.norm_compl_sum_single (p := 1) (by simp) x (range n)
  rw [headVec_eq]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] at h
  unfold headMass
  linarith only [h]

private theorem headMass_le (n : ℕ) (x : L1) : headMass n x ≤ ‖x‖ := by
  linarith [headMass_add_tail n x, norm_nonneg (x - headVec n x)]

private def decay (i : ℕ) : ℝ := (1 / 2:ℝ)^i

private theorem decay_pos (i : ℕ) : 0 < decay i := by unfold decay; positivity

private theorem decay_succ (i : ℕ) : decay (i + 1) = decay i / 2 := by simp [decay, pow_succ, div_eq_mul_inv]

private theorem decay_le (i : ℕ) : decay i ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem decay_budget (N : ℕ) : ∑ i ∈ range N, decay (i + 1) ≤ 1 := by
  suffices h : ∑ i ∈ range N, decay (i + 1) = 1 - decay N by linarith [decay_pos N]
  induction N with
  | zero => simp [decay]
  | succ n ih => rw [sum_range_succ, ih, decay_succ n]; ring

/-- The extra geometric term pays for simple-function approximation of the first coordinates. -/
private def tail (x : L1) (n : ℕ) : ℝ := ‖x‖ - headMass n x + decay n * ‖x‖

private theorem tail_zero (x : L1) : tail x 0 = 2 * ‖x‖ := by simp [tail, headMass, decay]; ring

private theorem tail_diff (x : L1) (n : ℕ) :
    tail x n - tail x (n + 1) = |x n| + decay (n + 1) * ‖x‖ := by
  rw [tail, tail, headMass, headMass, sum_range_succ, decay_succ]; ring

private theorem tail_mono (x : L1) (n : ℕ) : tail x (n + 1) ≤ tail x n := by
  linarith [tail_diff x n, abs_nonneg (x n), mul_nonneg (decay_pos (n + 1)).le (norm_nonneg x)]

private theorem tail_tendsto (x : L1) : Tendsto (tail x) atTop (𝓝 0) := by
  have hs : HasSum (fun i : ℕ => |x i|) ‖x‖ := by
    simpa using lp.hasSum_norm (p := 1) (by simp) x
  have ht : Tendsto (fun n => headMass n x) atTop (𝓝 ‖x‖) := hs.tendsto_sum_nat
  have hb : Tendsto decay atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  change Tendsto (fun n => ‖x‖ - headMass n x + decay n * ‖x‖) atTop (𝓝 0)
  simpa only [sub_self, zero_mul, add_zero] using
    ((tendsto_const_nhds (x := ‖x‖)).sub ht).add (hb.mul_const ‖x‖)

private theorem tail_variation (x y : L1) (N : ℕ) :
    (∑ i ∈ range N, |(tail x i - tail x (i + 1)) - (tail y i - tail y (i + 1))|) ≤ 2 * ‖x - y‖ := by
  calc
    _ ≤ ∑ i ∈ range N, (|(x - y) i| + decay (i + 1) * ‖x - y‖) := by
      apply sum_le_sum; intro i hi
      rw [tail_diff, tail_diff, show |x i| + decay (i + 1) * ‖x‖ - (|y i| + decay (i + 1) * ‖y‖) =
        (|x i| - |y i|) + decay (i + 1) * (‖x‖ - ‖y‖) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos (decay_pos _)]
      apply add_le_add
      · exact abs_norm_sub_norm_le (x i) (y i)
      · exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (decay_pos _).le
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      change headMass N (x - y) + _ ≤ _
      linarith [headMass_le N (x - y), mul_le_mul_of_nonneg_right (decay_budget N) (norm_nonneg (x - y))]

/-- For a quotient onto a real L₁(μ), head truncation followed by subtraction of
the lifted columns gives a kernel-valued linear map at each finite level. -/
private theorem quotient_retract {Ω : Type} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (U : Submodule ℝ L1) (Q : L1 →L[ℝ] MeasureTheory.Lp ℝ 1 μ)
    (hQ : Function.Surjective Q) (hker : ∀ x, Q x = 0 ↔ x ∈ U) :
    ∃ (K : NNReal) (r : L1 → U), LipschitzWith K r ∧ ∀ u : U, r u = u := by
  classical
  obtain ⟨C, hC, hpre⟩ := Q.exists_preimage_norm_le hQ
  choose lift hl hl_norm using hpre
  have finiteLifts (n : ℕ) :=
    lift_family Q hC.le lift hl hl_norm (fun j : Fin n => Q (unitVec j)) (decay_pos n)
  choose z hz hz_norm using finiteLifts
  let Z (n : ℕ) (x : L1) := ∑ j : Fin n, x j • z n j
  have Z_map (n : ℕ) (x : L1) : Q (Z n x) = Q (headVec n x) := by
    simp [Z, headVec, hz]
  have Z_bound (n : ℕ) (x : L1) :
      ‖Z n x‖ ≤ C * (‖Q (headVec n x)‖ + 2 * decay n * headMass n x) := by
    have hm : (∑ j : Fin n, |x j|) = headMass n x := Fin.sum_univ_eq_sum_range (fun i => |x i|) n
    rw [← hm]; simpa only [headVec, map_sum, map_smul] using hz_norm n (fun j => x j)
  let M := ‖Q‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let d (x : L1) := ‖Q x‖ / M
  have hd (x : L1) : 0 ≤ d x := div_nonneg (norm_nonneg _) hM.le
  have hMd (x : L1) : M * d x = ‖Q x‖ := by dsimp [d]; field_simp
  have hqnorm (x : L1) : ‖Q x‖ ≤ M * ‖x‖ := by
    apply (Q.le_opNorm x).trans; dsimp [M]; nlinarith [norm_nonneg x]
  have dnorm (x : L1) : d x ≤ ‖x‖ := by
    apply (div_le_iff₀ hM).mpr; simpa only [mul_comm] using hqnorm x
  have dlip (x y : L1) : |d x - d y| ≤ ‖x - y‖ := by
    dsimp [d]; rw [← sub_div, abs_div, abs_of_pos hM, div_le_iff₀ hM, mul_comm]
    exact (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact hqnorm _)
  let E (i : ℕ) (x : L1) := (headVec (i + 1) x - x) - Z (i + 1) x
  have emem (i : ℕ) (x : L1) : x + E i x ∈ U := by
    apply (hker _).mp
    change Q (x + ((headVec (i + 1) x - x) - Z (i + 1) x)) = 0
    rw [map_add, map_sub, map_sub, Z_map]; abel
  have esub (i : ℕ) (x y : L1) : E i (x - y) = E i x - E i y := by
    simp only [E, Z, headVec, lp.coeFn_sub, Pi.sub_apply, sub_smul, sum_sub_distrib]
    abel
  let B := 1 + C * (‖Q‖ + 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have etail (i : ℕ) (x : L1) : ‖E i x‖ ≤ B * tail x (i + 1) + C * M * d x := by
    let n := i + 1
    let u := ‖x - headVec n x‖
    let v := decay n * ‖x‖
    have hu : 0 ≤ u := norm_nonneg _
    have hv : 0 ≤ v := mul_nonneg (decay_pos n).le (norm_nonneg x)
    have ht : tail x n = u + v := by
      dsimp [tail, u, v]; linarith [headMass_add_tail n x]
    have qhead : ‖Q (headVec n x)‖ ≤ ‖Q x‖ + ‖Q‖ * u := by
      have h := norm_sub_norm_le (Q (headVec n x)) (Q x)
      rw [← map_sub] at h
      have hp := h.trans (Q.le_opNorm (headVec n x - x))
      rw [norm_sub_rev] at hp
      change ‖Q (headVec n x)‖ ≤ ‖Q x‖ + ‖Q‖ * ‖x - headVec n x‖
      linarith
    have zm : ‖Z n x‖ ≤ C * (‖Q x‖ + ‖Q‖ * u + 2 * v) := by
      apply (Z_bound n x).trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply add_le_add qhead
      dsimp [v]
      calc
        _ ≤ (2 * decay n) * ‖x‖ := mul_le_mul_of_nonneg_left (headMass_le n x) (mul_nonneg (by norm_num) (decay_pos n).le)
        _ = _ := by ring
    have tb : ‖E i x‖ ≤ u + ‖Z n x‖ := by
      simpa only [E, norm_sub_rev (headVec n x) x] using
        norm_sub_le (headVec n x - x) (Z n x)
    calc
      _ ≤ u + C * (‖Q x‖ + ‖Q‖ * u + 2 * v) := tb.trans (by linarith)
      _ = (1 + C * ‖Q‖) * u + (2 * C) * v + C * (M * d x) := by rw [hMd]; ring
      _ ≤ B * u + B * v + C * (M * d x) := by
        refine add_le_add ?_ le_rfl
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ hu
          dsimp [B]; linarith
        · apply mul_le_mul_of_nonneg_right _ hv
          dsimp [B]; nlinarith [mul_nonneg hC.le (norm_nonneg Q)]
      _ = B * tail x (i + 1) + C * M * d x := by change _ = B * tail x n + _; rw [ht]; ring
  let A := 2 * B + C * M
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have tall (n : ℕ) (x : L1) : tail x n ≤ 2 * ‖x‖ := by
    have h : 0 ≤ headMass n x := sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [tail]; nlinarith [mul_le_mul_of_nonneg_right (decay_le n) (norm_nonneg x)]
  refine glue U d tail hd ?_ dlip ?_ ?_ tail_mono tail_tendsto tail_variation E emem A hA ?_ ?_
  · intro x
    change ‖Q x‖ / M = 0 ↔ _
    simp [hM.ne', hker]
  · intro x; rw [tail_zero]; linarith [dnorm x]
  · intro x y; rw [tail_zero, tail_zero, ← mul_sub, abs_mul]
    norm_num; linarith [abs_norm_sub_norm_le x y]
  · intro i x y; rw [← esub]
    calc
      _ ≤ _ := etail i (x - y)
      _ ≤ B * (2 * ‖x - y‖) + C * M * ‖x - y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (tall _ _) hB)
          (mul_le_mul_of_nonneg_left (dnorm _) (mul_nonneg hC.le hM.le))
      _ = A * ‖x - y‖ := by dsimp [A]; ring
  · intro i x ht
    calc
      _ ≤ _ := etail i x
      _ ≤ B * (2 * d x) + C * M * d x := by gcongr
      _ = A * d x := by dsimp [A]; ring

end ChenRetraction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173446.main) := by
  rintro ⟨U, _, ⟨Ω, m, μ, ⟨e⟩⟩, h⟩
  let Q := e.toContinuousLinearMap.comp U.mkQL
  apply h
  apply ChenRetraction.quotient_retract U Q
  · exact e.surjective.comp U.mkQ_surjective
  · intro x
    change e (Submodule.Quotient.mk x) = 0 ↔ x ∈ U
    rw [← e.map_zero, e.injective.eq_iff]
    exact Submodule.Quotient.mk_eq_zero _
