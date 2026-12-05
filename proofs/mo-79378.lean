import OMAStatements.S_mo_79378

namespace SolPB79378

open MeasureTheory Set
open scoped Pointwise ENNReal

lemma thicken {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {r t : ℝ} (ht : 0 < t)
    (hrK : Metric.ball 0 r ⊆ K) {x y : E} (hx : x ∈ K) (hxy : dist y x < t * r) :
    y ∈ (1 + t) • K := by
  let u := t⁻¹ • (y - x)
  have huv : t • u = y - x := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hu' : u ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right]
    have h := hxy
    rw [dist_eq_norm, ← huv, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
    exact (mul_lt_mul_iff_right₀ ht).mp h
  have h₁ : 0 < 1 + t := by linarith
  have hmem : (1 / (1 + t)) • x + (t / (1 + t)) • u ∈ K :=
    hK hx (hrK hu') (by positivity) (by positivity) (by field_simp)
  refine ⟨_, hmem, ?_⟩
  dsimp only
  rw [smul_add, smul_smul, smul_smul]
  rw [show (1 + t) * (1 / (1 + t)) = 1 by field_simp,
    show (1 + t) * (t / (1 + t)) = t by field_simp, one_smul, huv]
  module

lemma inner_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {r t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hrK : Metric.ball 0 r ⊆ K) {x : E} (hx : x ∈ (1 - t) • K) :
    Metric.ball x (t * r) ⊆ interior K := by
  have hsub : Metric.ball x (t * r) ⊆ K := by
    rintro y hy
    obtain ⟨z, hz, rfl⟩ := hx
    let u := t⁻¹ • (y - (1 - t) • z)
    have huv : t • u = y - (1 - t) • z := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have hu : u ∈ K := by
      apply hrK
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm, ← huv, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hy
      exact (mul_lt_mul_iff_right₀ ht).mp hy
    have hv := hK hz hu (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
    rw [huv] at hv
    convert hv using 1
    module
  exact interior_maximal hsub Metric.isOpen_ball

lemma narrow (n : ℕ) (hn : 0 < n) :
    (1 + 1 / (4 * (n : ℝ))) ^ n ≤ 2 * (1 - 1 / (4 * (n : ℝ))) ^ n := by
  let t : ℝ := 1 / (4 * (n : ℝ))
  change (1 + t) ^ n ≤ 2 * (1 - t) ^ n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < t := by dsimp [t]; positivity
  have hnt : (n : ℝ) * t = 1 / 4 := by dsimp [t]; field_simp
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht₄ : t ≤ 1 / 4 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h1)]
  have hlow := one_add_mul_le_pow (a := -t) (show -2 ≤ -t by linarith) n
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg, hnt] at hlow
  have hprod : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  have hcomp : ((1 - t) * (1 + t)) ^ n ≤ 1 := by
    apply pow_le_one₀ (mul_nonneg (by linarith) (by linarith))
    rw [← hprod]
    nlinarith
  rw [mul_pow] at hcomp
  have hb : (0 : ℝ) ≤ (1 + t) ^ n := by positivity
  have h34 : (3 / 4 : ℝ) ≤ (1 - t) ^ n := by linarith
  have hquarter := mul_le_mul_of_nonneg_right h34 hb
  have hu : (1 + t) ^ n ≤ 4 / 3 := by linarith
  linarith

end SolPB79378

open MeasureTheory Set
open scoped Pointwise ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_79378.main := by
  intro E ι _ _ _ _ _ μ _ K C P I r δ v hKc hKv hr hrK hv hCm hCv hCd hcover hdiam hP hI
  dsimp only
  let n := Module.finrank ℝ E
  have hcount (J : Finset ι) : μ.real (⋃ i ∈ J, C i) = (J.card : ℝ) * v := by
    rw [measureReal_biUnion_finset₀ (fun _ _ _ _ h => hCd h)
      (fun i _ => (hCm i).nullMeasurableSet) (fun i _ => (hCv i).1)]
    simp_rw [(hCv _).2]
    simp
  have hscale {s : ℝ} (hs : 0 ≤ s) : μ.real (s • K) = s ^ n * μ.real K := by
    rw [measureReal_def, μ.addHaar_smul_of_nonneg hs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hs _), measureReal_def]
  have hcompact (s : ℝ) : IsCompact (s • K) := by
    exact hKc.image (continuous_const_smul s)
  have bound (t : ℝ) (ht : 0 < t) (ht' : t < 1) (hδ : δ < t * r) :
      0 < I.card ∧ (P.card : ℝ) * (1 - t) ^ n ≤
        (I.card : ℝ) * ((1 + t) ^ n - (1 - t) ^ n) := by
    let L : Set E := (1 - t) • K
    let U : Set E := (1 + t) • K
    let B : Set E := ⋃ i ∈ P, C i
    let G : Set E := ⋃ i ∈ I, C i
    have hb (x : E) (hx : x ∈ L) : Metric.ball x (t * r) ⊆ interior K :=
      SolPB79378.inner_ball hKv ht ht' hrK hx
    have hL : L ⊆ G := by
      intro x hx
      obtain ⟨i, hi⟩ := hcover x (interior_subset (hb x hx (Metric.mem_ball_self (mul_pos ht hr))))
      refine mem_iUnion₂.mpr ⟨i, (hI i).mpr ?_, hi⟩
      intro y hy
      exact interior_subset (hb x hx (lt_of_le_of_lt (hdiam i y hy x hi) hδ))
    have hzero : (0 : E) ∈ L := by
      refine ⟨0, hrK (Metric.mem_ball_self hr), smul_zero _⟩
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hL hzero)
    refine ⟨Finset.card_pos.mpr ⟨i, hi⟩, ?_⟩
    have hG : G ⊆ K := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact (hI i).mp hi hxi
    have hB : B ⊆ U := by
      intro y hy
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
      obtain ⟨x, hxi, hxf⟩ := (hP i).mp hi
      have hx : x ∈ K := by simpa [hKc.isClosed.closure_eq] using frontier_subset_closure hxf
      exact SolPB79378.thicken hKv ht hrK hx (lt_of_le_of_lt (hdiam i y hyi x hxi) hδ)
    have hLU : L ⊆ U := by
      intro x hx
      have hk : x ∈ K := interior_subset (hb x hx (Metric.mem_ball_self (mul_pos ht hr)))
      exact SolPB79378.thicken hKv ht hrK hk (by simpa using mul_pos ht hr)
    have hLB : L ∩ B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx.2
      obtain ⟨y, hyi, hyf⟩ := (hP i).mp hi
      exact hyf.2 (hb x hx.1 (lt_of_le_of_lt (hdiam i y hyi x hxi) hδ))
    have hLfin : μ L ≠ ∞ := (hcompact (1 - t)).measure_lt_top.ne
    have hUfin : μ U ≠ ∞ := (hcompact (1 + t)).measure_lt_top.ne
    have hBfin : μ B ≠ ∞ := measure_ne_top_of_subset hB hUfin
    have hGfin : μ G ≠ ∞ := measure_ne_top_of_subset hG hKc.measure_lt_top.ne
    have hBm : MeasurableSet B := MeasurableSet.biUnion P.finite_toSet.countable (fun _ _ => hCm _)
    have hLcount : (1 - t) ^ n * μ.real K ≤ (I.card : ℝ) * v := by
      have h := measureReal_mono hL hGfin
      change μ.real ((1 - t) • K) ≤ μ.real (⋃ i ∈ I, C i) at h
      rwa [hscale (sub_nonneg.mpr ht'.le), hcount] at h
    have hBcount : (P.card : ℝ) * v ≤ ((1 + t) ^ n - (1 - t) ^ n) * μ.real K := by
      have h := measureReal_mono (union_subset hLU hB) hUfin
      have he := measureReal_union_add_inter hBm hLfin hBfin
      rw [hLB, measureReal_empty, add_zero] at he
      rw [he] at h
      change μ.real ((1 - t) • K) + μ.real (⋃ i ∈ P, C i) ≤ μ.real ((1 + t) • K) at h
      rw [hscale (sub_nonneg.mpr ht'.le), hcount, hscale (by linarith : 0 ≤ 1 + t)] at h
      linarith only [h]
    have hlo : 0 ≤ (1 - t) ^ n := pow_nonneg (by linarith) _
    have hd : 0 ≤ (1 + t) ^ n - (1 - t) ^ n := by
      apply sub_nonneg.mpr
      gcongr
      linarith
    apply (mul_le_mul_iff_right₀ hv).mp
    nlinarith only [mul_le_mul_of_nonneg_right hBcount hlo, mul_le_mul_of_nonneg_right hLcount hd]
  refine ⟨bound, ?_⟩
  intro hn hδ
  let t : ℝ := 1 / (4 * (n : ℝ))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t < 1 := by
    dsimp [t]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hr' : r / (8 * (n : ℝ)) < t * r := by
    dsimp [t]
    have he : r / (8 * (n : ℝ)) = (1 / (4 * (n : ℝ))) * r / 2 := by
      field_simp
      ring
    rw [he]
    have hp : 0 < (1 / (4 * (n : ℝ))) * r := by positivity
    linarith
  have hb := (bound t ht ht' (hδ.trans_lt hr')).2
  have hsmall := SolPB79378.narrow n hn
  change (1 + t) ^ n ≤ 2 * (1 - t) ^ n at hsmall
  have hi : (0 : ℝ) ≤ (I.card : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hsmall hi
  have hp : 0 < (1 - t) ^ n := by positivity
  have hc : (P.card : ℝ) * (1 - t) ^ n ≤ (I.card : ℝ) * (1 - t) ^ n := by
    nlinarith only [hb, hm]
  have hc' : (P.card : ℝ) ≤ (I.card : ℝ) := (mul_le_mul_iff_left₀ hp).mp hc
  exact_mod_cast hc'
