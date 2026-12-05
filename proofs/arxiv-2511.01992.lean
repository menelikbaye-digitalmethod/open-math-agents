import OMAStatements.S_arxiv_2511_01992

/-!
Proof of Theorem 1 of arXiv 2511.01992 (characterization of the Gauss-Kuzmin measure by the
reversal symmetry of fundamental intervals), following the argument of the paper.

* `mat a` holds the entries of the convergent matrix `∏ [[0, 1], [1, aᵢ]]`, so that
  `cfMap a y = (p1 y + p2) / (q1 y + q2)`. Reversing the string transposes the matrix.
* Changing variables, `μ(I(a)) = ∫_0^1 f(cfMap a y) / (q1 y + q2)^2 dy`.
* Lemma 3.1: comparing the strings `(a, t)` and `(t, reverse a)`, multiplying by `t^2` and letting
  `t → ∞` (dominated convergence) gives `f(r) = f(0) / (1 + r)` for `r = [0; a₁, …, aₙ]`.
* Every irrational `x ∈ (0, 1)` is `cfMap a y` for strings `a` of every length (Gauss map), and
  `|cfMap a y - cfMap a 0| ≤ 1 / q2 ≤ 1 / length`, so these `r` are dense in `[0, 1]`. Continuity
  gives `f(x) = f(0) / (1 + x)`, and the normalization `∫ f = 1` gives `f(0) = 1 / log 2`.
-/

namespace OMA.GaussKuzmin

open OMA.S_arxiv_2511_01992 MeasureTheory Set Filter Topology

/-- Entries `[[p1, p2], [q1, q2]]` of the convergent matrix `∏ [[0, 1], [1, aᵢ]]`. -/
structure M4 where
  p1 : ℕ
  p2 : ℕ
  q1 : ℕ
  q2 : ℕ

def mat : List ℕ → M4
  | [] => ⟨1, 0, 0, 1⟩
  | a :: l => ⟨(mat l).q1, (mat l).q2, a * (mat l).q1 + (mat l).p1, a * (mat l).q2 + (mat l).p2⟩

def Pos (l : List ℕ) : Prop := ∀ k ∈ l, 0 < k

theorem pos_tail {a : ℕ} {l : List ℕ} (h : Pos (a :: l)) : Pos l := fun k hk => h k (by simp [hk])
theorem pos_head {a : ℕ} {l : List ℕ} (h : Pos (a :: l)) : 0 < a := h a (by simp)

theorem mat_append (l : List ℕ) (t : ℕ) :
    mat (l ++ [t]) = ⟨(mat l).p2, (mat l).p1 + t * (mat l).p2, (mat l).q2, (mat l).q1 + t * (mat l).q2⟩ := by
  induction l with
  | nil => simp [mat]
  | cons a l ih =>
    simp only [List.cons_append, mat, ih, M4.mk.injEq, true_and]
    ring

theorem mat_reverse (l : List ℕ) :
    mat l.reverse = ⟨(mat l).p1, (mat l).q1, (mat l).p2, (mat l).q2⟩ := by
  induction l with
  | nil => simp [mat]
  | cons a l ih =>
    rw [List.reverse_cons, mat_append, ih]
    simp only [mat, M4.mk.injEq]
    exact ⟨trivial, by ring, trivial, by ring⟩

theorem det_mat (l : List ℕ) :
    ((mat l).p1 : ℤ) * (mat l).q2 - (mat l).p2 * (mat l).q1 = 1 ∨
      ((mat l).p1 : ℤ) * (mat l).q2 - (mat l).p2 * (mat l).q1 = -1 := by
  induction l with
  | nil => simp [mat]
  | cons a l ih =>
    simp only [mat]
    push_cast
    rcases ih with h | h
    · right; linear_combination -h
    · left; linear_combination -h

theorem det_sq (l : List ℕ) :
    (((mat l).p1 : ℝ) * (mat l).q2 - (mat l).p2 * (mat l).q1) ^ 2 = 1 := by
  rcases det_mat l with h | h
  · have : ((mat l).p1 : ℝ) * (mat l).q2 - (mat l).p2 * (mat l).q1 = 1 := by exact_mod_cast h
    rw [this]; norm_num
  · have : ((mat l).p1 : ℝ) * (mat l).q2 - (mat l).p2 * (mat l).q1 = -1 := by exact_mod_cast h
    rw [this]; norm_num

theorem q2_ge (l : List ℕ) (hl : Pos l) : l.length ≤ (mat l).q2 ∧ (l ≠ [] → 1 ≤ (mat l).p2) ∧
    1 ≤ (mat l).q2 := by
  induction l with
  | nil => simp [mat]
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (pos_tail hl)
    have ha := pos_head hl
    simp only [mat, List.length_cons]
    refine ⟨?_, fun _ => h3, ?_⟩
    · rcases l with _ | ⟨b, l⟩
      · simp [mat]; omega
      · have := h2 (by simp)
        nlinarith
    · nlinarith

theorem cfMap_eq (l : List ℕ) (hl : Pos l) (y : ℝ) (hy : 0 ≤ y) :
    cfMap l y = ((mat l).p1 * y + (mat l).p2) / ((mat l).q1 * y + (mat l).q2) := by
  induction l with
  | nil => simp [cfMap, mat]
  | cons a l ih =>
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast pos_head hl
    have hq : (1 : ℝ) ≤ (mat l).q2 := by exact_mod_cast (q2_ge l (pos_tail hl)).2.2
    have hd : (0 : ℝ) < (mat l).q1 * y + (mat l).q2 := by positivity
    simp only [cfMap, mat, ih (pos_tail hl)]
    push_cast
    have : (0 : ℝ) < a * ((mat l).q1 * y + (mat l).q2) + ((mat l).p1 * y + (mat l).p2) := by positivity
    field_simp
    ring

theorem cfMap_mem (l : List ℕ) (hl : Pos l) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    cfMap l y ∈ Icc (0 : ℝ) 1 := by
  induction l with
  | nil => simpa [cfMap] using hy
  | cons a l ih =>
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast pos_head hl
    obtain ⟨h0, h1⟩ := ih (pos_tail hl)
    simp only [cfMap]
    constructor
    · positivity
    · rw [div_le_one (by linarith)]; linarith

theorem integral_fund (l : List ℕ) (hl : Pos l) (g : ℝ → ℝ) :
    ∫ x in fundInterval l, g x =
      ∫ y in Ico (0 : ℝ) 1, g (cfMap l y) / (((mat l).q1 : ℝ) * y + (mat l).q2) ^ 2 := by
  set p1 : ℝ := ((mat l).p1 : ℝ)
  set p2 : ℝ := ((mat l).p2 : ℝ)
  set q1 : ℝ := ((mat l).q1 : ℝ)
  set q2 : ℝ := ((mat l).q2 : ℝ) with hq2d
  have hq2 : (1 : ℝ) ≤ q2 := by rw [hq2d]; exact_mod_cast (q2_ge l hl).2.2
  have hq1 : (0 : ℝ) ≤ q1 := Nat.cast_nonneg _
  have hden : ∀ y : ℝ, 0 ≤ y → 0 < q1 * y + q2 := fun y hy => by positivity
  have hdet : (p1 * q2 - p2 * q1) ^ 2 = 1 := det_sq l
  have hderiv : ∀ y ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (cfMap l)
      ((p1 * (q1 * y + q2) - (p1 * y + p2) * q1) / (q1 * y + q2) ^ 2) (Ico 0 1) y := by
    intro y hy
    have h1 : HasDerivAt (fun z => p1 * z + p2) p1 y := by
      simpa using ((hasDerivAt_id y).const_mul p1).add_const p2
    have h2 : HasDerivAt (fun z => q1 * z + q2) q1 y := by
      simpa using ((hasDerivAt_id y).const_mul q1).add_const q2
    have h3 := (h1.div h2 (hden y hy.1).ne').hasDerivWithinAt (s := Ico 0 1)
    exact h3.congr (fun z hz => cfMap_eq l hl z hz.1) (cfMap_eq l hl y hy.1)
  have hinj : InjOn (cfMap l) (Ico 0 1) := by
    intro y hy z hz hyz
    rw [cfMap_eq l hl y hy.1, cfMap_eq l hl z hz.1] at hyz
    have hy' := hden y hy.1
    have hz' := hden z hz.1
    rw [div_eq_div_iff hy'.ne' hz'.ne'] at hyz
    have : (p1 * q2 - p2 * q1) * (y - z) = 0 := by linear_combination hyz
    rcases mul_eq_zero.1 this with h | h
    · rw [h] at hdet; norm_num at hdet
    · linarith
  rw [fundInterval, integral_image_eq_integral_abs_deriv_smul measurableSet_Ico hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ico (fun y hy => ?_)
  have hy' := hden y hy.1
  have habs : |p1 * (q1 * y + q2) - (p1 * y + p2) * q1| = 1 := by
    have : p1 * (q1 * y + q2) - (p1 * y + p2) * q1 = p1 * q2 - p2 * q1 := by ring
    rw [this]
    have := abs_mul_abs_self (p1 * q2 - p2 * q1)
    nlinarith [abs_nonneg (p1 * q2 - p2 * q1), sq_abs (p1 * q2 - p2 * q1)]
  simp only [smul_eq_mul]
  rw [abs_div, habs, abs_of_pos (by positivity)]
  ring

theorem ptlim (f : ℝ → ℝ) (A B C D : ℝ) (hD : 0 < D) (hC : 0 ≤ C)
    (hf : ContinuousWithinAt f (Icc 0 1) (B / D))
    (hmem : ∀ t : ℕ, 1 ≤ t → (A + t * B) / (C + t * D) ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t : ℕ => (t : ℝ) ^ 2 * f ((A + t * B) / (C + t * D)) / (C + t * D) ^ 2) atTop
      (𝓝 (f (B / D) / D ^ 2)) := by
  have hu : Tendsto (fun t : ℕ => ((t : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hg : Tendsto (fun u : ℝ => (A * u + B) / (C * u + D)) (𝓝 0) (𝓝 (B / D)) := by
    have : ContinuousAt (fun u : ℝ => (A * u + B) / (C * u + D)) 0 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simp [hD.ne']
    simpa using this.tendsto
  have hw : Tendsto (fun u : ℝ => 1 / (C * u + D) ^ 2) (𝓝 0) (𝓝 (1 / D ^ 2)) := by
    have : ContinuousAt (fun u : ℝ => 1 / (C * u + D) ^ 2) 0 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simp [hD.ne']
    simpa using this.tendsto
  have harg : Tendsto (fun t : ℕ => (A + t * B) / (C + t * D)) atTop (𝓝[Icc 0 1] (B / D)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(hg.comp hu).congr' ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have htp : (0 : ℝ) < t := by exact_mod_cast ht
      simp only [Function.comp]
      field_simp
    · filter_upwards [eventually_ge_atTop 1] with t ht using hmem t ht
  have h1 := (hf.tendsto.comp harg).mul (hw.comp hu)
  rw [show f (B / D) / D ^ 2 = f (B / D) * (1 / D ^ 2) by ring]
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  have : (0 : ℝ) < C + t * D := by positivity
  simp only [Function.comp]
  field_simp

theorem cont_cf (l : List ℕ) (hl : Pos l) : ContinuousOn (cfMap l) (Ici 0) := by
  have hq2 : (1 : ℝ) ≤ (mat l).q2 := by exact_mod_cast (q2_ge l hl).2.2
  refine ContinuousOn.congr (f := fun y : ℝ => (((mat l).p1 : ℝ) * y + (mat l).p2) /
    (((mat l).q1 : ℝ) * y + (mat l).q2)) ?_ (fun y hy => cfMap_eq l hl y hy)
  refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun y hy => ?_)
  have : (0 : ℝ) ≤ y := hy
  positivity

theorem cont_fcf (l : List ℕ) (hl : Pos l) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (fun y => f (cfMap l y)) (Ico 0 1) :=
  hf.comp ((cont_cf l hl).mono Ico_subset_Ici_self)
    (fun y hy => cfMap_mem l hl y ⟨hy.1, hy.2.le⟩)

theorem integral_inv_sq (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    ∫ y in Ico (0 : ℝ) 1, 1 / (p * y + q) ^ 2 = 1 / (q * (p + q)) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y => y / (q * (p * y + q))) (1 / (p * x + q) ^ 2) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h0 : 0 < p * x + q := by nlinarith [hx.1]
    have h1 : HasDerivAt (fun y => q * (p * y + q)) (q * p) x := by
      simpa using (((hasDerivAt_id x).const_mul p).add_const q).const_mul q
    have h2 := (hasDerivAt_id' x).div h1 (by positivity)
    refine h2.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx => ?_)
    rw [uIcc_of_le zero_le_one] at hx
    have : 0 < p * x + q := by nlinarith [hx.1]
    positivity

theorem key (l : List ℕ) (hl : Pos l) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1))
    (hsym : ∀ t : ℕ, 1 ≤ t →
      ∫ x in fundInterval (l ++ [t]), f x = ∫ x in fundInterval (t :: l.reverse), f x) :
    f (cfMap l 0) = f 0 / (1 + cfMap l 0) := by
  set p1 : ℝ := ((mat l).p1 : ℝ) with hp1d
  set p2 : ℝ := ((mat l).p2 : ℝ) with hp2d
  set q1 : ℝ := ((mat l).q1 : ℝ) with hq1d
  set q2 : ℝ := ((mat l).q2 : ℝ) with hq2d
  have hq2 : (1 : ℝ) ≤ q2 := by rw [hq2d]; exact_mod_cast (q2_ge l hl).2.2
  have hq1 : (0 : ℝ) ≤ q1 := by rw [hq1d]; positivity
  have hp1 : (0 : ℝ) ≤ p1 := by rw [hp1d]; positivity
  have hp2 : (0 : ℝ) ≤ p2 := by rw [hp2d]; positivity
  have hr : cfMap l 0 = p2 / q2 := by rw [cfMap_eq l hl 0 le_rfl]; simp [hp2d, hq2d]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hpos1 : ∀ t : ℕ, 1 ≤ t → Pos (l ++ [t]) := by
    intro t ht k hk
    rcases List.mem_append.1 hk with h | h
    · exact hl k h
    · simp at h; omega
  have hpos2 : ∀ t : ℕ, 1 ≤ t → Pos (t :: l.reverse) := by
    intro t ht k hk
    rcases List.mem_cons.1 hk with h | h
    · omega
    · exact hl k (List.mem_reverse.1 h)
  have hm1 : ∀ t : ℕ, (mat (l ++ [t])).q1 = (mat l).q2 ∧
      (mat (l ++ [t])).q2 = (mat l).q1 + t * (mat l).q2 ∧
      (mat (l ++ [t])).p1 = (mat l).p2 ∧ (mat (l ++ [t])).p2 = (mat l).p1 + t * (mat l).p2 := by
    intro t; rw [mat_append]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hm2 : ∀ t : ℕ, (mat (t :: l.reverse)).q1 = t * (mat l).p2 + (mat l).p1 ∧
      (mat (t :: l.reverse)).q2 = t * (mat l).q2 + (mat l).q1 ∧
      (mat (t :: l.reverse)).p1 = (mat l).p2 ∧ (mat (t :: l.reverse)).p2 = (mat l).q2 := by
    intro t; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mat, mat_reverse]
  -- the two sides as integrals over `[0, 1)`
  have hL : ∀ t : ℕ, 1 ≤ t → (t : ℝ) ^ 2 * ∫ x in fundInterval (l ++ [t]), f x =
      ∫ y in Ico (0 : ℝ) 1, (t : ℝ) ^ 2 * f (cfMap (l ++ [t]) y) / (q2 * y + q1 + t * q2) ^ 2 := by
    intro t ht
    rw [integral_fund _ (hpos1 t ht), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ico (fun y hy => ?_)
    obtain ⟨a1, a2, -, -⟩ := hm1 t
    simp only [a1, a2]
    push_cast
    ring
  have hR : ∀ t : ℕ, 1 ≤ t → (t : ℝ) ^ 2 * ∫ x in fundInterval (t :: l.reverse), f x =
      ∫ y in Ico (0 : ℝ) 1, (t : ℝ) ^ 2 * f (cfMap (t :: l.reverse) y) /
        (p1 * y + q1 + t * (p2 * y + q2)) ^ 2 := by
    intro t ht
    rw [integral_fund _ (hpos2 t ht), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ico (fun y hy => ?_)
    obtain ⟨a1, a2, -, -⟩ := hm2 t
    simp only [a1, a2]
    push_cast
    ring
  -- limits by dominated convergence
  have lim1 : Tendsto (fun t : ℕ => ∫ y in Ico (0 : ℝ) 1,
      (t : ℝ) ^ 2 * f (cfMap (l ++ [t]) y) / (q2 * y + q1 + t * q2) ^ 2) atTop
      (𝓝 (∫ y in Ico (0 : ℝ) 1, f (p2 / q2) / q2 ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ico
      refine ContinuousOn.div (continuousOn_const.mul (cont_fcf _ (hpos1 t ht) f hf))
        (by fun_prop) (fun y hy => ?_)
      have : (0 : ℝ) < q2 * y + q1 + t * q2 := by
        have : (0 : ℝ) ≤ y := hy.1
        have : (1 : ℝ) ≤ t := by exact_mod_cast ht
        positivity
      exact pow_ne_zero _ this.ne'
    · filter_upwards [eventually_ge_atTop 1] with t ht
      refine ae_restrict_of_forall_mem measurableSet_Ico (fun y hy => ?_)
      have hy0 : (0 : ℝ) ≤ y := hy.1
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hfb := hM _ (cfMap_mem _ (hpos1 t ht) y ⟨hy.1, hy.2.le⟩)
      have hden : (t : ℝ) ≤ q2 * y + q1 + t * q2 := by nlinarith
      have hden0 : (0 : ℝ) < q2 * y + q1 + t * q2 := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (t : ℝ)),
        abs_of_nonneg (sq_nonneg (q2 * y + q1 + t * q2))]
      rw [div_le_iff₀ (by positivity)]
      have : (t : ℝ) ^ 2 ≤ (q2 * y + q1 + t * q2) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hden 2
      rw [Real.norm_eq_abs] at hfb
      nlinarith [mul_le_mul this hfb (abs_nonneg _) (by positivity)]
    · exact integrable_const M
    · refine ae_restrict_of_forall_mem measurableSet_Ico (fun y hy => ?_)
      have hy0 : (0 : ℝ) ≤ y := hy.1
      have h := ptlim f (p2 * y + p1) p2 (q2 * y + q1) q2 (by linarith) (by positivity)
        (hf _ (by rw [← hr]; exact cfMap_mem l hl 0 ⟨le_rfl, zero_le_one⟩)) (fun t ht => by
          have := cfMap_mem _ (hpos1 t ht) y ⟨hy.1, hy.2.le⟩
          rw [cfMap_eq _ (hpos1 t ht) y hy0] at this
          obtain ⟨a1, a2, a3, a4⟩ := hm1 t
          rw [a1, a2, a3, a4] at this
          push_cast at this
          convert this using 2 <;> ring)
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      rw [cfMap_eq _ (hpos1 t ht) y hy0]
      obtain ⟨a1, a2, a3, a4⟩ := hm1 t
      rw [a1, a2, a3, a4]
      push_cast
      simp only [← hp1d, ← hp2d, ← hq1d, ← hq2d]
      ring_nf
  have lim2 : Tendsto (fun t : ℕ => ∫ y in Ico (0 : ℝ) 1, (t : ℝ) ^ 2 *
      f (cfMap (t :: l.reverse) y) / (p1 * y + q1 + t * (p2 * y + q2)) ^ 2) atTop
      (𝓝 (∫ y in Ico (0 : ℝ) 1, f 0 * (1 / (p2 * y + q2) ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ico
      refine ContinuousOn.div (continuousOn_const.mul (cont_fcf _ (hpos2 t ht) f hf))
        (by fun_prop) (fun y hy => ?_)
      have : (0 : ℝ) < p1 * y + q1 + t * (p2 * y + q2) := by
        have : (0 : ℝ) ≤ y := hy.1
        have : (1 : ℝ) ≤ t := by exact_mod_cast ht
        positivity
      exact pow_ne_zero _ this.ne'
    · filter_upwards [eventually_ge_atTop 1] with t ht
      refine ae_restrict_of_forall_mem measurableSet_Ico (fun y hy => ?_)
      have hy0 : (0 : ℝ) ≤ y := hy.1
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hfb := hM _ (cfMap_mem _ (hpos2 t ht) y ⟨hy.1, hy.2.le⟩)
      have hden : (t : ℝ) ≤ p1 * y + q1 + t * (p2 * y + q2) := by
        have : (t : ℝ) * 1 ≤ t * q2 := mul_le_mul_of_nonneg_left hq2 (by positivity)
        nlinarith [mul_nonneg hp1 hy0, mul_nonneg (by positivity : (0 : ℝ) ≤ t) (mul_nonneg hp2 hy0)]
      have hden0 : (0 : ℝ) < p1 * y + q1 + t * (p2 * y + q2) := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (t : ℝ)),
        abs_of_nonneg (sq_nonneg (p1 * y + q1 + t * (p2 * y + q2)))]
      rw [div_le_iff₀ (by positivity)]
      have : (t : ℝ) ^ 2 ≤ (p1 * y + q1 + t * (p2 * y + q2)) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hden 2
      rw [Real.norm_eq_abs] at hfb
      nlinarith [mul_le_mul this hfb (abs_nonneg _) (by positivity)]
    · exact integrable_const M
    · refine ae_restrict_of_forall_mem measurableSet_Ico (fun y hy => ?_)
      have hy0 : (0 : ℝ) ≤ y := hy.1
      have h := ptlim f (p2 * y + q2) 0 (p1 * y + q1) (p2 * y + q2) (by positivity) (by positivity)
        (by rw [zero_div]; exact hf 0 ⟨le_rfl, zero_le_one⟩) (fun t ht => by
          have := cfMap_mem _ (hpos2 t ht) y ⟨hy.1, hy.2.le⟩
          rw [cfMap_eq _ (hpos2 t ht) y hy0] at this
          obtain ⟨a1, a2, a3, a4⟩ := hm2 t
          rw [a1, a2, a3, a4] at this
          push_cast at this
          convert this using 2 <;> ring)
      rw [zero_div] at h
      rw [show f 0 * (1 / (p2 * y + q2) ^ 2) = f 0 / (p2 * y + q2) ^ 2 by ring]
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with t ht
      rw [cfMap_eq _ (hpos2 t ht) y hy0]
      obtain ⟨a1, a2, a3, a4⟩ := hm2 t
      rw [a1, a2, a3, a4]
      push_cast
      simp only [← hp1d, ← hp2d, ← hq1d, ← hq2d]
      ring_nf
  have heq : (∫ y in Ico (0 : ℝ) 1, f (p2 / q2) / q2 ^ 2) =
      ∫ y in Ico (0 : ℝ) 1, f 0 * (1 / (p2 * y + q2) ^ 2) := by
    refine tendsto_nhds_unique lim1 (lim2.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [← hL t ht, ← hR t ht, hsym t ht]
  rw [integral_const_mul, integral_inv_sq p2 q2 hp2 (by linarith), setIntegral_const] at heq
  simp only [Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal zero_le_one, measureReal_def,
    smul_eq_mul, one_mul] at heq
  rw [hr]
  have hq2p : (0 : ℝ) < q2 := by linarith
  have hpq : (0 : ℝ) < p2 + q2 := by linarith
  have e1 : f (p2 / q2) = q2 ^ 2 * (f 0 * (1 / (q2 * (p2 + q2)))) := by
    rw [← heq]; field_simp
  rw [e1]
  field_simp
  ring

theorem gauss_exists (n : ℕ) : ∀ x : ℝ, Irrational x → x ∈ Ioo (0 : ℝ) 1 →
    ∃ l : List ℕ, l.length = n ∧ Pos l ∧ ∃ y ∈ Icc (0 : ℝ) 1, x = cfMap l y := by
  induction n with
  | zero =>
    intro x _ hx
    exact ⟨[], rfl, fun k hk => by simp at hk, x, ⟨hx.1.le, hx.2.le⟩, rfl⟩
  | succ n ih =>
    intro x hirr hx
    have hx0 := hx.1
    have hinv : 1 < 1 / x := by rw [lt_div_iff₀ hx0]; linarith [hx.2]
    set a := ⌊1 / x⌋₊ with ha
    have ha1 : 1 ≤ a := Nat.le_floor (by simpa using hinv.le)
    have hfl : (a : ℝ) ≤ 1 / x := Nat.floor_le (by linarith)
    have hfl2 : 1 / x < a + 1 := Nat.lt_floor_add_one _
    set z := 1 / x - a with hz
    have hzirr : Irrational z := by
      rw [hz, one_div]
      exact hirr.inv.sub_natCast a
    have hz0 : 0 < z := by
      rcases (sub_nonneg.2 hfl).lt_or_eq with h | h
      · exact h
      · exfalso; apply hzirr; rw [hz, ← h]; exact ⟨0, by simp⟩
    have hz1 : z < 1 := by rw [hz]; linarith
    obtain ⟨l, hlen, hl, y, hy, hzy⟩ := ih z hzirr ⟨hz0, hz1⟩
    refine ⟨a :: l, by simp [hlen], ?_, y, hy, ?_⟩
    · intro k hk
      rcases List.mem_cons.1 hk with h | h
      · omega
      · exact hl k h
    · simp only [cfMap, ← hzy, hz]
      field_simp
      ring

theorem cf_close (l : List ℕ) (hl : Pos l) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    |cfMap l y - cfMap l 0| ≤ 1 / (mat l).q2 := by
  have hq2 : (1 : ℝ) ≤ (mat l).q2 := by exact_mod_cast (q2_ge l hl).2.2
  have hq1 : (0 : ℝ) ≤ (mat l).q1 := by positivity
  have hd : 0 < ((mat l).q1 : ℝ) * y + (mat l).q2 := by nlinarith [hy.1]
  rw [cfMap_eq l hl y hy.1, cfMap_eq l hl 0 le_rfl]
  simp only [mul_zero, zero_add]
  rw [div_sub_div _ _ hd.ne' (by positivity), abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (((mat l).q1 : ℝ) * y + (mat l).q2) * (mat l).q2)]
  have hnum : (((mat l).p1 : ℝ) * y + (mat l).p2) * (mat l).q2 -
      (((mat l).q1 : ℝ) * y + (mat l).q2) * (mat l).p2 =
      y * (((mat l).p1 : ℝ) * (mat l).q2 - (mat l).p2 * (mat l).q1) := by ring
  have hdet := det_sq l
  have habs : |((mat l).p1 : ℝ) * (mat l).q2 - (mat l).p2 * (mat l).q1| = 1 := by
    nlinarith [abs_nonneg (((mat l).p1 : ℝ) * (mat l).q2 - (mat l).p2 * (mat l).q1),
      sq_abs (((mat l).p1 : ℝ) * (mat l).q2 - (mat l).p2 * (mat l).q1)]
  rw [hnum, abs_mul, habs, abs_of_nonneg hy.1, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hy.1, hy.2]

theorem gk_main :
    ∀ (S : Set ℕ), S.Infinite → (∀ n ∈ S, 0 < n) →
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) →
        ∫ x in Icc (0 : ℝ) 1, f x = 1 →
        (∀ a : List ℕ, a.length ∈ S → (∀ k ∈ a, 0 < k) →
          ∫ x in fundInterval a, f x = ∫ x in fundInterval a.reverse, f x) →
        ∀ x ∈ Icc (0 : ℝ) 1, f x = 1 / (Real.log 2 * (1 + x)) := by
  intro S hS _ f hf _ hint hsym
  set D : Set ℝ := {r | ∃ l : List ℕ, Pos l ∧ l.length + 1 ∈ S ∧ r = cfMap l 0} with hD
  have hDsub : D ⊆ Icc 0 1 := by
    rintro r ⟨l, hl, -, rfl⟩
    exact cfMap_mem l hl 0 ⟨le_rfl, zero_le_one⟩
  have hkey : ∀ r ∈ D, f r - f 0 / (1 + r) = 0 := by
    rintro r ⟨l, hl, hlen, rfl⟩
    rw [sub_eq_zero]
    refine key l hl f hf (fun t ht => ?_)
    have hp : Pos (l ++ [t]) := by
      intro k hk
      rcases List.mem_append.1 hk with h | h
      · exact hl k h
      · simp at h; omega
    have := hsym (l ++ [t]) (by simpa using hlen) hp
    simpa using this
  have hirr : ∀ x : ℝ, Irrational x → x ∈ Ioo (0 : ℝ) 1 → x ∈ closure D := by
    intro x hx hx01
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hnS, hn⟩ := hS.exists_gt (N + 1)
    obtain ⟨l, hlen, hl, y, hy, hxy⟩ := gauss_exists (n - 1) x hx hx01
    refine ⟨cfMap l 0, ⟨l, hl, by rw [hlen]; convert hnS using 1; omega, rfl⟩, ?_⟩
    rw [Real.dist_eq, hxy]
    have h1 := cf_close l hl y hy
    have h2 : ((N : ℝ) + 1) ≤ (mat l).q2 := by
      have := (q2_ge l hl).1
      rw [hlen] at this
      have : N + 1 ≤ (mat l).q2 := by omega
      exact_mod_cast this
    have h3 : 1 / ((mat l).q2 : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h2
    linarith
  have hclos : ∀ x ∈ Icc (0 : ℝ) 1, x ∈ closure D := by
    intro x hx
    have hsub : {z : ℝ | Irrational z ∧ z ∈ Ioo (0 : ℝ) 1} ⊆ closure D :=
      fun z hz => hirr z hz.1 hz.2
    refine closure_minimal hsub isClosed_closure ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hab : max 0 (x - ε) < min 1 (x + ε) := by
      refine lt_min (max_lt zero_lt_one ?_) (max_lt ?_ ?_) <;> linarith [hx.1, hx.2]
    obtain ⟨r, hr, hr1, hr2⟩ := exists_irrational_btwn hab
    refine ⟨r, ⟨hr, ⟨lt_of_le_of_lt (le_max_left _ _) hr1, lt_of_lt_of_le hr2 (min_le_left _ _)⟩⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right 0 (x - ε), min_le_right 1 (x + ε)]
  have hg : ContinuousOn (fun x => f x - f 0 / (1 + x)) (Icc 0 1) := by
    refine hf.sub (ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx => ?_))
    linarith [hx.1]
  have hfx : ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 / (1 + x) := by
    intro x hx
    have h1 := ((hg x hx).mono hDsub).mem_closure_image (hclos x hx)
    have h2 : (fun x => f x - f 0 / (1 + x)) '' D ⊆ {0} := by
      rintro _ ⟨r, hr, rfl⟩
      exact hkey r hr
    have h3 := closure_mono h2 h1
    rw [closure_singleton] at h3
    exact sub_eq_zero.1 h3
  have hlog : ∫ x in Icc (0 : ℝ) 1, f x = f 0 * Real.log 2 := by
    rw [setIntegral_congr_fun measurableSet_Icc hfx, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun y => f 0 * Real.log (1 + y)) (f 0 / (1 + x)) x := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have h0 : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
      have := (((hasDerivAt_id' x).const_add 1).log h0).const_mul (f 0)
      rw [show f 0 / (1 + x) = f 0 * (1 / (1 + x)) by ring]
      simpa using this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · norm_num
    · apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx => ?_)
      rw [uIcc_of_le zero_le_one] at hx
      linarith [hx.1]
  intro x hx
  rw [hfx x hx]
  have hf0 : f 0 = 1 / Real.log 2 := by
    have hl2 : Real.log 2 ≠ 0 := by positivity
    rw [hint] at hlog
    field_simp
    linarith
  rw [hf0]
  have : (0 : ℝ) < 1 + x := by linarith [hx.1]
  have hl2 : (0 : ℝ) < Real.log 2 := by positivity
  field_simp

end OMA.GaussKuzmin

open OMA.GaussKuzmin in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_01992.main := gk_main
