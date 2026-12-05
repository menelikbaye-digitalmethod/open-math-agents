import OMAStatements.S_mo_508674

namespace OMA.S_mo_508674

open MeasureTheory

lemma sq_avg (y : ℕ → ℝ) (n : ℕ) :
    ∑ s ∈ (Finset.range n).powerset,
      (∑ i ∈ Finset.range n, (if i ∈ s then (1:ℝ) else -1) * y i) ^ 2
      = 2 ^ n * ∑ i ∈ Finset.range n, y i ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : n ∉ Finset.range n := by simp
    rw [Finset.range_add_one, Finset.sum_powerset_insert hn]
    have h1 : ∀ s ∈ (Finset.range n).powerset,
        (∑ i ∈ insert n (Finset.range n), (if i ∈ s then (1:ℝ) else -1) * y i) ^ 2
        = (- y n + ∑ i ∈ Finset.range n, (if i ∈ s then (1:ℝ) else -1) * y i) ^ 2 := by
      intro s hs
      rw [Finset.sum_insert hn]
      have : n ∉ s := fun h => hn (Finset.mem_powerset.1 hs h)
      simp [this]
    have h2 : ∀ s ∈ (Finset.range n).powerset,
        (∑ i ∈ insert n (Finset.range n), (if i ∈ insert n s then (1:ℝ) else -1) * y i) ^ 2
        = (y n + ∑ i ∈ Finset.range n, (if i ∈ s then (1:ℝ) else -1) * y i) ^ 2 := by
      intro s hs
      rw [Finset.sum_insert hn]
      congr 2
      · simp
      · apply Finset.sum_congr rfl
        intro i hi
        have : i ≠ n := ne_of_lt (Finset.mem_range.1 hi)
        simp [Finset.mem_insert, this]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_add_distrib,
      Finset.sum_insert hn]
    simp only [show ∀ a b : ℝ, (-a + b) ^ 2 + (a + b) ^ 2 = 2 * b ^ 2 + 2 * a ^ 2 from
      fun a b => by ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const, Finset.card_powerset,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

lemma jensen_avg {ι : Type*} (t : Finset ι) (z : ι → ℝ) (p : ℝ) (hp0 : 0 < p) (hp2 : p ≤ 2)
    (N : ℝ) (hN : (t.card : ℝ) = N) (hN0 : 0 < N) :
    (1 / N) * ∑ s ∈ t, |z s| ^ p ≤ ((1 / N) * ∑ s ∈ t, z s ^ 2) ^ (p / 2) := by
  have hp0' : p ≠ 0 := hp0.ne'
  have hN0' : N ≠ 0 := hN0.ne'
  have hw : ∀ s ∈ t, (0:ℝ) ≤ 1 / N := fun _ _ => by positivity
  have hw' : ∑ _s ∈ t, (1 / N : ℝ) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hN]; field_simp
  have hz : ∀ s ∈ t, (0:ℝ) ≤ |z s| ^ p := fun s _ => Real.rpow_nonneg (abs_nonneg _) _
  have h2p : (1:ℝ) ≤ 2 / p := by rw [le_div_iff₀ hp0]; linarith
  have key := Real.rpow_arith_mean_le_arith_mean_rpow (s := t) (fun _ => 1 / N)
    (fun s => |z s| ^ p) hw hw' hz h2p
  have e : ∀ s, (|z s| ^ p) ^ (2 / p) = z s ^ 2 := by
    intro s
    rw [← Real.rpow_mul (abs_nonneg _), show p * (2 / p) = (2:ℝ) by field_simp, Real.rpow_two,
      sq_abs]
  simp only [e] at key
  rw [← Finset.mul_sum, ← Finset.mul_sum] at key
  have hA : 0 ≤ 1 / N * ∑ s ∈ t, |z s| ^ p := mul_nonneg (by positivity) (Finset.sum_nonneg hz)
  calc 1 / N * ∑ s ∈ t, |z s| ^ p = ((1 / N * ∑ s ∈ t, |z s| ^ p) ^ (2 / p)) ^ (p / 2) := by
        rw [← Real.rpow_mul hA, show 2 / p * (p / 2) = (1:ℝ) by field_simp, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hA _) key (by linarith)

lemma sign_avg (y : ℕ → ℝ) (n : ℕ) (p : ℝ) (hp0 : 0 < p) (hp2 : p ≤ 2) :
    ∑ s ∈ (Finset.range n).powerset,
      |∑ i ∈ Finset.range n, (if i ∈ s then (1:ℝ) else -1) * y i| ^ p
      ≤ 2 ^ n * (∑ i ∈ Finset.range n, y i ^ 2) ^ (p / 2) := by
  have hN : (((Finset.range n).powerset.card : ℕ) : ℝ) = 2 ^ n := by simp
  have h := jensen_avg (Finset.range n).powerset
    (fun s => ∑ i ∈ Finset.range n, (if i ∈ s then (1:ℝ) else -1) * y i) p hp0 hp2 (2 ^ n) hN
    (by positivity)
  beta_reduce at h
  rw [sq_avg] at h
  have h2 : (1 / (2:ℝ) ^ n) * (2 ^ n * ∑ i ∈ Finset.range n, y i ^ 2)
      = ∑ i ∈ Finset.range n, y i ^ 2 := by
    field_simp
  rw [h2] at h
  have hpos : (0:ℝ) < 2 ^ n := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos] at h
  exact h

lemma subadd (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (s : Finset ℕ) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    (∑ i ∈ s, x i) ^ r ≤ ∑ i ∈ s, x i ^ r := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    calc (x a + ∑ i ∈ s, x i) ^ r ≤ x a ^ r + (∑ i ∈ s, x i) ^ r :=
          Real.rpow_add_le_add_rpow (hx a) (Finset.sum_nonneg fun i _ => hx i) hr0.le hr1
      _ ≤ _ := by linarith

lemma sq_rpow (a p : ℝ) : (a ^ 2) ^ (p / 2) = |a| ^ p := by
  rw [← sq_abs a, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg a)]
  congr 1; ring

lemma trunc (y v : ℕ → ℝ) (n : ℕ) (M p : ℝ) (hM : 0 ≤ M) (hp0 : 0 < p) (hp2 : p ≤ 2)
    (hv : ∀ i, y i ^ 2 ≤ M ^ 2 + v i ^ 2) :
    (∑ i ∈ Finset.range n, y i ^ 2) ^ (p / 2)
      ≤ (n : ℝ) ^ (p / 2) * M ^ p + ∑ i ∈ Finset.range n, |v i| ^ p := by
  have hr0 : 0 < p / 2 := by linarith
  have hr1 : p / 2 ≤ 1 := by linarith
  have h1 : ∑ i ∈ Finset.range n, y i ^ 2 ≤ n * M ^ 2 + ∑ i ∈ Finset.range n, v i ^ 2 := by
    calc _ ≤ ∑ i ∈ Finset.range n, (M ^ 2 + v i ^ 2) := Finset.sum_le_sum fun i _ => hv i
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  calc (∑ i ∈ Finset.range n, y i ^ 2) ^ (p / 2)
      ≤ (n * M ^ 2 + ∑ i ∈ Finset.range n, v i ^ 2) ^ (p / 2) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => sq_nonneg _) h1 hr0.le
    _ ≤ (n * M ^ 2) ^ (p / 2) + (∑ i ∈ Finset.range n, v i ^ 2) ^ (p / 2) :=
        Real.rpow_add_le_add_rpow (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
          hr0.le hr1
    _ ≤ (n * M ^ 2) ^ (p / 2) + ∑ i ∈ Finset.range n, (v i ^ 2) ^ (p / 2) := by
        have := subadd (p / 2) hr0 hr1 (Finset.range n) (fun i => v i ^ 2)
          (fun i => sq_nonneg _)
        linarith
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), sq_rpow, abs_of_nonneg hM]
        simp only [sq_rpow]

lemma eLpNorm_rpow (p : ℝ) (hp : 0 < p) (F : ℝ → ℝ) (hF : MemLp F (ENNReal.ofReal p) μ) :
    (eLpNorm F (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, |F x| ^ p ∂μ := by
  rw [hF.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]
  have h0 : 0 ≤ ∫ x, |F x| ^ p ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), Real.rpow_inv_rpow h0 hp.ne']

lemma integrable_abs_rpow (p : ℝ) (hp : 0 < p) (F : ℝ → ℝ)
    (hF : MemLp F (ENNReal.ofReal p) μ) :
    Integrable (fun x => |F x| ^ p) μ := by
  have := hF.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using this

lemma coe_sum (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (f : ℕ → Lp ℝ (ENNReal.ofReal p) μ)
    (a : ℕ → ℝ) (n : ℕ) :
    (⇑(∑ i ∈ Finset.range n, a i • f i) : ℝ → ℝ) =ᵐ[μ]
      fun x => ∑ i ∈ Finset.range n, a i * f i x := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_zero]
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := ENNReal.ofReal p) (μ := μ)] with x hx
    rw [hx]
    rfl
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ i ∈ Finset.range n, a i • f i) (a n • f n),
      Lp.coeFn_smul (a n) (f n), ih] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, smul_eq_mul]

theorem main_aux :
    ∀ p : ℝ, 1 < p → p < 2 → ∀ [Fact (1 ≤ ENNReal.ofReal p)] (C : Set (Lp ℝ (ENNReal.ofReal p) μ)),
      Bornology.IsBounded C → AbsConvex ℝ C → EquiInt p C →
      ¬ ∃ f : ℕ → Lp ℝ (ENNReal.ofReal p) μ, (∀ n, f n ∈ C) ∧ EquivEllP p f := by
  intro p hp1 hp2 _ C _ _ hEq hex
  obtain ⟨f, hfC, c, hc, hf⟩ := hex
  have hp0 : 0 < p := by linarith
  have hnorm : ∀ i, ‖f i‖ ≤ c⁻¹ := by
    intro i
    have h := (hf (i + 1) (fun j => if j = i then 1 else 0)).2
    have e1 : ∑ j ∈ Finset.range (i + 1), (if j = i then (1:ℝ) else 0) • f j = f i := by
      simp [ite_smul]
    have e2 : ∑ j ∈ Finset.range (i + 1), |(if j = i then (1:ℝ) else 0)| ^ p = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj, Real.zero_rpow hp0.ne']
      · intro hi; simp at hi
    rw [e1, e2, Real.one_rpow, mul_one] at h
    exact h
  have hint : ∀ i, ∫ x, |f i x| ^ p ∂μ ≤ (c⁻¹) ^ p := by
    intro i
    rw [← eLpNorm_rpow p hp0 _ (Lp.memLp (f i)), ← Lp.norm_def]
    exact Real.rpow_le_rpow (norm_nonneg _) (hnorm i) hp0.le
  have hlow : ∀ n : ℕ, ∀ s : Finset ℕ, c ^ p * n ≤
      ∫ x, |∑ i ∈ Finset.range n, (if i ∈ s then (1:ℝ) else -1) * f i x| ^ p ∂μ := by
    intro n s
    have h := (hf n (fun i => if i ∈ s then (1:ℝ) else -1)).1
    have e2 : ∑ i ∈ Finset.range n, |(if i ∈ s then (1:ℝ) else -1)| ^ p = n := by
      have : ∀ i, |(if i ∈ s then (1:ℝ) else -1)| ^ p = 1 := by
        intro i; split_ifs <;> simp
      simp [this]
    rw [e2] at h
    have h3 := Real.rpow_le_rpow (by positivity) h hp0.le
    rw [Real.mul_rpow hc.le (by positivity), one_div, Real.rpow_inv_rpow (by positivity) hp0.ne',
      Lp.norm_def, eLpNorm_rpow p hp0 _ (Lp.memLp _)] at h3
    calc c ^ p * n ≤ _ := h3
      _ = _ := integral_congr_ae (by
          filter_upwards [coe_sum p f (fun i => if i ∈ s then (1:ℝ) else -1) n] with x hx
          rw [hx])
  have hint2 : ∀ n : ℕ, ∀ s : Finset ℕ, Integrable
      (fun x => |∑ i ∈ Finset.range n, (if i ∈ s then (1:ℝ) else -1) * f i x| ^ p) μ := by
    intro n s
    refine (integrable_abs_rpow p hp0 _ (Lp.memLp (∑ i ∈ Finset.range n,
      (fun i => if i ∈ s then (1:ℝ) else -1) i • f i))).congr ?_
    filter_upwards [coe_sum p f (fun i => if i ∈ s then (1:ℝ) else -1) n] with x hx
    rw [hx]
  set η : ℝ := c ^ p / 2 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hδA⟩ := hEq (η ^ (1 / p)) (by positivity)
  set B : ℝ := (c⁻¹) ^ p with hB
  have hB0 : 0 ≤ B := by positivity
  set M : ℝ := (B / δ + 1) ^ (1 / p) with hM
  have hM0 : 0 < M := by positivity
  have hMp : M ^ p = B / δ + 1 := by
    rw [hM, one_div, Real.rpow_inv_rpow (by positivity) hp0.ne']
  have hmeas : ∀ i, MeasurableSet {x | M < |f i x|} := fun i =>
    measurableSet_lt measurable_const (Lp.stronglyMeasurable (f i)).measurable.abs
  have htail : ∀ i, ∫ x, |{x | M < |f i x|}.indicator (f i) x| ^ p ∂μ ≤ η := by
    intro i
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun x => |f i x| ^ p)
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
      (integrable_abs_rpow p hp0 _ (Lp.memLp (f i))) (M ^ p)
    have hsub : {x | M < |f i x|} ⊆ {x | M ^ p ≤ |f i x| ^ p} := by
      intro x hx
      exact Real.rpow_le_rpow hM0.le (le_of_lt hx) hp0.le
    have hmono : μ.real {x | M < |f i x|} ≤ μ.real {x | M ^ p ≤ |f i x| ^ p} :=
      measureReal_mono hsub
    have hlt : μ.real {x | M < |f i x|} < δ := by
      by_contra hcon
      push Not at hcon
      have h1 : M ^ p * δ ≤ M ^ p * μ.real {x | M ^ p ≤ |f i x| ^ p} :=
        mul_le_mul_of_nonneg_left (hcon.trans hmono) (by positivity)
      have h2 : M ^ p * δ = B + δ := by rw [hMp]; field_simp
      linarith [hint i]
    have hμA : μ {x | M < |f i x|} < ENNReal.ofReal δ := by
      rw [← ofReal_measureReal]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 hlt
    have hE := hδA _ (hmeas i) hμA (f i) (hfC i)
    have hmem : MemLp ({x | M < |f i x|}.indicator (f i)) (ENNReal.ofReal p) μ :=
      (Lp.memLp (f i)).indicator (hmeas i)
    have h4 : (eLpNorm ({x | M < |f i x|}.indicator (f i)) (ENNReal.ofReal p) μ).toReal
        ≤ η ^ (1 / p) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have h5 := Real.rpow_le_rpow ENNReal.toReal_nonneg h4 hp0.le
    rw [eLpNorm_rpow p hp0 _ hmem, one_div, Real.rpow_inv_rpow hη0.le hp0.ne'] at h5
    exact h5
  have hint3 : ∀ i, Integrable (fun x => |{x | M < |f i x|}.indicator (f i) x| ^ p) μ :=
    fun i => integrable_abs_rpow p hp0 _ ((Lp.memLp (f i)).indicator (hmeas i))
  have hmain : ∀ n : ℕ, c ^ p * n ≤ (n : ℝ) ^ (p / 2) * M ^ p + n * η := by
    intro n
    have hsum : ∑ s ∈ (Finset.range n).powerset, c ^ p * (n : ℝ) ≤
        ∫ x, ∑ s ∈ (Finset.range n).powerset,
          |∑ i ∈ Finset.range n, (if i ∈ s then (1:ℝ) else -1) * f i x| ^ p ∂μ := by
      rw [integral_finsetSum _ (fun s _ => hint2 n s)]
      exact Finset.sum_le_sum fun s _ => hlow n s
    have hpt : ∀ x, ∑ s ∈ (Finset.range n).powerset,
        |∑ i ∈ Finset.range n, (if i ∈ s then (1:ℝ) else -1) * f i x| ^ p
        ≤ 2 ^ n * ((n : ℝ) ^ (p / 2) * M ^ p +
          ∑ i ∈ Finset.range n, |{x | M < |f i x|}.indicator (f i) x| ^ p) := by
      intro x
      refine (sign_avg (fun i => f i x) n p hp0 hp2.le).trans ?_
      refine mul_le_mul_of_nonneg_left (trunc (fun i => f i x)
        (fun i => {y | M < |f i y|}.indicator (f i) x) n M p hM0.le hp0 hp2.le ?_)
        (by positivity)
      intro i
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with h
      · nlinarith [sq_nonneg M]
      · push Not at h
        have : (f i x) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
        nlinarith
    have hmono := integral_mono (integrable_finsetSum _ fun s _ => hint2 n s)
      (((integrable_const _).add (integrable_finsetSum _ fun i _ => hint3 i)).const_mul (2 ^ n))
      hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add (integrable_const _)
      (integrable_finsetSum _ fun i _ => hint3 i), integral_const,
      integral_finsetSum _ fun i _ => hint3 i] at hmono
    have hU : μ.real Set.univ = 1 := by simp [Measure.real]
    rw [hU, smul_eq_mul, one_mul] at hmono
    have h6 : ∑ i ∈ Finset.range n, ∫ x, |{x | M < |f i x|}.indicator (f i) x| ^ p ∂μ
        ≤ n * η := by
      calc _ ≤ ∑ i ∈ Finset.range n, η := Finset.sum_le_sum fun i _ => htail i
        _ = n * η := by simp
    rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, nsmul_eq_mul] at hsum
    have h7 := hsum.trans hmono
    have h2n : (0:ℝ) < 2 ^ n := by positivity
    push_cast at h7
    have h8 := le_of_mul_le_mul_left h7 h2n
    linarith
  have hr1 : 0 < 1 - p / 2 := by linarith
  set K : ℝ := 2 * M ^ p / c ^ p with hKdef
  have hcp : 0 < c ^ p := by positivity
  have hK : 0 ≤ K := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (K ^ (1 / (1 - p / 2)))
  have hnpos : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hnK : K < (n:ℝ) ^ (1 - p / 2) := by
    have := Real.rpow_lt_rpow (by positivity) hn hr1
    rwa [one_div, Real.rpow_inv_rpow hK hr1.ne'] at this
  have hsplit : (n:ℝ) = (n:ℝ) ^ (p / 2) * (n:ℝ) ^ (1 - p / 2) := by
    rw [← Real.rpow_add hnpos]; norm_num
  have h := hmain n
  have hnr : 0 < (n:ℝ) ^ (p / 2) := by positivity
  have hKc : c ^ p * K = 2 * M ^ p := by rw [hKdef]; field_simp
  have h9 : c ^ p * (n:ℝ) ^ (p / 2) * K < c ^ p * (n:ℝ) ^ (p / 2) * (n:ℝ) ^ (1 - p / 2) :=
    mul_lt_mul_of_pos_left hnK (by positivity)
  have e1 : c ^ p * (n:ℝ) ^ (p / 2) * K = 2 * ((n:ℝ) ^ (p / 2) * M ^ p) := by
    rw [mul_right_comm, hKc]; ring
  have e2 : c ^ p * (n:ℝ) ^ (p / 2) * (n:ℝ) ^ (1 - p / 2) = c ^ p * n := by
    rw [mul_assoc, ← hsplit]
  rw [e1, e2] at h9
  rw [hη] at h
  linarith

end OMA.S_mo_508674

theorem OMA.solution : type_of% @OMA.S_mo_508674.main := @OMA.S_mo_508674.main_aux
