import OMAStatements.S_mo_322336

-- Problem: Inner product of sorted Gaussian vector
-- Upstream: formal-conjectures statements/mo-322336.lean:0 (declaration OMA.S_mo_322336.main)
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)

-- Proof sketch: with y the sorted sample, sum (y i + y (rev i))^2 = 2 sum x^2 + 2 n R.
-- That sum is bounded by fourth moment tails plus a grid count of the gap between the
-- empirical distribution of x and of -x; Chebyshev bounds each piece at every n.

namespace OMA.Aux322336

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_322336
open scoped Topology BigOperators

lemma sum_ordered {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℝ) :
    ∑ i, f (ordered x i) = ∑ j, f (x j) :=
  Equiv.sum_comp (Tuple.sort x) (fun j => f (x j))

lemma ordered_mono {n : ℕ} (x : Fin n → ℝ) : Monotone (ordered x) :=
  Tuple.monotone_sort x

lemma sum_rev {n : ℕ} (f : Fin n → ℝ) : ∑ i, f (Fin.rev i) = ∑ i, f i :=
  Equiv.sum_comp Fin.revPerm f

lemma count_le {n : ℕ} (y z : Fin n → ℝ) (hy : Monotone y) (hz : Monotone z) (g : ℝ) :
    (∑ i, if (min (y i) (z i) ≤ g ∧ g < max (y i) (z i)) then (1:ℝ) else 0)
      ≤ |(∑ i, if y i ≤ g then (1:ℝ) else 0) - ∑ i, if z i ≤ g then (1:ℝ) else 0| := by
  have hpt : ∀ i, (if (min (y i) (z i) ≤ g ∧ g < max (y i) (z i)) then (1:ℝ) else 0)
      = |(if y i ≤ g then (1:ℝ) else 0) - (if z i ≤ g then (1:ℝ) else 0)| := by
    intro i
    rcases le_or_gt (y i) g with h1 | h1 <;> rcases le_or_gt (z i) g with h2 | h2
    · have h3 : ¬ (g < max (y i) (z i)) := not_lt.2 (max_le h1 h2)
      rw [if_neg (fun h => h3 h.2), if_pos h1, if_pos h2]; norm_num
    · have hmin : min (y i) (z i) ≤ g := (min_le_left _ _).trans h1
      have hmax : g < max (y i) (z i) := h2.trans_le (le_max_right _ _)
      rw [if_pos ⟨hmin, hmax⟩, if_pos h1, if_neg (not_le.2 h2)]; norm_num
    · have hmin : min (y i) (z i) ≤ g := (min_le_right _ _).trans h2
      have hmax : g < max (y i) (z i) := h1.trans_le (le_max_left _ _)
      rw [if_pos ⟨hmin, hmax⟩, if_neg (not_le.2 h1), if_pos h2]; norm_num
    · have h3 : ¬ (min (y i) (z i) ≤ g) := not_le.2 (lt_min h1 h2)
      rw [if_neg (fun h => h3 h.1), if_neg (not_le.2 h1), if_neg (not_le.2 h2)]; norm_num
  have hss : (∀ i, (if z i ≤ g then (1:ℝ) else 0) ≤ (if y i ≤ g then (1:ℝ) else 0)) ∨
      (∀ i, (if y i ≤ g then (1:ℝ) else 0) ≤ (if z i ≤ g then (1:ℝ) else 0)) := by
    by_contra hc
    push_neg at hc
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hc
    have h1 : ¬ y i ≤ g ∧ z i ≤ g := by
      constructor
      · intro h; rw [if_pos h] at hi; split_ifs at hi <;> norm_num at hi
      · by_contra h; rw [if_neg h] at hi; split_ifs at hi <;> norm_num at hi
    have h2 : y j ≤ g ∧ ¬ z j ≤ g := by
      constructor
      · by_contra h; rw [if_neg h] at hj; split_ifs at hj <;> norm_num at hj
      · intro h; rw [if_pos h] at hj; split_ifs at hj <;> norm_num at hj
    rcases le_total i j with hij | hij
    · exact h1.1 ((hy hij).trans h2.1)
    · exact h2.2 ((hz hij).trans h1.2)
  rw [Finset.sum_congr rfl (fun i _ => hpt i), ← Finset.sum_sub_distrib]
  rcases hss with h | h
  · refine le_trans (le_of_eq ?_) (le_abs_self _)
    exact Finset.sum_congr rfl (fun i _ => abs_of_nonneg (sub_nonneg.2 (h i)))
  · refine le_trans (le_of_eq ?_) (neg_le_abs _)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => abs_of_nonpos (sub_nonpos.2 (h i)))

lemma grid_count (M δ : ℝ) (hδ : 0 < δ) (K : ℕ) (hK : 2 * M ≤ K * δ) (a b : ℝ)
    (ha : -M ≤ a) (hab : a ≤ b) (hb : b ≤ M) :
    b - a ≤ δ * (1 + ∑ k ∈ Finset.range (K + 1),
      if (a ≤ -M + k * δ ∧ -M + k * δ < b) then (1:ℝ) else 0) := by
  set S := ∑ k ∈ Finset.range (K + 1),
      if (a ≤ -M + k * δ ∧ -M + k * δ < b) then (1:ℝ) else 0 with hS
  set p := ⌈(a + M) / δ⌉₊ with hp
  set q := ⌈(b + M) / δ⌉₊ with hq
  have hqK : q ≤ K := by
    apply Nat.ceil_le.2
    rw [div_le_iff₀ hδ]; linarith
  have hsub : Finset.Ico p q ⊆ Finset.range (K + 1) := by
    intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
  have hon : ∀ k ∈ Finset.Ico p q,
      (if (a ≤ -M + k * δ ∧ -M + k * δ < b) then (1:ℝ) else 0) = 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h1 : (a + M) / δ ≤ k := Nat.ceil_le.1 hk.1
    have h2 : (k : ℝ) < (b + M) / δ := Nat.lt_ceil.1 hk.2
    rw [div_le_iff₀ hδ] at h1
    rw [lt_div_iff₀ hδ] at h2
    rw [if_pos ⟨by linarith, by linarith⟩]
  have hcnt : ((q - p : ℕ) : ℝ) ≤ S := by
    calc ((q - p : ℕ) : ℝ) = ∑ k ∈ Finset.Ico p q,
          (if (a ≤ -M + k * δ ∧ -M + k * δ < b) then (1:ℝ) else 0) := by
          rw [Finset.sum_congr rfl hon]; simp
      _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun k _ _ => by split_ifs <;> norm_num)
  have hreal : (q : ℝ) - p ≤ ((q - p : ℕ) : ℝ) := by
    rcases le_total p q with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h]
      have : (q : ℝ) ≤ p := by exact_mod_cast h
      simp only [Nat.cast_zero]; linarith
  have hq' : (b + M) / δ ≤ q := Nat.le_ceil _
  have hp' : (p : ℝ) < (a + M) / δ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hδ.le)
  have h3 : (b - a) / δ ≤ 1 + ((q - p : ℕ) : ℝ) := by
    have e : (b - a) / δ = (b + M) / δ - (a + M) / δ := by ring
    linarith
  rw [div_le_iff₀ hδ] at h3
  calc b - a ≤ (1 + ((q - p : ℕ) : ℝ)) * δ := h3
    _ ≤ (1 + S) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = δ * (1 + S) := mul_comm _ _

lemma tail_aux (a b m : ℝ) (hm : 0 < m) (ha : m ≤ a ^ 2) :
    (a - b) ^ 2 * m ≤ 4 * a ^ 4 + 4 * b ^ 4 := by
  have h1 : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + b)]
  have h2 : a ^ 2 * m ≤ a ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg a)]
  have h3 : b ^ 2 * m ≤ a ^ 4 + b ^ 4 := by
    rcases le_total (b ^ 2) m with h | h
    · nlinarith [sq_nonneg a, sq_nonneg b, mul_le_mul h ha hm.le hm.le]
    · nlinarith [sq_nonneg a, sq_nonneg b, mul_le_mul_of_nonneg_left h (sq_nonneg b)]
  nlinarith [mul_le_mul_of_nonneg_right h1 hm.le]

lemma pair_bound (M δ : ℝ) (hM : 0 < M) (hδ : 0 < δ) (K : ℕ) (hK : 2 * M ≤ K * δ) (a b : ℝ) :
    (a - b) ^ 2 ≤ 4 * a ^ 4 / M ^ 2 + 4 * b ^ 4 / M ^ 2 + 2 * M * δ * (1 +
      ∑ k ∈ Finset.range (K + 1),
        if (min a b ≤ -M + k * δ ∧ -M + k * δ < max a b) then (1:ℝ) else 0) := by
  set S := ∑ k ∈ Finset.range (K + 1),
    if (min a b ≤ -M + k * δ ∧ -M + k * δ < max a b) then (1:ℝ) else 0 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun k _ => by split_ifs <;> norm_num)
  have h4a : 0 ≤ 4 * a ^ 4 / M ^ 2 := by positivity
  have h4b : 0 ≤ 4 * b ^ 4 / M ^ 2 := by positivity
  have hMd : 0 ≤ 2 * M * δ * (1 + S) := by positivity
  by_cases hmid : |a| ≤ M ∧ |b| ≤ M
  · obtain ⟨ha, hb⟩ := hmid
    rw [abs_le] at ha hb
    have hg := grid_count M δ hδ K hK (min a b) (max a b) (le_min ha.1 hb.1) min_le_max
      (max_le ha.2 hb.2)
    rw [max_sub_min_eq_abs, abs_sub_comm] at hg
    have h1 : |a - b| ≤ 2 * M := by
      rw [abs_le]; constructor <;> linarith
    have h3 : (a - b) ^ 2 = |a - b| * |a - b| := by rw [sq, abs_mul_abs_self]
    have h5 : |a - b| * |a - b| ≤ (2 * M) * (δ * (1 + S)) :=
      mul_le_mul h1 hg (abs_nonneg _) (by positivity)
    nlinarith
  · have hsq : ∀ t : ℝ, M < |t| → M ^ 2 ≤ t ^ 2 := fun t ht => by
      rw [← sq_abs t]; exact pow_le_pow_left₀ hM.le ht.le 2
    have key : (a - b) ^ 2 * M ^ 2 ≤ 4 * a ^ 4 + 4 * b ^ 4 := by
      rw [not_and_or, not_le, not_le] at hmid
      rcases hmid with h | h
      · exact tail_aux a b (M ^ 2) (by positivity) (hsq a h)
      · have := tail_aux b a (M ^ 2) (by positivity) (hsq b h)
        have e : (a - b) ^ 2 = (b - a) ^ 2 := by ring
        rw [e]; linarith
    have : (a - b) ^ 2 ≤ 4 * a ^ 4 / M ^ 2 + 4 * b ^ 4 / M ^ 2 := by
      rw [← add_div, le_div_iff₀ (by positivity)]; exact key
    linarith

lemma core {n : ℕ} (x : Fin n → ℝ) (M δ : ℝ) (hM : 0 < M) (hδ : 0 < δ) (K : ℕ)
    (hK : 2 * M ≤ K * δ) :
    ∑ i, (ordered x i + ordered x (Fin.rev i)) ^ 2 ≤ 8 * (∑ j, x j ^ 4) / M ^ 2
      + 2 * M * δ * n + 2 * M * δ * ∑ k ∈ Finset.range (K + 1),
        |∑ j, ((if x j ≤ -M + k * δ then (1:ℝ) else 0)
          - (if -x j ≤ -M + k * δ then (1:ℝ) else 0))| := by
  have hym : Monotone (ordered x) := ordered_mono x
  have hzm : Monotone (fun i => -ordered x (Fin.rev i)) := fun i j hij => by
    exact neg_le_neg (hym (Fin.rev_le_rev.2 hij))
  have e1 : ∀ i, (ordered x i + ordered x (Fin.rev i)) ^ 2
      = (ordered x i - (-ordered x (Fin.rev i))) ^ 2 := fun i => by ring
  have hsum1 : ∑ i, ordered x i ^ 4 = ∑ j, x j ^ 4 := sum_ordered x (fun t => t ^ 4)
  have hsum2 : ∑ i, (-ordered x (Fin.rev i)) ^ 4 = ∑ j, x j ^ 4 := by
    have e : ∀ i, (-ordered x (Fin.rev i)) ^ 4 = ordered x (Fin.rev i) ^ 4 := fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => e i), sum_rev (fun i => ordered x i ^ 4), hsum1]
  have hcnt : ∀ k ∈ Finset.range (K + 1),
      (∑ i, if (min (ordered x i) (-ordered x (Fin.rev i)) ≤ -M + k * δ ∧
        -M + k * δ < max (ordered x i) (-ordered x (Fin.rev i))) then (1:ℝ) else 0)
      ≤ |∑ j, ((if x j ≤ -M + k * δ then (1:ℝ) else 0)
          - (if -x j ≤ -M + k * δ then (1:ℝ) else 0))| := by
    intro k _
    refine (count_le (ordered x) (fun i => -ordered x (Fin.rev i)) hym hzm _).trans
      (le_of_eq ?_)
    congr 1
    rw [Finset.sum_sub_distrib]
    have r1 := sum_ordered x (fun t => if t ≤ -M + k * δ then (1:ℝ) else 0)
    have r2 := sum_rev (fun i => if -ordered x i ≤ -M + k * δ then (1:ℝ) else 0)
    have r3 := sum_ordered x (fun t => if -t ≤ -M + k * δ then (1:ℝ) else 0)
    rw [r1, r2, r3]
  calc ∑ i, (ordered x i + ordered x (Fin.rev i)) ^ 2
      = ∑ i, (ordered x i - (-ordered x (Fin.rev i))) ^ 2 :=
        Finset.sum_congr rfl (fun i _ => e1 i)
    _ ≤ ∑ i, (4 * ordered x i ^ 4 / M ^ 2 + 4 * (-ordered x (Fin.rev i)) ^ 4 / M ^ 2
        + 2 * M * δ * (1 + ∑ k ∈ Finset.range (K + 1),
          if (min (ordered x i) (-ordered x (Fin.rev i)) ≤ -M + k * δ ∧
            -M + k * δ < max (ordered x i) (-ordered x (Fin.rev i))) then (1:ℝ) else 0)) :=
        Finset.sum_le_sum (fun i _ => pair_bound M δ hM hδ K hK _ _)
    _ = 4 * (∑ i, ordered x i ^ 4) / M ^ 2 + 4 * (∑ i, (-ordered x (Fin.rev i)) ^ 4) / M ^ 2
        + 2 * M * δ * n + 2 * M * δ * ∑ k ∈ Finset.range (K + 1), ∑ i,
          (if (min (ordered x i) (-ordered x (Fin.rev i)) ≤ -M + k * δ ∧
            -M + k * δ < max (ordered x i) (-ordered x (Fin.rev i))) then (1:ℝ) else 0) := by
        rw [Finset.sum_comm (s := Finset.range (K + 1))]
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, mul_add, mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ _ := by
        rw [hsum1, hsum2]
        have := Finset.sum_le_sum hcnt
        have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * M * δ)
        have e : 4 * (∑ j, x j ^ 4) / M ^ 2 + 4 * (∑ j, x j ^ 4) / M ^ 2
            = 8 * (∑ j, x j ^ 4) / M ^ 2 := by ring
        linarith

lemma abs_aux (u v : ℝ) (hu : 0 ≤ u) : |u - v| ≤ u + |v| := by
  rw [abs_le]; constructor <;> linarith [abs_nonneg v, le_abs_self v, neg_abs_le v]

lemma stat_bound {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) :
    |statistic x - 1| ≤ |(∑ j, x j ^ 2) / n - 1|
      + (∑ i, (ordered x i + ordered x (Fin.rev i)) ^ 2) / (2 * n) := by
  have hP : ∑ i, (ordered x i + ordered x (Fin.rev i)) ^ 2
      = 2 * (∑ j, x j ^ 2) + 2 * ∑ i, ordered x i * ordered x (Fin.rev i) := by
    have e : ∀ i, (ordered x i + ordered x (Fin.rev i)) ^ 2 = ordered x i ^ 2
        + ordered x (Fin.rev i) ^ 2 + 2 * (ordered x i * ordered x (Fin.rev i)) :=
      fun i => by ring
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 : ∑ i, ordered x i ^ 2 = ∑ j, x j ^ 2 := sum_ordered x (fun t => t ^ 2)
    have h2 : ∑ i, ordered x (Fin.rev i) ^ 2 = ∑ i, ordered x i ^ 2 :=
      sum_rev (fun i => ordered x i ^ 2)
    rw [h2, h1]; ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hP0 : 0 ≤ ∑ i, (ordered x i + ordered x (Fin.rev i)) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hstat : statistic x = |(∑ i, ordered x i * ordered x (Fin.rev i)) / n| := rfl
  rw [hstat]
  set T := ∑ i, ordered x i * ordered x (Fin.rev i)
  set A := ∑ j, x j ^ 2
  set P := ∑ i, (ordered x i + ordered x (Fin.rev i)) ^ 2
  have hT : T / n + 1 = P / (2 * n) - (A / n - 1) := by
    rw [hP]; field_simp; ring
  calc abs (|T / n| - 1) ≤ |T / n + 1| := by
        have := abs_abs_sub_abs_le_abs_sub (T / n) (-1)
        simpa using this
    _ = |P / (2 * n) - (A / n - 1)| := by rw [hT]
    _ ≤ P / (2 * n) + |A / n - 1| := abs_aux _ _ (by positivity)
    _ = _ := by ring

lemma cheb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) {n : ℕ} (Y : Fin n → Ω → ℝ) (hmeas : ∀ i, Measurable (Y i))
    (hind : iIndepFun Y μ) (hlaw : ∀ i, HasLaw (Y i) ν μ)
    (f : ℝ → ℝ) (hf : Measurable f) (hf2 : MemLp f 2 ν) (c : ℝ) (hc : 0 < c) :
    μ {ω | c ≤ |∑ j, f (Y j ω) - n * ∫ t, f t ∂ν|} ≤ ENNReal.ofReal (n * Var[f; ν] / c ^ 2) := by
  have hY2 : ∀ j, MemLp (fun ω => f (Y j ω)) 2 μ := by
    intro j
    have h := hf2
    rw [← (hlaw j).map_eq] at h
    exact h.comp_of_map (hmeas j).aemeasurable
  have hind' : iIndepFun (fun j => f ∘ Y j) μ := hind.comp (fun _ => f) (fun _ => hf)
  have hvar : Var[∑ j, (fun ω => f (Y j ω)); μ] = ∑ j : Fin n, Var[fun ω => f (Y j ω); μ] :=
    IndepFun.variance_sum (fun j _ => hY2 j) (fun i _ j _ hij => hind'.indepFun hij)
  have hvarj : ∀ j, Var[fun ω => f (Y j ω); μ] = Var[f; ν] := by
    intro j
    rw [← (hlaw j).map_eq, variance_map (X := f)
      (by rw [(hlaw j).map_eq]; exact hf.aemeasurable) (hmeas j).aemeasurable]
    rfl
  have hmean : ∫ ω, (∑ j, (fun ω => f (Y j ω))) ω ∂μ = n * ∫ t, f t ∂ν := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun j _ => (hY2 j).integrable one_le_two)]
    have : ∀ j, ∫ ω, f (Y j ω) ∂μ = ∫ t, f t ∂ν :=
      fun j => (hlaw j).integral_comp hf.aestronglyMeasurable
    simp [this]
  have hsum2 : MemLp (∑ j, (fun ω => f (Y j ω))) 2 μ := memLp_finsetSum' _ (fun j _ => hY2 j)
  have hch := meas_ge_le_variance_div_sq hsum2 hc
  rw [hvar, hmean] at hch
  simp only [hvarj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_apply] at hch
  exact hch

lemma tend_aux (V c : ℝ) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (n * V / (n * c) ^ 2)) atTop (𝓝 0) := by
  have e : (fun n : ℕ => (n : ℝ) * V / (n * c) ^ 2) = fun n : ℕ => V / c ^ 2 * (1 / n) := by
    funext n
    by_cases hn : (n : ℝ) = 0
    · simp [hn]
    by_cases hc : c = 0
    · simp [hc]
    field_simp
  have h := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (V / c ^ 2)
  rw [mul_zero] at h
  have h2 := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h2
  have e2 : (fun n : ℕ => ENNReal.ofReal (n * V / (n * c) ^ 2))
      = fun n : ℕ => ENNReal.ofReal (V / c ^ 2 * (1 / n)) := by
    funext n; rw [show (n : ℝ) * V / (n * c) ^ 2 = V / c ^ 2 * (1 / n) from congrFun e n]
  rw [e2]; exact h2

theorem main_proof : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : (n : ℕ) → Fin n → Ω → ℝ), (∀ n i, Measurable (X n i)) →
      (∀ n, iIndepFun (X n) μ) → (∀ n i, HasLaw (X n i) (gaussianReal 0 1) μ) →
      TendstoInMeasure μ (fun n ω => statistic (fun i : Fin n => X n i ω)) atTop (fun _ => 1) := by
  intro Ω _ μ _ X hmeas hind hlaw
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  set γ : Measure ℝ := gaussianReal 0 1 with hγ
  have hsqmean : ∫ t, t ^ 2 ∂γ = 1 := by
    have hv : Var[id; γ] = 1 := by rw [hγ, variance_id_gaussianReal]; simp
    rw [variance_eq_sub (memLp_id_gaussianReal' 2 (by simp))] at hv
    have h0 : ∫ x, id x ∂γ = 0 := by rw [hγ]; exact integral_id_gaussianReal
    rw [h0] at hv
    simpa using hv
  have hsqL2 : MemLp (fun t : ℝ => t ^ 2) 2 γ := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((4 : ℕ) : ENNReal) (by simp)).integrable_norm_pow
      (by norm_num : (4 : ℕ) ≠ 0)
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp only [id, Real.norm_eq_abs]
    rw [← sq_abs t]; ring
  have hqL2 : MemLp (fun t : ℝ => t ^ 4) 2 γ := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) ((8 : ℕ) : ENNReal) (by simp)).integrable_norm_pow
      (by norm_num : (8 : ℕ) ≠ 0)
    refine h.congr (Eventually.of_forall fun t => ?_)
    simp only [id, Real.norm_eq_abs]
    rw [show (t ^ 4) ^ 2 = (t ^ 2) ^ 4 by ring, ← sq_abs t]; ring
  set m4 : ℝ := ∫ t, t ^ 4 ∂γ with hm4
  set M : ℝ := 1 + 16 * (|m4| + 1) / ε with hMdef
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 16 * (|m4| + 1) / ε := by positivity
    linarith
  have hM0 : 0 < M := by linarith
  set δ : ℝ := ε / (8 * M) with hδdef
  have hδ : 0 < δ := by positivity
  have hMδ : M * δ = ε / 8 := by rw [hδdef]; field_simp
  set K : ℕ := ⌈2 * M / δ⌉₊ with hKdef
  have hK : 2 * M ≤ K * δ := by
    have := Nat.le_ceil (2 * M / δ)
    rwa [div_le_iff₀ hδ] at this
  have hM2 : 16 * (|m4| + 1) ≤ ε * M ^ 2 := by
    have h1 : 16 * (|m4| + 1) / ε ≤ M := by linarith
    rw [div_le_iff₀ hε] at h1
    have hMM : M ≤ M ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hMM hε.le]
  have hamea : ∀ k : ℕ, Measurable (fun t : ℝ => if t ≤ -M + k * δ then (1:ℝ) else 0) :=
    fun k => Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hbmea : ∀ k : ℕ, Measurable (fun t : ℝ => if -t ≤ -M + k * δ then (1:ℝ) else 0) :=
    fun k => Measurable.ite (measurableSet_le measurable_neg measurable_const)
      measurable_const measurable_const
  have hφmeas : ∀ k : ℕ, Measurable (fun t : ℝ => (if t ≤ -M + k * δ then (1:ℝ) else 0)
      - (if -t ≤ -M + k * δ then (1:ℝ) else 0)) := fun k => (hamea k).sub (hbmea k)
  have hφL2 : ∀ k : ℕ, MemLp (fun t : ℝ => (if t ≤ -M + k * δ then (1:ℝ) else 0)
      - (if -t ≤ -M + k * δ then (1:ℝ) else 0)) 2 γ := fun k =>
    MemLp.of_bound (hφmeas k).aestronglyMeasurable 1
      (Eventually.of_forall fun t => by split_ifs <;> simp)
  have hφmean : ∀ k : ℕ, ∫ t, ((if t ≤ -M + k * δ then (1:ℝ) else 0)
      - (if -t ≤ -M + k * δ then (1:ℝ) else 0)) ∂γ = 0 := by
    intro k
    have hia : Integrable (fun t : ℝ => if t ≤ -M + k * δ then (1:ℝ) else 0) γ :=
      (integrable_const (1:ℝ)).mono' (hamea k).aestronglyMeasurable
        (Eventually.of_forall fun t => by split_ifs <;> simp)
    have hib : Integrable (fun t : ℝ => if -t ≤ -M + k * δ then (1:ℝ) else 0) γ :=
      (integrable_const (1:ℝ)).mono' (hbmea k).aestronglyMeasurable
        (Eventually.of_forall fun t => by split_ifs <;> simp)
    rw [integral_sub hia hib]
    have hmap : γ.map (fun x => -x) = γ := by rw [hγ, gaussianReal_map_neg, neg_zero]
    have : ∫ t, (if -t ≤ -M + k * δ then (1:ℝ) else 0) ∂γ
        = ∫ t, (if t ≤ -M + k * δ then (1:ℝ) else 0) ∂γ := by
      conv_rhs => rw [← hmap]
      rw [integral_map measurable_neg.aemeasurable (hamea k).aestronglyMeasurable]
    rw [this, sub_self]
  have hbound : ∀ n : ℕ, 0 < n → μ {ω | ε ≤ ‖statistic (fun i : Fin n => X n i ω) - 1‖} ≤
      ENNReal.ofReal (n * Var[fun t : ℝ => t ^ 2; γ] / (n * (ε / 4)) ^ 2)
      + ENNReal.ofReal (n * Var[fun t : ℝ => t ^ 4; γ] / (n * 1) ^ 2)
      + ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (n * Var[fun t : ℝ =>
          (if t ≤ -M + k * δ then (1:ℝ) else 0) - (if -t ≤ -M + k * δ then (1:ℝ) else 0); γ]
          / (n * (1 / (K + 1))) ^ 2) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsub : {ω | ε ≤ ‖statistic (fun i : Fin n => X n i ω) - 1‖} ⊆
        ({ω | n * (ε / 4) ≤ |∑ j, (X n j ω) ^ 2 - n * ∫ t, t ^ 2 ∂γ|} ∪
         {ω | n * 1 ≤ |∑ j, (X n j ω) ^ 4 - n * ∫ t, t ^ 4 ∂γ|}) ∪
        ⋃ k ∈ Finset.range (K + 1), {ω | n * (1 / (K + 1)) ≤
          |∑ j, ((if X n j ω ≤ -M + k * δ then (1:ℝ) else 0)
            - (if -X n j ω ≤ -M + k * δ then (1:ℝ) else 0))
          - n * ∫ t, ((if t ≤ -M + k * δ then (1:ℝ) else 0)
            - (if -t ≤ -M + k * δ then (1:ℝ) else 0)) ∂γ|} := by
      intro ω hω
      by_contra hcon
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
        not_le] at hcon
      obtain ⟨⟨h2, h4⟩, hk⟩ := hcon
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
      rw [hsqmean] at h2
      have hsb := stat_bound (fun i : Fin n => X n i ω) hn
      have hcore := core (fun i : Fin n => X n i ω) M δ hM0 hδ K hK
      set A := ∑ j, (X n j ω) ^ 2 with hA
      set B := ∑ j, (X n j ω) ^ 4 with hB
      set P := ∑ i, (ordered (fun i : Fin n => X n i ω) i
        + ordered (fun i : Fin n => X n i ω) (Fin.rev i)) ^ 2 with hP
      set D := ∑ k ∈ Finset.range (K + 1), |∑ j, ((if X n j ω ≤ -M + k * δ then (1:ℝ) else 0)
          - (if -X n j ω ≤ -M + k * δ then (1:ℝ) else 0))| with hD
      have hAε : |A / n - 1| < ε / 4 := by
        have e : A / n - 1 = (A - n * 1) / n := by field_simp
        rw [e, abs_div, abs_of_pos hn', div_lt_iff₀ hn']; linarith
      have hBb : B < n * (|m4| + 1) := by
        have := (abs_lt.1 h4).2
        nlinarith [le_abs_self m4]
      have hDb : D < n := by
        have hlt : ∀ k ∈ Finset.range (K + 1), |∑ j, ((if X n j ω ≤ -M + k * δ then (1:ℝ) else 0)
            - (if -X n j ω ≤ -M + k * δ then (1:ℝ) else 0))| < n * (1 / (K + 1)) := by
          intro k hk'
          have := hk k hk'
          rwa [hφmean k, mul_zero, sub_zero] at this
        calc D < ∑ k ∈ Finset.range (K + 1), (n : ℝ) * (1 / (K + 1)) :=
              Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ hlt
          _ = n := by simp; field_simp
      have h8 : 8 * B / M ^ 2 ≤ n * ε / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hM2 hn'.le]
      have e1 : 2 * M * δ * n = n * ε / 4 := by
        rw [show 2 * M * δ * n = 2 * (M * δ) * n by ring, hMδ]; ring
      have e2 : 2 * M * δ * D < n * ε / 4 := by
        rw [show 2 * M * δ * D = 2 * (M * δ) * D by ring, hMδ]; nlinarith
      have hPb : P < n * ε := by linarith
      have hP2 : P / (2 * n) < ε / 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    refine (measure_mono hsub).trans ?_
    refine (measure_union_le _ _).trans ?_
    refine add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_))
      ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    · exact cheb μ γ (X n) (hmeas n) (hind n) (hlaw n) (fun t => t ^ 2) (by fun_prop) hsqL2 _
        (by positivity)
    · exact cheb μ γ (X n) (hmeas n) (hind n) (hlaw n) (fun t => t ^ 4) (by fun_prop) hqL2 _
        (by positivity)
    · exact cheb μ γ (X n) (hmeas n) (hind n) (hlaw n) _ (hφmeas k) (hφL2 k) _
        (by positivity)
  have hlim := ((tend_aux (Var[fun t : ℝ => t ^ 2; γ]) (ε / 4)).add
    (tend_aux (Var[fun t : ℝ => t ^ 4; γ]) 1)).add
    (tendsto_finsetSum (Finset.range (K + 1)) (fun k _ => tend_aux (Var[fun t : ℝ =>
          (if t ≤ -M + k * δ then (1:ℝ) else 0) - (if -t ≤ -M + k * δ then (1:ℝ) else 0); γ])
          (1 / (K + 1))))
  simp only [add_zero, Finset.sum_const_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact hbound n hn

end OMA.Aux322336

theorem OMA.solution : type_of% @OMA.S_mo_322336.main := by
  exact OMA.Aux322336.main_proof
