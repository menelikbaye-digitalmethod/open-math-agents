import OMAStatements.S_mo_331560

/-!
Proof. Fix S. For natural numbers m and k let c(m, k) = m if k ≤ m + 1 and k = n + 1 for some n in
S, and c(m, k) = 0 otherwise. For j ≥ 0 let

  P(m, j, t) = sum over i ≤ m + 1 of c(m, j + i) t^i / i!.

The derivative of P(m, j, ·) is P(m, j + 1, ·): the terms shift by one, and the last coefficient
c(m, j + m + 2) is 0. Define g_j(x) = P(m, j, x - m) for m ≤ x < m + 1 (m is the integer part of
x), and f = g_0. At every x > 0 that is not an integer, g_j has derivative g_(j+1)(x). The integers
form a null set, so (g_j) is an associated sequence of f.

If n is in S: for m ≥ n the constant coefficient of P(m, n + 1, ·) is m and the other terms are
≥ 0 for t ≥ 0. So |g_n'(x)| ≥ m > M for all non-integer x > max(M, n) + 1.

If n is not in S: P(m, n + 1, 0) = 0 for every m. If g_n were essentially anti-Cauchy, take M = 1
and the N it gives, and an integer m > N. By continuity |P(m, n + 1, t)| < 1 for 0 < t < δ, so
|g_n'| ≤ 1 on an interval of positive length beyond N. This is a contradiction.
-/

open Filter MeasureTheory Topology

open Classical in
/-- The coefficient attached to the interval `[m, m + 1)` and the index `k`: it is `m` when
`k = n + 1` for some `n ∈ S` with `k ≤ m + 1`, and `0` otherwise. -/
noncomputable def co (S : Set ℕ) (m k : ℕ) : ℝ :=
  if k ≤ m + 1 ∧ ∃ n ∈ S, k = n + 1 then (m : ℝ) else 0

theorem co_nonneg (S : Set ℕ) (m k : ℕ) : 0 ≤ co S m k := by
  unfold co
  split_ifs
  · exact Nat.cast_nonneg m
  · exact le_rfl

theorem co_of_gt (S : Set ℕ) {m k : ℕ} (h : m + 1 < k) : co S m k = 0 := by
  unfold co
  rw [if_neg]
  rintro ⟨h1, -⟩
  omega

theorem co_of_mem (S : Set ℕ) {m n : ℕ} (hn : n ∈ S) (h : n ≤ m) : co S m (n + 1) = m := by
  unfold co
  rw [if_pos ⟨by omega, n, hn, rfl⟩]

theorem co_of_notMem (S : Set ℕ) {n : ℕ} (hn : n ∉ S) (m : ℕ) : co S m (n + 1) = 0 := by
  unfold co
  rw [if_neg]
  rintro ⟨-, k, hk, hkn⟩
  have : n = k := by omega
  exact hn (this ▸ hk)

/-- The polynomial used on the interval `[m, m + 1)` for the `j`-th function. -/
noncomputable def pol (S : Set ℕ) (m j : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 2), co S m (j + i) * t ^ i / (i.factorial : ℝ)

theorem pol_hasDerivAt (S : Set ℕ) (m j : ℕ) (t : ℝ) :
    HasDerivAt (pol S m j) (pol S m (j + 1) t) t := by
  have h : ∀ i ∈ Finset.range (m + 2), HasDerivAt
      (fun t : ℝ => co S m (j + i) * t ^ i / (i.factorial : ℝ))
      (co S m (j + i) * ((i : ℝ) * t ^ (i - 1)) / (i.factorial : ℝ)) t :=
    fun i _ => ((hasDerivAt_pow i t).const_mul _).div_const _
  have hs := HasDerivAt.fun_sum h
  have e : pol S m (j + 1) t = ∑ i ∈ Finset.range (m + 2),
      co S m (j + i) * ((i : ℝ) * t ^ (i - 1)) / (i.factorial : ℝ) := by
    unfold pol
    rw [Finset.sum_range_succ, Finset.sum_range_succ' _ (m + 1), co_of_gt S (by omega)]
    simp only [zero_mul, zero_div, add_zero, Nat.cast_zero, mul_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf : ((i + 1).factorial : ℝ) = (i + 1) * i.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hi : (i.factorial : ℝ) ≠ 0 := by positivity
    rw [hf, show j + 1 + i = j + (i + 1) by omega, Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [e]
  exact hs

theorem pol_ge (S : Set ℕ) (m j : ℕ) {t : ℝ} (ht : 0 ≤ t) : co S m j ≤ pol S m j t := by
  unfold pol
  have h0 : co S m j = co S m (j + 0) * t ^ 0 / ((0 : ℕ).factorial : ℝ) := by simp
  rw [h0]
  exact Finset.single_le_sum (f := fun i => co S m (j + i) * t ^ i / (i.factorial : ℝ))
    (fun i _ => div_nonneg (mul_nonneg (co_nonneg S m _) (pow_nonneg ht i)) (by positivity))
    (Finset.mem_range.mpr (by omega))

theorem pol_zero (S : Set ℕ) (m j : ℕ) : pol S m j 0 = co S m j := by
  unfold pol
  rw [Finset.sum_range_succ']
  simp

/-- The `j`-th function: on `[m, m + 1)` it is `pol S m j (x - m)`. -/
noncomputable def gfun (S : Set ℕ) (j : ℕ) (x : ℝ) : ℝ := pol S ⌊x⌋₊ j (x - ⌊x⌋₊)

theorem gfun_eq (S : Set ℕ) (j m : ℕ) {x : ℝ} (h1 : (m : ℝ) ≤ x) (h2 : x < m + 1) :
    gfun S j x = pol S m j (x - m) := by
  have : ⌊x⌋₊ = m := (Nat.floor_eq_iff ((Nat.cast_nonneg m).trans h1)).mpr ⟨h1, h2⟩
  unfold gfun
  rw [this]

theorem gfun_hasDerivAt (S : Set ℕ) (j m : ℕ) {x : ℝ} (h1 : (m : ℝ) < x) (h2 : x < m + 1) :
    HasDerivAt (gfun S j) (gfun S (j + 1) x) x := by
  rw [gfun_eq S (j + 1) m h1.le h2]
  have hp : HasDerivAt (fun y : ℝ => pol S m j (y - m)) (pol S m (j + 1) (x - m)) x :=
    (pol_hasDerivAt S m j (x - m)).comp_sub_const x m
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with y hy
  exact gfun_eq S j m hy.1.le hy.2

theorem ae_not_nat : ∀ᵐ x : ℝ, ∀ m : ℕ, x ≠ m := by
  have h := (Set.countable_range (fun m : ℕ => (m : ℝ))).ae_notMem volume
  filter_upwards [h] with x hx m hxm
  exact hx ⟨m, hxm.symm⟩

theorem floor_bounds {x : ℝ} (hx0 : 0 < x) (hx : ∀ m : ℕ, x ≠ m) :
    ((⌊x⌋₊ : ℕ) : ℝ) < x ∧ x < (⌊x⌋₊ : ℕ) + 1 :=
  ⟨lt_of_le_of_ne (Nat.floor_le hx0.le) (fun h => hx _ h.symm), Nat.lt_floor_add_one x⟩

theorem OMA.solution : type_of% @OMA.S_mo_331560.main := by
  intro S
  refine ⟨gfun S 0, gfun S, Eventually.of_forall fun x => rfl, fun n => ?_, fun n => ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_not_nat] with x hx hx0
    obtain ⟨h1, h2⟩ := floor_bounds hx0 hx
    exact gfun_hasDerivAt S n _ h1 h2
  · constructor
    · intro hn M hM
      refine ⟨max M n + 1, by positivity, ?_⟩
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [ae_not_nat] with x hx hxN
      have hxN' : max M (n : ℝ) + 1 < x := hxN
      have hx0 : 0 < x := lt_trans (by positivity) hxN'
      obtain ⟨h1, h2⟩ := floor_bounds hx0 hx
      have hM' : M < (⌊x⌋₊ : ℕ) := by
        have := le_max_left M (n : ℝ)
        linarith
      have hnm : n ≤ ⌊x⌋₊ := by
        have h3 : (n : ℝ) < (⌊x⌋₊ : ℕ) := by
          have := le_max_right M (n : ℝ)
          linarith
        exact_mod_cast h3.le
      rw [(gfun_hasDerivAt S n _ h1 h2).deriv, gfun_eq S (n + 1) _ h1.le h2]
      have hge := pol_ge S ⌊x⌋₊ (n + 1) (sub_nonneg.mpr h1.le)
      rw [co_of_mem S hn hnm] at hge
      exact lt_of_lt_of_le hM' (hge.trans (le_abs_self _))
    · intro h
      by_contra hn
      obtain ⟨N, hN, hae⟩ := h 1 one_pos
      obtain ⟨m, hm⟩ := exists_nat_gt N
      have hc : ContinuousAt (pol S m (n + 1)) 0 := (pol_hasDerivAt S m (n + 1) 0).continuousAt
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
      rw [pol_zero, co_of_notMem S hn] at hδ'
      rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hae
      have hsub : Set.Ioo (m : ℝ) (m + min δ 1) ⊆
          {x : ℝ | ¬(x ∈ Set.Ioi N → 1 < |deriv (gfun S n) x|)} := by
        intro x hx
        have h1 : (m : ℝ) < x := hx.1
        have h2 : x < m + 1 := lt_of_lt_of_le hx.2 (by linarith [min_le_right δ 1])
        have h3 : x - m < δ := by linarith [hx.2, min_le_left δ 1]
        simp only [Set.mem_ofPred_eq, not_forall, not_lt]
        refine ⟨lt_trans hm h1, ?_⟩
        rw [(gfun_hasDerivAt S n m h1 h2).deriv, gfun_eq S (n + 1) m h1.le h2]
        have h4 := hδ' (x := x - m) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr h1)]
          exact h3)
        rw [Real.dist_eq, sub_zero] at h4
        exact h4.le
      have hvol := measure_mono_null hsub hae
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol
      have : 0 < min δ 1 := lt_min hδ one_pos
      linarith
