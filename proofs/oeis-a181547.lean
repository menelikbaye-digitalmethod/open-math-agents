import OMAStatements.S_oeis_a181547

namespace OMA.P_oeis_a181547

open Filter Topology Finset OMA.S_oeis_a181547
open scoped Classical

private noncomputable def α : ℝ := (5 - Real.sqrt 5) / 10

private lemma target_eq_goldenRatio_pow (L : ℕ) :
    ((Nat.fib L : ℝ) * Real.sqrt 5 + lucas L) / 2 = Real.goldenRatio ^ L := by
  suffices h : ∀ k : ℕ,
      ((Nat.fib k : ℝ) * Real.sqrt 5 + lucas k) / 2 = Real.goldenRatio ^ k ∧
      ((Nat.fib (k + 1) : ℝ) * Real.sqrt 5 + lucas (k + 1)) / 2 = Real.goldenRatio ^ (k + 1) from
    (h L).1
  intro k
  induction k with
  | zero => simp [lucas, Real.goldenRatio]; ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hfib : (Nat.fib (k + 2) : ℝ) = (Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := k)
    have hfib3 : (Nat.fib (k + 3) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := k + 1)
    have hgr : Real.goldenRatio ^ (k + 2) = Real.goldenRatio ^ (k + 1) + Real.goldenRatio ^ k := by
      rw [pow_add, Real.goldenRatio_sq]; ring
    have h1 := ih.1; have h2 := ih.2
    simp only [lucas, Nat.add_assoc, show 1 + 1 = 2 by rfl, show 1 + 2 = 3 by rfl] at h1 h2 ⊢
    rw [hfib3, hfib, hgr]; linarith

private lemma tendsto_L_zero :
    Tendsto (fun n : ℕ => (F (n + 1) 0 : ℝ) / (F n 0 : ℝ)) atTop (𝓝 1) := by
  have hF0 : ∀ n : ℕ, F n 0 = n / 2 + 1 := fun n => by simp [F]
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨⌈2 / ε⌉₊ + 2, fun n hn => ?_⟩
  rw [Real.dist_eq, hF0 (n + 1), hF0 n]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpos : (0 : ℝ) < ((n / 2 + 1 : ℕ) : ℝ) := by positivity
  have hge : ((n / 2 + 1 : ℕ) : ℝ) ≤ (((n + 1) / 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show n / 2 + 1 ≤ (n + 1) / 2 + 1 by omega)
  have hle : (((n + 1) / 2 + 1 : ℕ) : ℝ) ≤ ((n / 2 + 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show (n + 1) / 2 + 1 ≤ n / 2 + 2 by omega)
  have hdiff : 0 ≤ (((n + 1) / 2 + 1 : ℕ) : ℝ) / ((n / 2 + 1 : ℕ) : ℝ) - 1 := by
    rw [sub_nonneg, one_le_div hpos]; exact hge
  rw [abs_of_nonneg hdiff, div_sub_one hpos.ne']
  have hn2 : 2 / ε < (n : ℝ) := by
    have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 / ε⌉₊ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden : (n : ℝ) / 2 ≤ ((n / 2 + 1 : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2 * (n / 2 + 1) by omega)
    linarith
  calc ((((n + 1) / 2 + 1 : ℕ) : ℝ) - ((n / 2 + 1 : ℕ) : ℝ)) / ((n / 2 + 1 : ℕ) : ℝ)
      ≤ 1 / ((n / 2 + 1 : ℕ) : ℝ) := by gcongr; linarith
    _ ≤ 1 / ((n : ℝ) / 2) := by gcongr
    _ = 2 / (n : ℝ) := by ring
    _ < ε := by rw [div_lt_iff₀ hn_pos]; have := (div_lt_iff₀ hε).mp hn2; linarith

private lemma choose_step_n {n k : ℕ} (hk : 2 * k ≤ n) :
    ((n + 1 - 2 * k : ℕ) : ℝ) * (((n + 1 - k).choose k : ℕ) : ℝ) =
      ((n + 1 - k : ℕ) : ℝ) * (((n - k).choose k : ℕ) : ℝ) := by
  have h1 := Nat.add_one_mul_choose_eq (n - k) (n - 2 * k)
  rw [show n - k + 1 = n + 1 - k by omega, show n - 2 * k + 1 = n + 1 - 2 * k by omega,
    ← Nat.choose_symm_of_eq_add (show n - k = k + (n - 2 * k) by omega),
    ← Nat.choose_symm_of_eq_add (show n + 1 - k = k + (n + 1 - 2 * k) by omega)] at h1
  exact_mod_cast (by rw [mul_comm]; exact h1.symm :
    (n + 1 - 2 * k) * (n + 1 - k).choose k = (n + 1 - k) * (n - k).choose k)

private lemma choose_step_k {n k : ℕ} (hk : 2 * (k + 1) ≤ n) :
    ((n - k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (((n - (k + 1)).choose (k + 1) : ℕ) : ℝ) =
      ((n - 2 * k : ℕ) : ℝ) * ((n - 2 * k - 1 : ℕ) : ℝ) * (((n - k).choose k : ℕ) : ℝ) := by
  have h1 := choose_step_n (n := n - 1) (k := k) (by omega)
  have h2 : (((n - (k + 1)).choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (((n - (k + 1)).choose k : ℕ) : ℝ) * ((n - 2 * k - 1 : ℕ) : ℝ) := by
    have h := Nat.choose_succ_right_eq (n - (k + 1)) k
    rw [show n - (k + 1) - k = n - 2 * k - 1 by omega] at h
    exact_mod_cast h
  rw [show n - 1 + 1 - 2 * k = n - 2 * k by omega,
    show n - 1 + 1 - k = n - k by omega,
    show n - 1 - k = n - (k + 1) by omega] at h1
  linear_combination ((n - k : ℕ) : ℝ) * h2 - ((n - 2 * k - 1 : ℕ) : ℝ) * h1

private lemma alpha_props :
    (27 : ℝ) / 100 < α ∧ α < (28 : ℝ) / 100 ∧
    5 * α ^ 2 - 5 * α + 1 = 0 ∧
    (1 - α) / (1 - 2 * α) = Real.goldenRatio := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5lo : (22 : ℝ) / 10 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have h5hi : Real.sqrt 5 < (23 : ℝ) / 10 := by nlinarith [Real.sqrt_nonneg 5]
  refine ⟨by dsimp [α]; linarith, by dsimp [α]; linarith, ?_, ?_⟩
  · dsimp [α]; linear_combination (1 / 20 : ℝ) * hsq
  · have hne : (1 : ℝ) - 2 * α ≠ 0 := by dsimp [α]; linarith
    rw [div_eq_iff hne, Real.goldenRatio]
    dsimp [α]; linear_combination -(1 / 10 : ℝ) * hsq

private lemma geom_iter_left {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    ∀ m k : ℕ, (∀ j < m, (((n - (k + j)).choose (k + j) : ℕ) : ℝ) ≤
        r * (((n - (k + j + 1)).choose (k + j + 1) : ℕ) : ℝ)) →
      (((n - k).choose k : ℕ) : ℝ) ≤ r ^ m * (((n - (k + m)).choose (k + m) : ℕ) : ℝ)
  | 0, k, _ => by simp
  | m + 1, k, h => by
      have h0 := h 0 (Nat.succ_pos m)
      simp only [add_zero] at h0
      have ih := geom_iter_left hr0 m (k + 1) fun j hj => by
        simpa only [add_assoc, add_comm 1 j] using h (j + 1) (by omega)
      rw [pow_succ', mul_assoc, show k + (m + 1) = k + 1 + m by omega]
      exact h0.trans (mul_le_mul_of_nonneg_left ih hr0)

private lemma geom_iter_right {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    ∀ m a : ℕ, (∀ j < m, (((n - (a + j + 1)).choose (a + j + 1) : ℕ) : ℝ) ≤
        r * (((n - (a + j)).choose (a + j) : ℕ) : ℝ)) →
      (((n - (a + m)).choose (a + m) : ℕ) : ℝ) ≤ r ^ m * (((n - a).choose a : ℕ) : ℝ)
  | 0, a, _ => by simp
  | m + 1, a, h => by
      have hm := h m (Nat.lt_succ_self m)
      have ih := geom_iter_right hr0 m a fun j hj => h j (by omega)
      rw [pow_succ', mul_assoc, show a + (m + 1) = a + m + 1 by omega]
      exact hm.trans (mul_le_mul_of_nonneg_left ih hr0)

private lemma tail_sum_small {L : ℕ} (hL : 1 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 20)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∑ k ∈ (range (n / 2 + 1)).filter (fun k : ℕ => δ * n < |(k : ℝ) - α * n|),
        (((n - k).choose k : ℕ) : ℝ) ^ L ≤ η * (F n L : ℝ) := by
  obtain ⟨hαlo, hαhi, hαsq, _⟩ := alpha_props
  set r : ℝ := 1 - δ / 4
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  set M : ℕ := ⌈2 / δ⌉₊ + 1
  have hMpos : 0 < M := by positivity
  have hMδ : (2 : ℝ) / (M : ℝ) ≤ δ := by
    have h1 : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 / δ⌉₊ : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hδ0).mp h1; nlinarith only [this, h2, hδ0]
  have htend : Tendsto (fun q : ℕ => ((M : ℝ) * ((q : ℝ) + 1) + 1) * r ^ q) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℕ => (q : ℝ) ^ 1 * r ^ q) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0.le hr1
    have h2 : Tendsto (fun q : ℕ => r ^ q) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    have h3 : Tendsto (fun q : ℕ => (M : ℝ) * ((q : ℝ) ^ 1 * r ^ q) + ((M : ℝ) + 1) * r ^ q)
        atTop (𝓝 ((M : ℝ) * 0 + ((M : ℝ) + 1) * 0)) :=
      (h1.const_mul _).add (h2.const_mul _)
    simp only [mul_zero, add_zero] at h3
    exact h3.congr fun q => by ring
  obtain ⟨Q, hQ⟩ := (Metric.tendsto_atTop.mp htend) η hη
  refine ⟨max (M * Q) (⌈20 / δ⌉₊ + 10), fun n hn => ?_⟩
  have hnQ : Q ≤ n / M := (Nat.le_div_iff_mul_le hMpos).mpr
    (by rw [mul_comm]; exact le_trans (le_max_left _ _) hn)
  have hnδ : 20 / δ < (n : ℝ) := by
    have h1 : 20 / δ ≤ (⌈20 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈20 / δ⌉₊ : ℝ) + 10 ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
    linarith
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 10 ≤ n from le_trans (by omega) (le_trans (le_max_right _ _) hn))
  have h20 : (20 : ℝ) < δ * n := by have := (div_lt_iff₀ hδ0).mp hnδ; linarith
  have hstepL : ∀ j : ℕ, (j : ℝ) ≤ (α - δ / 2) * n →
      (((n - j).choose j : ℕ) : ℝ) ≤ r * (((n - (j + 1)).choose (j + 1) : ℕ) : ℝ) := by
    intro j hj
    have hj2 : 2 * (j + 1) ≤ n := by
      have : ((2 * (j + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; nlinarith only [hj, hαhi, hδ0, hn10]
      exact_mod_cast this
    have hcs := choose_step_k hj2
    have hpos : (0 : ℝ) < ((n - 2 * j : ℕ) : ℝ) * ((n - 2 * j - 1 : ℕ) : ℝ) := by
      have ha : 0 < n - 2 * j := by omega
      have hb : 0 < n - 2 * j - 1 := by omega
      positivity
    have h1 : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by rw [Nat.cast_sub (by omega)]
    have h2 : ((n - 2 * j : ℕ) : ℝ) = (n : ℝ) - 2 * j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h3 : ((n - 2 * j - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * j - 1 := by
      rw [Nat.cast_sub (by omega), h2]; push_cast; ring
    have hquad : ((n : ℝ) - j) * ((j : ℝ) + 1) ≤ r * (((n : ℝ) - 2 * j) * ((n : ℝ) - 2 * j - 1)) := by
      have hfactor : ((n : ℝ) - 2 * j) ^ 2 - (j : ℝ) * ((n : ℝ) - j) =
          5 * (α * n - j) * ((1 - α) * n - j) := by linear_combination (n : ℝ) ^ 2 * hαsq
      have ha : (δ / 2) * n ≤ α * n - j := by linarith only [hj]
      have hb : (1 / 5 : ℝ) * n ≤ (1 - α) * n - j := by nlinarith only [hj, hαhi, hδ0, hn10]
      have hdiff : (δ / 2) * n ^ 2 ≤ ((n : ℝ) - 2 * j) ^ 2 - (j : ℝ) * ((n : ℝ) - j) := by
        rw [hfactor]
        have hmul := mul_le_mul ha hb (by nlinarith only [hn10]) (by nlinarith only [ha, hδ0, hn10])
        linarith only [hmul]
      have h12 : ((n : ℝ) - 2 * j) ^ 2 ≤ n ^ 2 := by
        have hjn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have h2j : (2 : ℝ) * j ≤ n := by exact_mod_cast (show 2 * j ≤ n by omega)
        nlinarith only [hjn, h2j]
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h2j : (2 : ℝ) * j ≤ n := by exact_mod_cast (show 2 * j ≤ n by omega)
      have hrdef : r = 1 - δ / 4 := rfl
      nlinarith only [hdiff, h12, h20, hrdef, hδ0, hδ1, hj0, h2j, hn10]
    have hmul : ((n - 2 * j : ℕ) : ℝ) * ((n - 2 * j - 1 : ℕ) : ℝ) *
        (((n - j).choose j : ℕ) : ℝ) ≤
        ((n - 2 * j : ℕ) : ℝ) * ((n - 2 * j - 1 : ℕ) : ℝ) *
        (r * (((n - (j + 1)).choose (j + 1) : ℕ) : ℝ)) := by
      rw [← hcs, h1, h2, h3]
      push_cast
      have hnn : (0 : ℝ) ≤ (((n - (j + 1)).choose (j + 1) : ℕ) : ℝ) := by positivity
      nlinarith only [hquad, hnn]
    exact le_of_mul_le_mul_left hmul hpos
  have hstepR : ∀ j : ℕ, (α + δ / 2) * n ≤ (j : ℝ) → 2 * (j + 1) ≤ n →
      (((n - (j + 1)).choose (j + 1) : ℕ) : ℝ) ≤ r * (((n - j).choose j : ℕ) : ℝ) := by
    intro j hj hj2
    have hcs := choose_step_k hj2
    have hpos : (0 : ℝ) < ((n - j : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      have ha : 0 < n - j := by omega
      positivity
    have h1 : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := by rw [Nat.cast_sub (by omega)]
    have h2 : ((n - 2 * j : ℕ) : ℝ) = (n : ℝ) - 2 * j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h3 : ((n - 2 * j - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * j - 1 := by
      rw [Nat.cast_sub (by omega), h2]; push_cast; ring
    have hquad : ((n : ℝ) - 2 * j) * ((n : ℝ) - 2 * j - 1) ≤ r * (((n : ℝ) - j) * ((j : ℝ) + 1)) := by
      have hfactor : (j : ℝ) * ((n : ℝ) - j) - ((n : ℝ) - 2 * j) ^ 2 =
          5 * ((j : ℝ) - α * n) * ((1 - α) * n - j) := by linear_combination -(n : ℝ) ^ 2 * hαsq
      have h2j : (2 : ℝ) * j ≤ n := by exact_mod_cast (show 2 * j ≤ n by omega)
      have ha : (δ / 2) * n ≤ (j : ℝ) - α * n := by linarith only [hj]
      have hb : (1 / 5 : ℝ) * n ≤ (1 - α) * n - j := by nlinarith only [h2j, hαhi, hn10]
      have hdiff : (δ / 2) * n ^ 2 ≤ (j : ℝ) * ((n : ℝ) - j) - ((n : ℝ) - 2 * j) ^ 2 := by
        rw [hfactor]
        have hmul := mul_le_mul ha hb (by nlinarith only [hn10]) (by nlinarith only [ha, hδ0, hn10])
        linarith only [hmul]
      have hjn : (j : ℝ) * ((n : ℝ) - j) ≤ n ^ 2 / 4 := by
        nlinarith only [sq_nonneg ((j : ℝ) - n / 2)]
      have hrdef : r = 1 - δ / 4 := rfl
      nlinarith only [hdiff, hjn, h2j, hrdef, hδ0, hδ1, hn10]
    have hmul : ((n - j : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) *
        (((n - (j + 1)).choose (j + 1) : ℕ) : ℝ) ≤
        ((n - j : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (r * (((n - j).choose j : ℕ) : ℝ)) := by
      rw [hcs, h1, h2, h3]
      push_cast
      have hnn : (0 : ℝ) ≤ (((n - j).choose j : ℕ) : ℝ) := by positivity
      nlinarith only [hquad, hnn]
    exact le_of_mul_le_mul_left hmul hpos
  set m := n / M
  have hm_le : (m : ℝ) ≤ (δ / 2) * n := by
    have h1 : (M : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n M
    have h2 : (2 : ℝ) ≤ δ * (M : ℝ) := by rwa [div_le_iff₀ (by positivity)] at hMδ
    nlinarith only [h1, h2, hδ0, hMpos]
  have hterm : ∀ k ∈ (range (n / 2 + 1)).filter (fun k : ℕ => δ * n < |(k : ℝ) - α * n|),
      (((n - k).choose k : ℕ) : ℝ) ^ L ≤ r ^ m * (F n L : ℝ) := by
    intro k hk
    simp only [mem_filter, mem_range] at hk
    have hkle : 2 * k ≤ n := by omega
    have hpow_le : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ r ^ m * y → x ^ L ≤ r ^ m * y ^ L :=
      fun x y hx hy hxy => by
        have hrm : (r ^ m) ^ L ≤ r ^ m := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_mul_of_pos_right m hL)
        calc x ^ L ≤ (r ^ m * y) ^ L := pow_le_pow_left₀ hx hxy L
          _ = (r ^ m) ^ L * y ^ L := mul_pow _ _ _
          _ ≤ r ^ m * y ^ L := mul_le_mul_of_nonneg_right hrm (pow_nonneg hy L)
    have hF_ge : ∀ a : ℕ, a < n / 2 + 1 → (((n - a).choose a : ℕ) : ℝ) ^ L ≤ (F n L : ℝ) := fun a ha => by
      simp only [F, Nat.cast_sum, Nat.cast_pow]
      exact Finset.single_le_sum (f := fun i => (((n - i).choose i : ℕ) : ℝ) ^ L)
        (fun _ _ => by positivity) (mem_range.mpr ha)
    rcases lt_or_gt_of_ne (show (k : ℝ) - α * n ≠ 0 by
      intro h; rw [h, abs_zero] at hk; nlinarith only [hk.2, h20]) with hlt | hgt
    · have hk_lo : (k : ℝ) < (α - δ) * n := by rw [abs_of_neg hlt] at hk; linarith only [hk.2]
      have hiter : (((n - k).choose k : ℕ) : ℝ) ≤ r ^ m * (((n - (k + m)).choose (k + m) : ℕ) : ℝ) :=
        geom_iter_left hr0.le m k fun j hj => by
          have hj_le : (j : ℝ) ≤ m := Nat.cast_le.mpr hj.le
          exact hstepL (k + j) (by push_cast; linarith only [hk_lo, hm_le, hj_le])
      have hkm : k + m < n / 2 + 1 := by
        have : ((2 * (k + m) : ℕ) : ℝ) < (n : ℝ) := by
          push_cast; nlinarith only [hk_lo, hm_le, hαhi, hδ0, hn10]
        have : 2 * (k + m) < n := by exact_mod_cast this
        omega
      exact (hpow_le _ _ (by positivity) (by positivity) hiter).trans
        (mul_le_mul_of_nonneg_left (hF_ge (k + m) hkm) (by positivity))
    · have hk_hi : (α + δ) * n < (k : ℝ) := by rw [abs_of_pos hgt] at hk; linarith only [hk.2]
      have hmk : m ≤ k := by
        have : (m : ℝ) ≤ (k : ℝ) := by nlinarith only [hk_hi, hm_le, hαlo, hδ0, hn10]
        exact_mod_cast this
      have hiter : (((n - k).choose k : ℕ) : ℝ) ≤ r ^ m * (((n - (k - m)).choose (k - m) : ℕ) : ℝ) := by
        have h := geom_iter_right hr0.le m (k - m) fun j hj => by
          have h1 : (α + δ / 2) * n ≤ ((k - m + j : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_sub hmk]; linarith only [hk_hi, hm_le, Nat.cast_nonneg (α := ℝ) j]
          exact hstepR (k - m + j) h1 (by omega)
        rwa [Nat.sub_add_cancel hmk] at h
      exact (hpow_le _ _ (by positivity) (by positivity) hiter).trans
        (mul_le_mul_of_nonneg_left (hF_ge (k - m) (by omega)) (by positivity))
  have hsum : ∑ k ∈ (range (n / 2 + 1)).filter (fun k : ℕ => δ * n < |(k : ℝ) - α * n|),
      (((n - k).choose k : ℕ) : ℝ) ^ L ≤
      (((n / 2 + 1 : ℕ) : ℝ) * r ^ m) * (F n L : ℝ) := by
    calc _ ≤ ∑ _k ∈ (range (n / 2 + 1)).filter (fun k : ℕ => δ * n < |(k : ℝ) - α * n|),
            (r ^ m * (F n L : ℝ)) := sum_le_sum hterm
      _ ≤ ((n / 2 + 1 : ℕ) : ℝ) * (r ^ m * (F n L : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (card_filter_le (range (n / 2 + 1)) _).trans (by simp)
      _ = (((n / 2 + 1 : ℕ) : ℝ) * r ^ m) * (F n L : ℝ) := by ring
  have hsmall : ((n / 2 + 1 : ℕ) : ℝ) * r ^ m ≤ η := by
    have hQ' := hQ m hnQ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hQ'
    have hn_le : ((n / 2 + 1 : ℕ) : ℝ) ≤ (M : ℝ) * ((m : ℝ) + 1) + 1 := by
      have : n < M * (m + 1) := by
        have hdm : M * m + n % M = n := Nat.div_add_mod n M
        have hlt := Nat.mod_lt n hMpos
        have : M * (m + 1) = M * m + M := by ring
        omega
      exact_mod_cast (show n / 2 + 1 ≤ M * (m + 1) + 1 by omega)
    exact (mul_le_mul_of_nonneg_right hn_le (by positivity)).trans hQ'.le
  exact hsum.trans (mul_le_mul_of_nonneg_right hsmall (by positivity))

private lemma main_proof : type_of% @OMA.S_oeis_a181547.main := by
  intro L
  rw [target_eq_goldenRatio_pow L]
  rcases eq_or_ne L 0 with rfl | hL0
  · simpa using tendsto_L_zero
  have hL : 1 ≤ L := Nat.pos_of_ne_zero hL0
  obtain ⟨hαlo, hαhi, _, hαrat⟩ := alpha_props
  set φ := Real.goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨γ, hγ0, hγ⟩ := Metric.continuousAt_iff.mp ((continuous_pow L).continuousAt (x := φ)) (ε / 4) (by linarith)
  set δ : ℝ := min (1 / 20) (min (γ / 100) (1 / 100))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 20 := min_le_left _ _
  set η : ℝ := min (1 / 4) (ε / (4 * (φ ^ L + ε / 4) + 1))
  have hη0 : 0 < η := by positivity
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  obtain ⟨N1, hN1⟩ := tail_sum_small hL hδ0 hδ1 hη0
  obtain ⟨N2, hN2⟩ := tail_sum_small hL (by linarith : 0 < δ / 2) (by linarith : δ / 2 ≤ 1 / 20) hη0
  refine ⟨max (max N1 N2) (⌈10 / δ⌉₊ + 10), fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N2 ≤ n + 1 := Nat.le_succ_of_le (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
  have hnδ : 10 / δ < (n : ℝ) := by
    have h1 : 10 / δ ≤ (⌈10 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈10 / δ⌉₊ : ℝ) + 10 ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
    linarith
  have h10 : 10 < δ * n := by have := (div_lt_iff₀ hδ0).mp hnδ; linarith
  have hFpos : ∀ m : ℕ, (0 : ℝ) < (F m L : ℝ) := fun m => by
    have h1 : (1 : ℝ) ≤ (F m L : ℝ) := by
      simp only [F, Nat.cast_sum, Nat.cast_pow]
      have := Finset.single_le_sum (s := range (m / 2 + 1))
        (f := fun i => (((m - i).choose i : ℕ) : ℝ) ^ L)
        (fun _ _ => by positivity) (mem_range.mpr (Nat.succ_pos (m / 2)))
      simpa using this
    linarith
  set W : Finset ℕ := (range (n / 2 + 1)).filter (fun k : ℕ => |(k : ℝ) - α * n| ≤ δ * n)
  set Sn := ∑ k ∈ W, (((n - k).choose k : ℕ) : ℝ) ^ L
  set Sn' := ∑ k ∈ W, (((n + 1 - k).choose k : ℕ) : ℝ) ^ L
  have hSn_le : Sn ≤ (F n L : ℝ) := by
    simp only [F, Nat.cast_sum, Nat.cast_pow]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  have hSn_ge : (1 - η) * (F n L : ℝ) ≤ Sn := by
    have hsplit : (F n L : ℝ) = Sn + ∑ k ∈ (range (n / 2 + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - α * n| ≤ δ * n),
        (((n - k).choose k : ℕ) : ℝ) ^ L := by
      simp only [F, Nat.cast_sum, Nat.cast_pow, Sn, W]
      exact (sum_filter_add_sum_filter_not _ _ _).symm
    have htail := hN1 n hn1
    have heq : (range (n / 2 + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - α * n| ≤ δ * n) =
        (range (n / 2 + 1)).filter (fun k : ℕ => δ * n < |(k : ℝ) - α * n|) := by
      ext k; simp [not_le]
    rw [heq] at hsplit; linarith
  have hW_sub : W ⊆ range ((n + 1) / 2 + 1) :=
    (filter_subset _ _).trans (range_mono (by omega))
  have hSn'_le : Sn' ≤ (F (n + 1) L : ℝ) := by
    simp only [F, Nat.cast_sum, Nat.cast_pow]
    exact sum_le_sum_of_subset_of_nonneg hW_sub fun _ _ _ => by positivity
  have hSn'_ge : (1 - η) * (F (n + 1) L : ℝ) ≤ Sn' := by
    have hsplit : (F (n + 1) L : ℝ) =
        Sn' + ∑ k ∈ (range ((n + 1) / 2 + 1)) \ W, (((n + 1 - k).choose k : ℕ) : ℝ) ^ L := by
      simp only [F, Nat.cast_sum, Nat.cast_pow, Sn']
      exact (sum_sdiff hW_sub).symm.trans (add_comm _ _)
    have hsub_tail : (range ((n + 1) / 2 + 1)) \ W ⊆
        (range ((n + 1) / 2 + 1)).filter (fun k : ℕ => (δ / 2) * (n + 1 : ℕ) < |(k : ℝ) - α * (n + 1 : ℕ)|) := by
      intro k hk
      simp only [Finset.mem_sdiff, mem_filter, mem_range, W, not_and, not_le] at hk ⊢
      refine ⟨hk.1, ?_⟩
      have hgt : δ * n < |(k : ℝ) - α * n| := by
        by_cases hk2 : k < n / 2 + 1
        · exact hk.2 hk2
        · have hge : (n : ℝ) / 2 ≤ (k : ℝ) := by
            have : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show n ≤ 2 * k by omega)
            linarith
          have hn10 : (10 : ℝ) ≤ n := by
            exact_mod_cast (show 10 ≤ n from le_trans (by omega) (le_trans (le_max_right _ _) hn))
          rw [abs_of_nonneg (by nlinarith only [hge, hαhi, hn10])]
          nlinarith only [hge, hαhi, hδ1, hn10]
      have htri : |(k : ℝ) - α * n| ≤ |(k : ℝ) - α * ((n + 1 : ℕ) : ℝ)| + α := by
        have h1 := abs_add_le ((k : ℝ) - α * ((n + 1 : ℕ) : ℝ)) α
        have heq : (k : ℝ) - α * ((n + 1 : ℕ) : ℝ) + α = (k : ℝ) - α * n := by push_cast; ring
        rw [heq, abs_of_pos (by linarith only [hαlo] : 0 < α)] at h1; exact h1
      push_cast at htri ⊢; linarith only [hgt, htri, h10, hαhi, hδ1]
    have htail : ∑ k ∈ (range ((n + 1) / 2 + 1)) \ W, (((n + 1 - k).choose k : ℕ) : ℝ) ^ L ≤
        η * (F (n + 1) L : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg hsub_tail fun _ _ _ => by positivity).trans (hN2 (n + 1) hn2)
    linarith
  have hwin : ∀ k ∈ W,
      (φ ^ L - ε / 4) * (((n - k).choose k : ℕ) : ℝ) ^ L ≤ (((n + 1 - k).choose k : ℕ) : ℝ) ^ L ∧
      (((n + 1 - k).choose k : ℕ) : ℝ) ^ L ≤ (φ ^ L + ε / 4) * (((n - k).choose k : ℕ) : ℝ) ^ L := by
    intro k hk
    simp only [mem_filter, mem_range, W] at hk
    have hk2 : 2 * k ≤ n := by omega
    have hcs := choose_step_n hk2
    have hden_pos : (0 : ℝ) < ((n + 1 - 2 * k : ℕ) : ℝ) := by
      have : 0 < n + 1 - 2 * k := by omega
      positivity
    have hrat_eq : (((n + 1 - k).choose k : ℕ) : ℝ) =
        (((n + 1 - k : ℕ) : ℝ) / ((n + 1 - 2 * k : ℕ) : ℝ)) * (((n - k).choose k : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, ← hcs, mul_div_cancel_left₀ _ hden_pos.ne']
    set t : ℝ := (k : ℝ) / ((n + 1 : ℕ) : ℝ)
    have h1t : ((n + 1 - k : ℕ) : ℝ) / ((n + 1 - 2 * k : ℕ) : ℝ) = (1 - t) / (1 - 2 * t) := by
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have ha : ((n + 1 - k : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (1 - t) := by
        rw [Nat.cast_sub (by omega)]; dsimp [t]; field_simp
      have hb : ((n + 1 - 2 * k : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (1 - 2 * t) := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]; dsimp [t]; field_simp
      rw [ha, hb, mul_div_mul_left _ _ hn1_pos.ne']
    have ht_dist : |t - α| ≤ 2 * δ := by
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have heq : t - α = ((k : ℝ) - α * n - α) / ((n + 1 : ℕ) : ℝ) := by
        dsimp [t]; push_cast; field_simp; ring
      rw [heq, abs_div, abs_of_pos hn1_pos, div_le_iff₀ hn1_pos]
      have htri : |(k : ℝ) - α * n - α| ≤ |(k : ℝ) - α * n| + α := by
        have := abs_sub_le ((k : ℝ) - α * n) 0 α
        simpa [abs_of_pos (by linarith only [hαlo] : 0 < α)] using this
      push_cast; linarith only [htri, hk.2, h10, hαhi, hδ0]
    have ht_hi : t ≤ 4 / 10 := by
      have := (abs_le.mp ht_dist).2; linarith only [this, hαhi, hδ1]
    have hdist_φ : |(1 - t) / (1 - 2 * t) - φ| < γ := by
      rw [← hαrat]
      have h12t : (2 : ℝ) / 10 ≤ 1 - 2 * t := by linarith only [ht_hi]
      have h12α : (4 : ℝ) / 10 ≤ 1 - 2 * α := by linarith only [hαhi]
      have h12t' : (1 : ℝ) - 2 * t ≠ 0 := by linarith only [h12t]
      have h12α' : (1 : ℝ) - 2 * α ≠ 0 := by linarith only [h12α]
      have hprod_pos : 0 < (1 - 2 * t) * (1 - 2 * α) := by nlinarith only [h12t, h12α]
      have hid : (1 - t) / (1 - 2 * t) - (1 - α) / (1 - 2 * α) = (t - α) / ((1 - 2 * t) * (1 - 2 * α)) := by
        rw [div_sub_div _ _ h12t' h12α']; congr 1; ring
      rw [hid, abs_div, abs_of_pos hprod_pos]
      have hle : |t - α| / ((1 - 2 * t) * (1 - 2 * α)) ≤ (2 * δ) / ((2 / 10) * (4 / 10)) := by gcongr
      have h25 : (2 * δ) / ((2 / 10) * (4 / 10)) = 25 * δ := by ring
      have hδγ : δ ≤ γ / 100 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith only [hle, h25, hδγ, hγ0]
    have hpow_dist : |((1 - t) / (1 - 2 * t)) ^ L - φ ^ L| < ε / 4 := by
      simpa [Real.dist_eq] using hγ (by simpa [Real.dist_eq] using hdist_φ)
    rw [hrat_eq, h1t, mul_pow]
    have hnn : (0 : ℝ) ≤ (((n - k).choose k : ℕ) : ℝ) ^ L := by positivity
    have hab := abs_lt.mp hpow_dist
    exact ⟨by nlinarith only [hab.1, hnn], by nlinarith only [hab.2, hnn]⟩
  have hSn'_lo : (φ ^ L - ε / 4) * Sn ≤ Sn' := by
    rw [mul_sum]; exact sum_le_sum fun k hk => (hwin k hk).1
  have hSn'_hi : Sn' ≤ (φ ^ L + ε / 4) * Sn := by
    rw [mul_sum]; exact sum_le_sum fun k hk => (hwin k hk).2
  have hFn_pos := hFpos n
  have hFn1_pos := hFpos (n + 1)
  have h1η_pos : 0 < 1 - η := by linarith only [hη4]
  have hφL : 0 ≤ φ ^ L + ε / 4 := by positivity
  have hlo_ratio : (1 - η) * (φ ^ L - ε / 4) ≤ (F (n + 1) L : ℝ) / (F n L : ℝ) := by
    rw [le_div_iff₀ hFn_pos]
    by_cases hφe : 0 ≤ φ ^ L - ε / 4
    · nlinarith only [hSn_ge, hSn'_lo, hSn'_le, hφe]
    · have hneg : (1 - η) * (φ ^ L - ε / 4) < 0 := mul_neg_of_pos_of_neg h1η_pos (by linarith only [hφe])
      nlinarith only [hneg, hFn_pos, hFn1_pos]
  have hhi_ratio : (F (n + 1) L : ℝ) / (F n L : ℝ) ≤ (φ ^ L + ε / 4) / (1 - η) := by
    rw [div_le_div_iff₀ hFn_pos h1η_pos]
    nlinarith only [hSn_le, hSn'_hi, hSn'_ge, hφL]
  have hη_bound : η * (φ ^ L + ε / 4) ≤ ε / 4 := by
    have h1 : η ≤ ε / (4 * (φ ^ L + ε / 4) + 1) := min_le_right _ _
    have h2 : 0 < 4 * (φ ^ L + ε / 4) + 1 := by positivity
    have h3 := (le_div_iff₀ h2).mp h1
    nlinarith only [h3, hη0, hε]
  rw [Real.dist_eq, abs_lt]
  constructor
  · nlinarith only [hlo_ratio, hη_bound, hη0, hε]
  · have hdiv_lt : (φ ^ L + ε / 4) / (1 - η) < φ ^ L + ε := by
      rw [div_lt_iff₀ h1η_pos]; nlinarith only [hη_bound, hη4, hε]
    linarith only [hhi_ratio, hdiv_lt]

end OMA.P_oeis_a181547

theorem OMA.solution : type_of% @OMA.S_oeis_a181547.main :=
  OMA.P_oeis_a181547.main_proof
