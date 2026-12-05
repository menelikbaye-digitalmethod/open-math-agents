import OMAStatements.S_oeis_a389110

open OMA.S_oeis_a389110

namespace A389110

noncomputable def upT (m k : ℕ) (p : ℝ) : ℝ := ∑ j ∈ Finset.Icc k m, pmf m j p

noncomputable def loT (m k : ℕ) (p : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), pmf m j p

theorem glue_pmf_succ (m j : ℕ) (p : ℝ) :
    pmf (m + 1) (j + 1) p = p * pmf m j p + (1 - p) * pmf m (j + 1) p := by
  simp only [pmf, Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
  by_cases hj : j < m
  · rw [show m - j = m - (j + 1) + 1 by omega, pow_succ (1 - p), pow_succ p]
    ring
  · rw [Nat.choose_eq_zero_of_lt (show m < j + 1 by omega)]
    simp [pow_succ]
    ring

theorem glue_loT_succ (m k : ℕ) (p : ℝ) :
    loT (m + 1) (k + 1) p =
      (1 - p) * loT m (k + 1) p + p * loT m k p := by
  unfold loT
  rw [Finset.sum_range_succ' (pmf (m + 1) · p),
    Finset.sum_range_succ' (pmf m · p) (k + 1)]
  simp_rw [glue_pmf_succ]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [pmf, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
    Nat.sub_zero, one_mul, pow_succ (1 - p) m]
  ring

theorem loT_antitoneOn (m k : ℕ) : AntitoneOn (loT m k) (Set.Icc (0:ℝ) 1) := by
  induction m generalizing k with
  | zero =>
    intro p hp q hq hpq
    simp [loT, Finset.sum_range_succ', pmf]
  | succ m ih =>
    intro p hp q hq hpq
    cases k with
    | zero =>
      simpa [loT, pmf] using
        pow_le_pow_left₀ (sub_nonneg.mpr hq.2) (sub_le_sub_left hpq 1) (m + 1)
    | succ k =>
      rw [glue_loT_succ, glue_loT_succ]
      have hstep : loT m k p ≤ loT m (k + 1) p := by
        rw [loT, loT, Finset.sum_range_succ (f := (pmf m · p)) (k + 1)]
        have hterm : 0 ≤ pmf m (k + 1) p := by
          unfold pmf
          have := hp.1
          have := sub_nonneg.mpr hp.2
          positivity
        linarith
      calc
        _ ≤ (1 - q) * loT m (k + 1) p + q * loT m k p := add_le_add
          (mul_le_mul_of_nonneg_left (ih _ hp hq hpq) (sub_nonneg.mpr hq.2))
          (mul_le_mul_of_nonneg_left (ih _ hp hq hpq) hq.1)
        _ ≤ _ := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hstep)]

theorem upT_eq_loT (m k : ℕ) (hk : k ≤ m) (p : ℝ) : upT m k p = loT m (m - k) (1 - p) := by
  unfold upT loT
  apply Finset.sum_nbij' (m - ·) (m - ·)
  · simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  · simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  · simp only [Finset.mem_Icc]
    omega
  · simp only [Finset.mem_range]
    omega
  · intro j hj
    have hjm := (Finset.mem_Icc.mp hj).2
    rw [pmf, pmf, Nat.choose_symm hjm, show m - (m - j) = j by omega,
      show 1 - (1 - p) = p by ring]
    ring

theorem upT_monotoneOn (m k : ℕ) : MonotoneOn (upT m k) (Set.Icc (0:ℝ) 1) := by
  intro p hp q hq hpq
  by_cases hk : k ≤ m
  · rw [upT_eq_loT m k hk, upT_eq_loT m k hk]
    apply loT_antitoneOn m (m - k) _ _ (sub_le_sub_left hpq 1)
    · exact ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩
    · exact ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  · simp [upT, Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge hk)]

theorem glue_loT_zero (m k : ℕ) : loT m k 0 = 1 := by
  unfold loT
  rw [Finset.sum_eq_single 0]
  · simp [pmf]
  · intro j _ hj
    simp [pmf, zero_pow hj]
  · simp

theorem glue_U_def (m k : ℕ) :
    U m k = sSup {p : ℝ | p ∈ Set.Icc (0:ℝ) 1 ∧ 1 / 40 ≤ loT m k p} := by
  unfold U loT
  norm_num

theorem glue_L_def (m k : ℕ) :
    L m k = sInf {p : ℝ | p ∈ Set.Icc (0:ℝ) 1 ∧ 1 / 40 ≤ upT m k p} := by
  unfold L upT
  norm_num

theorem glue_U_nonempty (m k : ℕ) :
    {p : ℝ | p ∈ Set.Icc (0:ℝ) 1 ∧ 1 / 40 ≤ loT m k p}.Nonempty := by
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [glue_loT_zero]; norm_num⟩

theorem glue_L_nonempty (m k : ℕ) (hk : k ≤ m) :
    {p : ℝ | p ∈ Set.Icc (0:ℝ) 1 ∧ 1 / 40 ≤ upT m k p}.Nonempty := by
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [upT_eq_loT m k hk, sub_self, glue_loT_zero]
  norm_num

theorem U_le_of (m k : ℕ) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (h : loT m k q < 1/40) : U m k ≤ q := by
  rw [glue_U_def]
  apply csSup_le (glue_U_nonempty m k)
  intro p hp
  by_contra! hpq
  exact (not_lt_of_ge (hp.2.trans (loT_antitoneOn m k hq hp.1 hpq.le))) h

theorem le_U_of (m k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (h : (1/40:ℝ) ≤ loT m k p) : p ≤ U m k := by
  rw [glue_U_def]
  exact le_csSup ⟨1, fun _ hx => hx.1.2⟩ ⟨hp, h⟩

theorem le_L_of (m k : ℕ) (hk : k ≤ m) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (h : upT m k r < 1/40) : r ≤ L m k := by
  rw [glue_L_def]
  apply le_csInf (glue_L_nonempty m k hk)
  intro p hp
  by_contra! hpr
  exact (not_lt_of_ge (hp.2.trans (upT_monotoneOn m k hp.1 hr hpr.le))) h

theorem L_le_of (m k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (h : (1/40:ℝ) ≤ upT m k p) : L m k ≤ p := by
  rw [glue_L_def]
  exact csInf_le ⟨0, fun _ hx => hx.1.1⟩ ⟨hp, h⟩

theorem glue_refl_mem {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    1 - p ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩

theorem L_eq_one_sub_U (m k : ℕ) (hk : k ≤ m) : L m k = 1 - U m (m - k) := by
  apply le_antisymm
  · apply le_sub_comm.mp
    rw [glue_U_def]
    apply csSup_le (glue_U_nonempty m (m - k))
    intro p hp
    apply le_sub_comm.mp
    apply L_le_of m k (glue_refl_mem hp.1)
    simpa only [upT_eq_loT m k hk, sub_sub_cancel] using hp.2
  · rw [glue_L_def]
    apply le_csInf (glue_L_nonempty m k hk)
    intro p hp
    apply sub_le_comm.mp
    apply le_U_of m (m - k) (glue_refl_mem hp.1)
    simpa only [upT_eq_loT m k hk] using hp.2

theorem width_le_of (m k : ℕ) (hk : k ≤ m) {q r : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (h1 : loT m k q < 1/40) (h2 : upT m k r < 1/40) : U m k - L m k ≤ q - r := by
  exact sub_le_sub (U_le_of m k hq h1) (le_L_of m k hk hr h2)

theorem lt_width_of (m k : ℕ) (hk : k ≤ m) {p1 p2 : ℝ} (hp1 : p1 ∈ Set.Icc (0:ℝ) 1) (hp2 : p2 ∈ Set.Icc (0:ℝ) 1)
    (h1 : (1/40:ℝ) ≤ loT m k p1) (h2 : (1/40:ℝ) ≤ upT m k p2) : p1 - p2 ≤ U m k - L m k := by
  exact sub_le_sub (le_U_of m k hp1 h1) (L_le_of m k hp2 h2)

theorem width_le_of_refl (m k : ℕ) (hk : k ≤ m) {q q' : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (hq' : q' ∈ Set.Icc (0:ℝ) 1)
    (h1 : loT m k q < 1/40) (h2 : loT m (m - k) q' < 1/40) : U m k - L m k ≤ q + q' - 1 := by
  rw [L_eq_one_sub_U m k hk]
  linarith [U_le_of m k hq h1, U_le_of m (m - k) hq' h2]

theorem W_le_of (m : ℕ) {w : ℝ} (h : ∀ k ≤ m, U m k - L m k ≤ w) : W m ≤ w := by
  unfold W
  exact Finset.sup'_le _ _ fun k hk => h k (Finset.mem_range_succ_iff.mp hk)

theorem lt_W_of (m k : ℕ) (hk : k ≤ m) {w : ℝ} (h : w < U m k - L m k) : w < W m := by
  exact h.trans_le (Finset.le_sup' (fun j => U m j - L m j) (Finset.mem_range_succ_iff.mpr hk))

theorem a_le_of (n m : ℕ) (hm : 1 ≤ m) (h : W m ≤ 1 / (n : ℝ)) : a n ≤ m := by
  exact Nat.sInf_le (s := {m : ℕ | 1 ≤ m ∧ W m ≤ 1 / (n : ℝ)}) ⟨hm, h⟩

theorem a_eq_of (n X : ℕ) (hX1 : 1 ≤ X) (hX : W X ≤ 1 / (n : ℝ))
    (hlt : ∀ m, 1 ≤ m → m < X → 1 / (n : ℝ) < W m) : a n = X := by
  apply le_antisymm (a_le_of n X hX1 hX)
  have hm : 1 ≤ a n ∧ W (a n) ≤ 1 / (n : ℝ) :=
    Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ W m ≤ 1 / (n : ℝ)}) ⟨X, hX1, hX⟩
  exact le_of_not_gt fun h => (hlt _ hm.1 h).not_ge hm.2

theorem U_le_one (m k : ℕ) : U m k ≤ 1 := by
  rw [glue_U_def]
  exact csSup_le (glue_U_nonempty m k) fun _ hp => hp.1.2

theorem zero_le_L (m k : ℕ) : 0 ≤ L m k := by
  by_cases hk : k ≤ m
  · rw [glue_L_def]
    exact le_csInf (glue_L_nonempty m k hk) fun _ hp => hp.1.1
  · simp [L, Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge hk), show ¬ (0.025 : ℝ) ≤ 0 by norm_num]

theorem W_le_one (m : ℕ) : W m ≤ 1 := by
  apply W_le_of
  intro k _
  exact (sub_le_self _ (zero_le_L m k)).trans (U_le_one m k)

theorem ratIcc (a b : ℕ) (hab : 0 < a + b) : ((a : ℝ) / ((a : ℝ) + b)) ∈ Set.Icc (0:ℝ) 1 := by
  have hd : (0 : ℝ) < (a : ℝ) + b := by exact_mod_cast hab
  exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_one hd).mpr (le_add_of_nonneg_right (Nat.cast_nonneg b))⟩

theorem glue_pmf_rat (m j a b : ℕ) (hab : 0 < a + b) :
    pmf m j ((a : ℝ) / ((a : ℝ) + b)) =
      ((m.choose j * a ^ j * b ^ (m - j) : ℕ) : ℝ) / (((a + b) ^ m : ℕ) : ℝ) := by
  by_cases hj : j ≤ m
  · have hd : (0 : ℝ) < (a : ℝ) + b := by exact_mod_cast hab
    have hc : 1 - (a : ℝ) / ((a : ℝ) + b) = b / ((a : ℝ) + b) := by
      field_simp
      ring
    unfold pmf
    push_cast
    rw [hc, div_pow, div_pow, mul_div_assoc' (m.choose j : ℝ), div_mul_div_comm, ← pow_add,
      show j + (m - j) = m by omega]
  · simp [pmf, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)]

theorem glue_sum_rat (s : Finset ℕ) (m a b : ℕ) (hab : 0 < a + b) :
    (∑ j ∈ s, pmf m j ((a : ℝ) / ((a : ℝ) + b))) =
      ((∑ j ∈ s, m.choose j * a ^ j * b ^ (m - j) : ℕ) : ℝ) /
        (((a + b) ^ m : ℕ) : ℝ) := by
  simp only [glue_pmf_rat m _ a b hab, Nat.cast_sum, Finset.sum_div]

theorem glue_rat_lt {v d : ℕ} (hd : 0 < d) (h : 40 * v < d) :
    (v : ℝ) / d < 1 / 40 := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hd) (by norm_num), one_mul, mul_comm]
  exact_mod_cast h

theorem glue_rat_le {v d : ℕ} (hd : 0 < d) (h : d ≤ 40 * v) :
    (1 / 40 : ℝ) ≤ v / d := by
  rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hd), one_mul, mul_comm]
  exact_mod_cast h

theorem loT_lt_of_nat (m k a b : ℕ) (hab : 0 < a + b)
    (h : 40 * ∑ j ∈ Finset.range (k + 1), m.choose j * a ^ j * b ^ (m - j) < (a + b) ^ m) :
    loT m k ((a : ℝ) / ((a : ℝ) + b)) < 1 / 40 := by
  unfold loT
  rw [glue_sum_rat _ m a b hab]
  exact glue_rat_lt (pow_pos hab m) h

theorem le_loT_of_nat (m k a b : ℕ) (hab : 0 < a + b)
    (h : (a + b) ^ m ≤ 40 * ∑ j ∈ Finset.range (k + 1), m.choose j * a ^ j * b ^ (m - j)) :
    (1 / 40 : ℝ) ≤ loT m k ((a : ℝ) / ((a : ℝ) + b)) := by
  unfold loT
  rw [glue_sum_rat _ m a b hab]
  exact glue_rat_le (pow_pos hab m) h

theorem upT_lt_of_nat (m k a b : ℕ) (hab : 0 < a + b)
    (h : 40 * ∑ j ∈ Finset.Icc k m, m.choose j * a ^ j * b ^ (m - j) < (a + b) ^ m) :
    upT m k ((a : ℝ) / ((a : ℝ) + b)) < 1 / 40 := by
  unfold upT
  rw [glue_sum_rat _ m a b hab]
  exact glue_rat_lt (pow_pos hab m) h

theorem le_upT_of_nat (m k a b : ℕ) (hab : 0 < a + b)
    (h : (a + b) ^ m ≤ 40 * ∑ j ∈ Finset.Icc k m, m.choose j * a ^ j * b ^ (m - j)) :
    (1 / 40 : ℝ) ≤ upT m k ((a : ℝ) / ((a : ℝ) + b)) := by
  unfold upT
  rw [glue_sum_rat _ m a b hab]
  exact glue_rat_le (pow_pos hab m) h

theorem main_of
    (hbig : ∀ n : ℕ, 6 ≤ n → W (4 * n ^ 2 + n - 2) ≤ 1 / (n : ℝ))
    (hsmall : ∀ n : ℕ, 2 ≤ n → n ≤ 5 →
      W (4 * n ^ 2 + n - 1) ≤ 1 / (n : ℝ) ∧ ∀ m : ℕ, 1 ≤ m → m < 4 * n ^ 2 + n - 1 → 1 / (n : ℝ) < W m) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 48 → a n ≤ 4 * n ^ 2 + n - 1) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ 5 → a n = 4 * n ^ 2 + n - 1) ∧
    (∀ n : ℕ, 6 ≤ n → a n < 4 * n ^ 2 + n - 1) := by
  have small (n : ℕ) (h₂ : 2 ≤ n) (h₅ : n ≤ 5) : a n = 4 * n ^ 2 + n - 1 :=
    a_eq_of n _ (by omega) (hsmall n h₂ h₅).1 (hsmall n h₂ h₅).2
  have big (n : ℕ) (hn : 6 ≤ n) : a n < 4 * n ^ 2 + n - 1 := by
    have := a_le_of n _ (by omega) (hbig n hn)
    omega
  refine ⟨?_, small, big⟩
  intro n hn _
  by_cases h₆ : 6 ≤ n
  · exact (big n h₆).le
  by_cases h₂ : 2 ≤ n
  · exact (small n h₂ (by omega)).le
  obtain rfl : n = 1 := by omega
  have h := a_le_of 1 1 (by decide) (by simpa using W_le_one 1)
  omega


section Mod_core
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology


lemma core_loT_deriv (m k : ℕ) (hk : k < m) (p : ℝ) :
    HasDerivAt (loT m k)
      (-(m.choose k : ℝ) * (m-k : ℕ) * p^k * (1-p)^(m-k-1)) p := by
  induction k with
  | zero =>
    rw [show loT m 0 = fun x : ℝ => (1-x)^m by funext x; simp [loT,pmf]]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one]
    apply (((hasDerivAt_id p).const_sub 1).pow m).congr_deriv
    simp
  | succ k ih =>
    have hs : loT m (k+1) = fun x => loT m k x + pmf m (k+1) x := by
      funext x
      exact Finset.sum_range_succ _ _
    rw [hs]
    have hd := ((((hasDerivAt_id p).pow (k+1)).const_mul (m.choose (k+1) : ℝ)).mul
      (((hasDerivAt_id p).const_sub 1).pow (m-(k+1))))
    apply ((ih (by omega)).add hd).congr_deriv
    have hc : (m.choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ) = (m.choose k : ℝ) * (m-k : ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq m k
    simp only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, mul_one]
    rw [show m-(k+1) = m-k-1 by omega]
    linear_combination p^k * (1-p)^(m-k-1) * hc

lemma core_loT_zero (m k : ℕ) : loT m k 0 = 1 := by
  unfold loT
  rw [Finset.sum_eq_single 0]
  · simp [pmf]
  · intro b _ hb
    simp [pmf, zero_pow hb]
  · simp

lemma core_loT_one (m k : ℕ) (hk : k < m) : loT m k 1 = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have h : m-j ≠ 0 := by have := Finset.mem_range.mp hj; omega
  simp [pmf,h]

noncomputable def core_D (r u : ℝ) : ℝ :=
  Real.log (1+u) - r * (Real.log (r+u) - Real.log r)

noncomputable def core_A (r u : ℝ) : ℝ := (1-r) / ((1+u)*(r+u))

lemma core_D_deriv {r u : ℝ} (hr : r < 1) (hu : -r < u) :
    HasDerivAt (core_D r) (u * core_A r u) u := by
  have h₁ : 0 < 1+u := by linarith
  have h₂ : 0 < r+u := by linarith
  have d (a : ℝ) (ha : a+u ≠ 0) :
      HasDerivAt (fun z : ℝ => Real.log (a+z)) (1/(a+u)) u := by
    convert ((hasDerivAt_id u).const_add a).log ha using 1 <;> simp
  apply ((d 1 h₁.ne').sub (((d r h₂.ne').sub_const (Real.log r)).const_mul r)).congr_deriv
  unfold core_A
  field_simp
  ring

/-- Scale both arguments by t. The derivative of their difference has the same sign even when x and y straddle zero. -/
lemma core_scaled_anti {r x y : ℝ} (hr : 0 < r) (hr1 : r < 1) (hx : -r < x)
    (hxy : x ≤ y) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    core_D r y / y^2 ≤ core_D r x / x^2 := by
  let f := fun t : ℝ => core_D r (t*x)/x^2 - core_D r (t*y)/y^2
  have dom {z t : ℝ} (hz : -r < z) (ht : t ∈ Icc (0:ℝ) 1) : -r < t*z := by
    rcases le_total 0 z with h|h
    · linarith [mul_nonneg ht.1 h]
    · linarith [mul_nonneg (sub_nonneg.mpr ht.2) (neg_nonneg.mpr h)]
  have d {z t : ℝ} (hz : -r < z) (hz0 : z ≠ 0) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => core_D r (s*z)/z^2) (t*core_A r (t*z)) t := by
    apply (((core_D_deriv hr1 (dom hz ht)).comp t ((hasDerivAt_id t).mul_const z)).div_const (z^2)).congr_deriv
    field_simp
  have hy : -r < y := hx.trans_le hxy
  have df {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (t * core_A r (t*x) - t * core_A r (t*y)) t :=
    (d hx hx0 ht).sub (d hy hy0 ht)
  have mo : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => (df ht).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun t ht => (df ⟨ht.1.le,ht.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
      rw [(df ht').deriv, sub_nonneg]
      apply mul_le_mul_of_nonneg_left _ ht.1.le
      apply div_le_div_of_nonneg_left (by linarith : 0 ≤ 1-r)
      · have := dom hx ht'
        exact mul_pos (by linarith) (by linarith)
      · have := dom hx ht'
        have h := mul_le_mul_of_nonneg_left hxy ht.1.le
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h := mo (show 0 ∈ Icc (0:ℝ) 1 by simp) (show 1 ∈ Icc (0:ℝ) 1 by simp) zero_le_one
  simpa [f, core_D, sub_nonneg] using h

noncomputable def core_K (r p : ℝ) : ℝ :=
  r*(Real.log r - Real.log p) + (1-r)*(Real.log (1-r) - Real.log (1-p))

lemma core_K_deriv {r p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (core_K r) ((p-r)/(p*(1-p))) p := by
  have h := (Real.hasDerivAt_log hp.1.ne').const_sub (Real.log r)
  have h' := (((hasDerivAt_id p).const_sub 1).log (by change 1-p ≠ 0; linarith [hp.2])).const_sub (Real.log (1-r))
  apply ((h.const_mul r).add (h'.const_mul (1-r))).congr_deriv
  simp only [id_eq]
  field_simp [hp.1.ne', show 1-p ≠ 0 by linarith [hp.2]]
  ring

lemma core_inc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt f d x) : f a ≤ f b := by
  rcases hab.eq_or_lt with rfl|hab
  · rfl
  obtain ⟨c,hc,e⟩ := exists_deriv_eq_slope f hab hf (fun x hx =>
    (hd x hx).choose_spec.2.differentiableAt.differentiableWithinAt)
  have h := (hd c hc).choose_spec
  rw [h.2.deriv, eq_div_iff (sub_pos.mpr hab).ne'] at e
  linarith [mul_nonneg h.1 (sub_nonneg.mpr hab.le)]

/-- The derivative of the difference factors through the nonnegative square of 2x-1. -/
lemma core_pinsker {r p : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) :
    2*(p-r)^2 ≤ core_K r p := by
  let f := fun x : ℝ => core_K r x - 2*(x-r)^2
  have d {x : ℝ} (h : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt f ((x-r)*(2*x-1)^2/(x*(1-x))) x := by
    apply ((core_K_deriv h).sub ((((hasDerivAt_id x).sub_const r).pow 2).const_mul 2)).congr_deriv
    simp only [id_eq]
    field_simp [h.1.ne', show 1-x ≠ 0 by linarith [h.2]]
    ring
  have z : f r = 0 := by simp [f,core_K]
  suffices hh : 0 ≤ f p by simpa [f] using hh
  rcases le_total r p with h|h
  · rw [← z]
    have dom {x : ℝ} (hx : x ∈ Icc r p) : x ∈ Ioo (0:ℝ) 1 :=
      ⟨hr.1.trans_le hx.1,hx.2.trans_lt hp.2⟩
    apply core_inc h (fun x hx => (d (dom hx)).continuousAt.continuousWithinAt)
    intro x hx
    refine ⟨_, ?_, d (dom ⟨hx.1.le,hx.2.le⟩)⟩
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1.le) (sq_nonneg _))
      (mul_nonneg (hr.1.trans hx.1).le (sub_nonneg.mpr (hx.2.trans hp.2).le))
  · have dom {x : ℝ} (hx : x ∈ Icc p r) : x ∈ Ioo (0:ℝ) 1 :=
      ⟨hp.1.trans_le hx.1,hx.2.trans_lt hr.2⟩
    have hh : -f p ≤ -f r := by
      apply core_inc h (fun x hx => (d (dom hx)).neg.continuousAt.continuousWithinAt)
      intro x hx
      refine ⟨_, neg_nonneg.mpr ?_, (d (dom ⟨hx.1.le,hx.2.le⟩)).neg⟩
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2.le)
        (sq_nonneg _)) (mul_nonneg (hp.1.trans hx.1).le (sub_nonneg.mpr (hx.2.trans hr.2).le))
    linarith

noncomputable def core_u (r p : ℝ) : ℝ := (p-r)/(1-p)

lemma core_D_eq {r p : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) :
    core_D r (core_u r p) = core_K r p := by
  have h : 1-p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have h' : 1-r ≠ 0 := (sub_pos.mpr hr.2).ne'
  unfold core_D core_u core_K
  rw [show 1+(p-r)/(1-p) = (1-r)/(1-p) by field_simp; ring,
      show r+(p-r)/(1-p) = p*(1-r)/(1-p) by field_simp; ring,
      Real.log_div h' h, Real.log_div (mul_ne_zero hp.1.ne' h') h, Real.log_mul hp.1.ne' h']
  ring

noncomputable def core_T (m r p : ℝ) : ℝ :=
  if p < r then -Real.sqrt (2*m*core_K r p) else Real.sqrt (2*m*core_K r p)

lemma core_T_sq {m r p : ℝ} (hm : 0 < m) (hr : r ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1) :
    (core_T m r p)^2 = 2*m*core_K r p := by
  have h := core_pinsker hr hp
  have hK : 0 ≤ core_K r p := by nlinarith [sq_nonneg (p-r)]
  unfold core_T
  have hh : 0 ≤ 2*m*core_K r p := mul_nonneg (by positivity) hK
  split <;> simp only [neg_sq, Real.sq_sqrt hh]

lemma core_T_cont {m r p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (core_T m r) p := by
  have hc := ((core_K_deriv (r := r) hp).continuousAt.const_mul (2*m)).sqrt
  by_cases he : p=r
  · subst p
    have hz : Real.sqrt (2*m*core_K r r) = 0 := by simp [core_K]
    change Tendsto _ _ _
    simp only [core_T, lt_irrefl, if_false, hz]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa [hz] using hc.tendsto.neg)
      (by simpa [hz] using hc.tendsto)
      (fun x => by unfold core_T; split <;> linarith [Real.sqrt_nonneg (2*m*core_K r x)])
      (fun x => by unfold core_T; split <;> linarith [Real.sqrt_nonneg (2*m*core_K r x)])
  · rcases lt_or_gt_of_ne he with h|h
    · exact hc.neg.congr_of_eventuallyEq (by filter_upwards [gt_mem_nhds h] with x hx; simp [core_T,hx])
    · exact hc.congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds h] with x hx; simp [core_T,hx.not_gt])

lemma core_T_deriv {m r p : ℝ} (hm : 0 < m) (hr : r ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) 1) (hne : p ≠ r) :
    HasDerivAt (core_T m r) (m*((p-r)/(p*(1-p)))/core_T m r p) p := by
  have hk : 0 < core_K r p := lt_of_lt_of_le
    (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (core_pinsker hr hp)
  have hroot : 0 < 2*m*core_K r p := by positivity
  have hd := ((core_K_deriv (r := r) hp).const_mul (2*m)).sqrt hroot.ne'
  rcases lt_or_gt_of_ne hne with h|h
  · apply (hd.neg.congr_of_eventuallyEq ?_).congr_deriv
    · simp only [core_T,if_pos h]
      ring
    · filter_upwards [gt_mem_nhds h] with x hx
      simp [core_T,hx]
  · apply (hd.congr_of_eventuallyEq ?_).congr_deriv
    · simp only [core_T,if_neg h.not_gt]
      ring
    · filter_upwards [lt_mem_nhds h] with x hx
      simp [core_T,hx.not_gt]

lemma core_ratio_pos {m r p : ℝ} (hm : 0 < m) (hr : r ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) 1) (hne : p ≠ r) : 0 < core_T m r p / core_u r p := by
  have hk : 0 < core_K r p := lt_of_lt_of_le
    (mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (core_pinsker hr hp)
  have hs : 0 < Real.sqrt (2*m*core_K r p) := Real.sqrt_pos.2 (by positivity)
  rcases lt_or_gt_of_ne hne with h|h
  · exact div_pos_of_neg_of_neg (by simpa [core_T,h] using hs)
      (div_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hp.2))
  · exact div_pos (by simpa [core_T,h.not_gt] using hs)
      (div_pos (sub_pos.mpr h) (sub_pos.mpr hp.2))

lemma core_ratio_anti {m r p q : ℝ} (hm : 0 < m) (hr : r ∈ Ioo (0:ℝ) 1)
    (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) (hpq : p ≤ q) (hp0 : p ≠ r) (hq0 : q ≠ r) :
    core_T m r q / core_u r q ≤ core_T m r p / core_u r p := by
  have h : -r < core_u r p := by
    apply (lt_div_iff₀ (sub_pos.mpr hp.2)).mpr
    nlinarith [mul_pos hp.1 (sub_pos.mpr hr.2)]
  have h' : core_u r p ≤ core_u r q := by
    apply (div_le_div_iff₀ (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_pos.mpr hr.2).le]
  have hu {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hxr : x ≠ r) : core_u r x ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hxr) (sub_pos.mpr hx.2).ne'
  have hs := core_scaled_anti hr.1 hr.2 h h' (hu hp hp0) (hu hq hq0)
  rw [core_D_eq hr hp, core_D_eq hr hq] at hs
  have he (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : (core_T m r x / core_u r x)^2 =
      (2*m)*(core_K r x / (core_u r x)^2) := by rw [div_pow,core_T_sq hm hr hx]; ring
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*m by positivity)
  rw [← he q hq, ← he p hp] at hs'
  nlinarith [core_ratio_pos hm hr hp hp0, core_ratio_pos hm hr hq hq0]

lemma core_K_left {r : ℝ} (hr : 0 < r) : Tendsto (core_K r) (𝓝[>] 0) atTop := by
  have h₁ : Tendsto (fun p : ℝ => Real.log r - Real.log p) (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg,Function.comp_apply] using
      (tendsto_const_nhds (x := Real.log r)).add_atTop (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have h₂ : ContinuousAt (fun p : ℝ => (1-r)*(Real.log (1-r)-Real.log (1-p))) 0 := by
    fun_prop (disch := norm_num)
  exact (h₁.const_mul_atTop hr).atTop_add h₂.continuousWithinAt

lemma core_K_right {r : ℝ} (hr : r < 1) : Tendsto (core_K r) (𝓝[<] 1) atTop := by
  have h : Tendsto (fun p : ℝ => 1-p) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : ContinuousAt (fun p : ℝ => 1-p) 1 := by fun_prop
      simpa using (show Tendsto (fun p : ℝ => 1-p) (𝓝[<] 1) (𝓝 (1-1)) from h.continuousWithinAt)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 < 1-x
      exact sub_pos.mpr (show x<1 from hx)
  convert (core_K_left (sub_pos.mpr hr)).comp h using 1
  funext x
  simp [core_K,add_comm]

lemma core_T_left {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    Tendsto (core_T m r) (𝓝[>] 0) atBot := by
  have h := tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp ((core_K_left hr).const_mul_atTop
    (show 0 < 2*m by positivity)))
  apply h.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with x hx
  simp [Function.comp_def,core_T,show x<r from hx]

lemma core_T_right {m r : ℝ} (hm : 0 < m) (hr : r < 1) :
    Tendsto (core_T m r) (𝓝[<] 1) atTop := by
  have h := Real.tendsto_sqrt_atTop.comp ((core_K_right hr).const_mul_atTop (show 0<2*m by positivity))
  apply h.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with x hx
  simp [core_T,(show r<x from hx).not_gt]

lemma core_segment {f : ℝ → ℝ} {a b fa fb : ℝ} (hab : a < b)
    (ha : Tendsto f (𝓝[>] a) (𝓝 fa)) (hb : Tendsto f (𝓝[<] b) (𝓝 fb))
    (hd : ∀ x ∈ Ioo a b, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt f d x) : fa ≤ fb := by
  obtain ⟨c,hc,h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope' f (deriv f) hab id (fun _ => 1)
    (fun x hx => ((hd x hx).choose_spec.2.differentiableAt).hasDerivAt)
    (fun x _ => hasDerivAt_id x) ha continuousAt_id.continuousWithinAt
    hb continuousAt_id.continuousWithinAt
  rw [(hd c hc).choose_spec.2.deriv] at h
  simp only [id_eq,mul_one] at h
  linarith [mul_nonneg (sub_nonneg.mpr hab.le) (hd c hc).choose_spec.1]

/-- Compare from the left endpoint when the density ratio at p is at least one, and from the right endpoint otherwise. -/
lemma core_cross {H G R g : ℝ → ℝ} {r p : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo r 1)
    (h₀ : Tendsto (fun x => H x-G x) (𝓝[>] 0) (𝓝 0))
    (h₁ : Tendsto (fun x => H x-G x) (𝓝[<] 1) (𝓝 0))
    (hc : ∀ x ∈ Ioo (0:ℝ) 1, ContinuousAt (fun y => H y-G y) x)
    (hd : ∀ x ∈ Ioo (0:ℝ) 1, x ≠ r → HasDerivAt (fun y => H y-G y) ((R x-1)*g x) x)
    (hg : ∀ x ∈ Ioo (0:ℝ) 1, x ≠ r → 0 ≤ g x)
    (hR : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1, x ≤ y → x ≠ r → y ≠ r → R y ≤ R x) :
    G p ≤ H p := by
  have hpm : p ∈ Ioo (0:ℝ) 1 := ⟨hr.1.trans hp.1,hp.2⟩
  rcases le_total 1 (R p) with hc₁|hc₁
  · have d {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hxp : x ≤ p) (hxr : x ≠ r) :
        ∃ d, 0 ≤ d ∧ HasDerivAt (fun y => H y-G y) d x :=
      ⟨_,mul_nonneg (sub_nonneg.mpr (hc₁.trans (hR x hx p hpm hxp hxr hp.1.ne'))) (hg x hx hxr),hd x hx hxr⟩
    have l := core_segment hr.1 h₀ (hc r hr).continuousWithinAt (fun x hx =>
      d ⟨hx.1,hx.2.trans hr.2⟩ (hx.2.trans hp.1).le hx.2.ne)
    have u := core_segment hp.1 (hc r hr).continuousWithinAt (hc p hpm).continuousWithinAt
      (fun x hx => d ⟨hr.1.trans hx.1,hx.2.trans hp.2⟩ hx.2.le hx.1.ne')
    exact sub_nonneg.mp (l.trans u)
  · have hh := core_segment (f := fun x => -(H x-G x)) hp.2 (hc p hpm).neg.continuousWithinAt
      (by simpa using h₁.neg) (fun x hx => by
        have hm : x ∈ Ioo (0:ℝ) 1 := ⟨hpm.1.trans hx.1,hx.2⟩
        have he := (hp.1.trans hx.1).ne'
        refine ⟨_,neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg ?_ (hg x hm he)),(hd x hm he).neg⟩
        exact sub_nonpos.mpr ((hR p hpm x hm hx.1.le hp.1.ne' he).trans hc₁))
    change -(H p-G p) ≤ 0 at hh
    linarith

noncomputable def core_g (x : ℝ) : ℝ := Real.exp (-(1/2:ℝ)*x^2)

noncomputable def core_Phi (z : ℝ) : ℝ :=
  1/2 + (∫ x in (0:ℝ)..z, core_g x) / Real.sqrt (2*Real.pi)

lemma core_Phi_deriv (x : ℝ) :
    HasDerivAt core_Phi (core_g x / Real.sqrt (2*Real.pi)) x := by
  have hc : Continuous core_g := by unfold core_g; fun_prop
  exact ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const _).const_add _

lemma core_Phi_top : Tendsto core_Phi atTop (𝓝 1) := by
  have hi : Integrable core_g := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)
  have hd := intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have he : (∫ x in Ioi (0:ℝ), core_g x) = Real.sqrt (2*Real.pi)/2 := by
    simpa [core_g,div_eq_mul_inv,mul_comm] using integral_gaussian_Ioi (1/2)
  rw [he] at hd
  have hz : Real.sqrt (2*Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hv : (1/2:ℝ) + (Real.sqrt (2*Real.pi)/2)/Real.sqrt (2*Real.pi) = 1 := by
    field_simp
    ring
  rw [← hv]
  exact (hd.div_const _).const_add _

lemma core_Phi_neg (x : ℝ) : core_Phi (-x) = 1-core_Phi x := by
  have h := intervalIntegral.integral_comp_neg (f := core_g) (a := (0:ℝ)) (b := x)
  simp only [core_g, neg_sq, neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-x)] at h
  unfold core_Phi core_g
  linear_combination h / Real.sqrt (2*Real.pi)

lemma core_Phi_bot : Tendsto core_Phi atBot (𝓝 0) := by
  have h := (core_Phi_top.comp tendsto_neg_atBot_atTop).const_sub (1:ℝ)
  simpa [Function.comp_def,core_Phi_neg] using h

lemma core_Phi_mono : Monotone core_Phi := by
  apply monotone_of_deriv_nonneg (fun x => (core_Phi_deriv x).differentiableAt)
  intro x
  rw [(core_Phi_deriv x).deriv]
  unfold core_g
  positivity

/-- The degree-eleven Taylor polynomial of exp(-x). -/
noncomputable def core_P (x : ℝ) : ℝ :=
  1 - x^1/1 + x^2/2 - x^3/6 + x^4/24 - x^5/120 + x^6/720 - x^7/5040 + x^8/40320 - x^9/362880 + x^10/3628800 - x^11/39916800

/-- The primitive from zero of the Taylor lower bound evaluated at x squared over two. -/
noncomputable def core_Q (x : ℝ) : ℝ :=
  x^1/1 - x^3/6 + x^5/40 - x^7/336 + x^9/3456 - x^11/42240 + x^13/599040 - x^15/9676800 + x^17/175472640 - x^19/3530096640 + x^21/78033715200 - x^23/1880240947200

lemma core_P_lower (x : ℝ) (hx : 0 ≤ x) : core_P x ≤ Real.exp (-x) := by
  let f := fun y : ℝ => -(core_P y * Real.exp y)
  have d (x : ℝ) : HasDerivAt f (x^11/39916800 * Real.exp x) x := by
    have term (j : ℕ) (a : ℝ) := ((hasDerivAt_id x).pow j).div_const a
    have pd := hasDerivAt_const x (1:ℝ)
      |>.sub (term 1 1) |>.add (term 2 2)
      |>.sub (term 3 6) |>.add (term 4 24)
      |>.sub (term 5 120) |>.add (term 6 720)
      |>.sub (term 7 5040) |>.add (term 8 40320)
      |>.sub (term 9 362880) |>.add (term 10 3628800)
      |>.sub (term 11 39916800)
    apply ((pd.mul (Real.hasDerivAt_exp x)).neg).congr_deriv
    simp only [Pi.pow_apply,Pi.add_apply,Pi.sub_apply,id_eq]
    ring
  have h := core_inc hx (fun y _ => (d y).continuousAt.continuousWithinAt)
    (fun y hy => ⟨_, by positivity [hy.1], d y⟩)
  change -(core_P 0 * Real.exp 0) ≤ -(core_P x * Real.exp x) at h
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos x)]
  norm_num [core_P] at h ⊢
  linarith

lemma core_Q_deriv (x : ℝ) : HasDerivAt core_Q (core_P (x^2/2)) x := by
  have term (j : ℕ) (a : ℝ) := ((hasDerivAt_id x).pow j).div_const a
  have pd := term 1 1
    |>.sub (term 3 6) |>.add (term 5 40)
    |>.sub (term 7 336) |>.add (term 9 3456)
    |>.sub (term 11 42240) |>.add (term 13 599040)
    |>.sub (term 15 9676800) |>.add (term 17 175472640)
    |>.sub (term 19 3530096640) |>.add (term 21 78033715200)
    |>.sub (term 23 1880240947200)
  apply pd.congr_deriv
  simp only [id_eq, core_P]
  ring

lemma core_normal_cut : 1 - core_Phi (49/25) < 1/40 := by
  let b := Real.sqrt (2*Real.pi)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  let f := fun x => b*(core_Phi x-1/2) - core_Q x
  have d (x : ℝ) : HasDerivAt f (core_g x - core_P (x^2/2)) x := by
    apply ((((core_Phi_deriv x).sub_const (1/2:ℝ)).const_mul b).sub (core_Q_deriv x)).congr_deriv
    change b*(core_g x/b) - _ = _
    field_simp
  have h := core_inc (show (0:ℝ) ≤ 49/25 by norm_num)
    (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => ⟨_, by
      apply sub_nonneg.mpr
      unfold core_g
      rw [show -(1/2:ℝ)*x^2 = -(x^2/2) by ring]
      exact core_P_lower _ (by positivity), d x⟩)
  have h0 : f 0 = 0 := by norm_num [f,core_Phi,core_Q]
  rw [h0] at h
  change 0 ≤ b*(core_Phi (49/25)-1/2) - core_Q (49/25) at h
  have bs : b^2 = 2*Real.pi := Real.sq_sqrt (by positivity)
  have hpi := Real.pi_lt_d4
  have hq : 0 < core_Q (49/25) := by norm_num [core_Q]
  have hs : (19/40:ℝ)^2*(2*3.1416) < (core_Q (49/25))^2 := by norm_num [core_Q]
  have hbound : (19/40)*b < core_Q (49/25) := by nlinarith
  by_contra! hn
  nlinarith [mul_nonneg hb.le (show 0 ≤ (39/40:ℝ) - core_Phi (49/25) by linarith)]

lemma core_exp_kernel {m k : ℕ} {r p : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (ha : (m:ℝ)*r = (k+1:ℕ)) (hb : (m:ℝ)*(1-r) = (m-k-1:ℕ)) :
    Real.exp (-(m:ℝ)*core_K r p) =
      p^(k+1)*(1-p)^(m-k-1)/(r^(k+1)*(1-r)^(m-k-1)) := by
  have he : -(m:ℝ)*core_K r p =
      ((k+1:ℕ):ℝ)*(Real.log p-Real.log r) +
      ((m-k-1:ℕ):ℝ)*(Real.log (1-p)-Real.log (1-r)) := by
    rw [← ha,← hb]
    unfold core_K
    ring
  rw [he, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_sub, Real.exp_sub,
    Real.exp_log hp.1,Real.exp_log hr.1,Real.exp_log (sub_pos.mpr hp.2),Real.exp_log (sub_pos.mpr hr.2), div_pow, div_pow, mul_div_mul_comm]

/-- Signed relative entropy transforms the Gaussian density. Its ratio to the binomial derivative is controlled by core_ratio_anti. -/
lemma core_compare {m k : ℕ} (hk : k+1 < m) {p : ℝ} (hp : p ∈ Ioo (((k:ℝ)+1)/m) 1) :
    loT m k p ≤ 1 - core_Phi (core_T m (((k:ℝ)+1)/m) p) := by
  let r : ℝ := ((k:ℝ)+1)/m
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hr : r ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [r]; positivity, by
    apply (div_lt_iff₀ hm).mpr; rw [one_mul]; exact_mod_cast hk⟩
  have ha : (m:ℝ)*r = (k+1:ℕ) := by dsimp [r]; push_cast; field_simp
  have hb : (m:ℝ)*(1-r) = (m-k-1:ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m-k),Nat.cast_sub (by omega : k ≤ m),Nat.cast_one]
    push_cast at ha
    linarith
  let H := fun x => 1-loT m k x
  let G := fun x => core_Phi (core_T m r x)
  let B := Real.sqrt (2*Real.pi) * (r^(k+1)*(1-r)^(m-k-1))
  let c := (m.choose k : ℝ)*(m-k : ℕ)*B/m
  let R := fun x => c*(core_T m r x / core_u r x)
  let w := fun x : ℝ => x^k*(1-x)^(m-k-1)
  let g := fun x => w x * m / (B*(core_T m r x / core_u r x))
  have hB : 0 < B := by
    dsimp [B]; have := hr.1; have := sub_pos.mpr hr.2; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have dh (x : ℝ) := (core_loT_deriv m k (by omega) x).const_sub 1
  have dg {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (he : x ≠ r) : HasDerivAt G (g x) x := by
    apply ((core_Phi_deriv _).comp x (core_T_deriv hm hr hx he)).congr_deriv
    have ee : core_g (core_T m r x) = Real.exp (-(m:ℝ)*core_K r x) := by
      unfold core_g
      rw [core_T_sq hm hr hx]
      congr 1
      ring
    rw [ee, core_exp_kernel hr hx ha hb]
    dsimp [g,w,B,core_u]
    have hn : core_T m r x ≠ 0 := fun h => by
      have h' := core_ratio_pos hm hr hx he; rw [h,zero_div] at h'; exact h'.false
    have ht : Real.sqrt (2*Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [pow_succ x k]
    field_simp [hn,ht,hx.1.ne',hr.1.ne',(sub_pos.mpr hx.2).ne',
      (sub_pos.mpr hr.2).ne',sub_ne_zero.mpr he]
  have hzero : H 0 = 0 := by simp [H,core_loT_zero]
  have hone : H 1 = 1 := by simp [H,core_loT_one m k (by omega)]
  suffices hh : G p ≤ H p by dsimp [G,H,r] at hh; linarith
  apply core_cross (R := R) (g := g) hr hp
  · have ht := (dh 0).continuousAt.continuousWithinAt (s := Ioi 0)
    change Tendsto H _ (𝓝 (H 0)) at ht
    rw [hzero] at ht
    simpa only [G,Function.comp_apply,sub_zero] using ht.sub (core_Phi_bot.comp (core_T_left hm hr.1))
  · have ht := (dh 1).continuousAt.continuousWithinAt (s := Iio 1)
    change Tendsto H _ (𝓝 (H 1)) at ht
    rw [hone] at ht
    simpa only [G,Function.comp_apply,sub_self] using ht.sub (core_Phi_top.comp (core_T_right hm hr.2))
  · intro x hx
    exact (dh x).continuousAt.sub ((core_Phi_deriv _).continuousAt.comp (core_T_cont (r := r) hx))
  · intro x hx he
    apply ((dh x).sub (dg hx he)).congr_deriv
    have hn := (core_ratio_pos hm hr hx he).ne'
    dsimp only [R,g,c,w]
    generalize core_T (m:ℝ) r x / core_u r x = v at hn ⊢
    field_simp [hB.ne',hn,hm.ne']
  · intro x hx he
    dsimp [g,w]
    have := hx.1
    have := sub_pos.mpr hx.2
    have := core_ratio_pos hm hr hx he
    positivity
  · intro x hx y hy hxy he he'
    exact mul_le_mul_of_nonneg_left (core_ratio_anti hm hr hx hy hxy he he') hc

lemma core_upper (m k : ℕ) (hm : 0 < m) :
    U m k ≤ ((k:ℝ)+1)/m + (49/25)/(2*Real.sqrt m) := by
  let r : ℝ := ((k:ℝ)+1)/m
  let q := r + (49/25)/(2*Real.sqrt m)
  change U m k ≤ q
  by_cases hq : 1 ≤ q
  · exact (U_le_one m k).trans hq
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs := Real.sqrt_pos.2 hm'
  have hrq : r < q := by dsimp only [q]; apply lt_add_of_pos_right; positivity
  have hr : r ∈ Ioo (0:ℝ) 1 := ⟨by dsimp [r]; positivity, hrq.trans (lt_of_not_ge hq)⟩
  have hqm : q ∈ Ioo (0:ℝ) 1 := ⟨hr.1.trans hrq,lt_of_not_ge hq⟩
  have hk : k+1 < m := by
    have h := (div_lt_iff₀ hm').mp hr.2
    rw [one_mul] at h
    exact_mod_cast h
  apply U_le_of _ _ ⟨hqm.1.le,hqm.2.le⟩
  have he : 2*(m:ℝ)*(2*(q-r)^2) = (49/25:ℝ)^2 := by
    dsimp only [q]
    rw [add_sub_cancel_left]
    nth_rw 1 [← Real.sq_sqrt hm'.le]
    field_simp [hs.ne']
  have hd := mul_le_mul_of_nonneg_left (core_pinsker hr hqm) (show 0 ≤ 2*(m:ℝ) by positivity)
  rw [he, ← core_T_sq hm' hr hqm] at hd
  have ht : 0 ≤ core_T m r q := by rw [core_T, if_neg hrq.not_gt]; exact Real.sqrt_nonneg _
  have hcut : (49/25:ℝ) ≤ core_T m r q := by nlinarith
  exact (core_compare hk ⟨hrq,hqm.2⟩).trans_lt
    ((sub_le_sub_left (core_Phi_mono hcut) 1).trans_lt core_normal_cut)

lemma core_width_bound (m : ℕ) (hm : 0 < m) :
    W m ≤ 49/(25*Real.sqrt m) + 2/m := by
  apply W_le_of
  intro k hk
  rw [L_eq_one_sub_U m k hk]
  have h := add_le_add (core_upper m k hm) (core_upper m (m-k) hm)
  rw [Nat.cast_sub hk] at h
  calc
    U m k - (1-U m (m-k)) = U m k + U m (m-k) - 1 := by ring
    _ ≤ _ := sub_le_sub_right h 1
    _ = _ := by
      have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hs : Real.sqrt (m:ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.mpr hm)).ne'
      field_simp [hm', hs]
      ring

/-- After squaring, the difference is a polynomial with positive coefficients in n-20. -/
lemma core_threshold (n : ℕ) (hn : 20 ≤ n) :
    let m : ℕ := 4*n^2+n-2
    49/(25*Real.sqrt m) + 2/(m:ℝ) ≤ 1/(n:ℝ) := by
  intro m
  have hn' : (20:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hem : (m:ℝ) = 4*(n:ℝ)^2+n-2 := by
    dsimp only [m]
    rw [Nat.cast_sub (by omega : 2 ≤ 4*n^2+n)]
    push_cast
    ring
  have hm : 0 < (m:ℝ) := by nlinarith [sq_nonneg (n:ℝ)]
  have hs := Real.sqrt_pos.2 hm
  have hs₂ := Real.sq_sqrt hm.le
  let s : ℝ := n-20
  have hsn : 0 ≤ s := sub_nonneg.mpr hn'
  have hpoly : 0 ≤ 625*((m:ℝ)-2*n)^2-2401*(n:ℝ)^2*m := by
    calc
      0 ≤ 2375300 + 3610380*s + 501767*s^2 + 24279*s^3 + 396*s^4 := by positivity
      _ = _ := by rw [hem]; dsimp [s]; ring
  have hpos : 0 ≤ (m:ℝ)-2*n := by nlinarith [mul_nonneg hn₀.le (sub_nonneg.mpr hn')]
  have hsq : (49*n*Real.sqrt m)^2 ≤ (25*((m:ℝ)-2*n))^2 := by
    simp only [mul_pow,hs₂]
    nlinarith
  have hlin : 49*(n:ℝ)*Real.sqrt m ≤ 25*((m:ℝ)-2*n) := by
    nlinarith [show 0 ≤ 49*(n:ℝ)*Real.sqrt m by positivity]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hlin) hs.le,
    show (n:ℝ)*Real.sqrt m^2 = n*m by rw [hs₂]]

theorem core_big (n : ℕ) (hn : 20 ≤ n) : W (4 * n ^ 2 + n - 2) ≤ 1 / (n : ℝ) := by
  exact (core_width_bound _ (by omega)).trans (core_threshold n hn)


end Mod_core

section Mod_finbig



def fb_term (m a b j : ℕ) : ℕ := m.choose j * a ^ j * b ^ (m - j)

lemma fb_term_pos {m k a b : ℕ} (hk : k ≤ m) (ha : 0 < a) (hb : 0 < b) :
    0 < fb_term m a b k := by
  unfold fb_term
  exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hk) (pow_pos ha k)) (pow_pos hb (m - k))

lemma fb_term_step (m a b j : ℕ) (hj : j < m) :
    (j + 1) * b * fb_term m a b (j + 1) = (m - j) * a * fb_term m a b j := by
  unfold fb_term
  have hpow : b ^ (m - j) = b ^ (m - (j + 1)) * b := by
    rw [show m - j = m - (j + 1) + 1 by omega, pow_succ]
  rw [pow_succ, hpow]
  calc (j + 1) * b * (m.choose (j + 1) * (a ^ j * a) * b ^ (m - (j + 1)))
      = (m.choose (j + 1) * (j + 1)) * (a ^ j * a * b ^ (m - (j + 1)) * b) := by ring
    _ = (m.choose j * (m - j)) * (a ^ j * a * b ^ (m - (j + 1)) * b) := by
        rw [Nat.choose_succ_right_eq]
    _ = (m - j) * a * (m.choose j * a ^ j * (b ^ (m - (j + 1)) * b)) := by ring

lemma fb_term_le_succ {m k a b j : ℕ} (hk : k ≤ m) (ha : 0 < a)
    (hmono : k * b ≤ (m - k) * a) (hj : j < k) :
    fb_term m a b j ≤ fb_term m a b (j + 1) := by
  have hjm : j < m := lt_of_lt_of_le hj hk
  have hpos : 0 < (m - j) * a := Nat.mul_pos (by omega) ha
  have hcoef : (j + 1) * b ≤ (m - j) * a := by
    calc (j + 1) * b ≤ k * b := Nat.mul_le_mul_right b (by omega)
      _ ≤ (m - k) * a := hmono
      _ ≤ (m - j) * a := Nat.mul_le_mul_right a (by omega)
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [← fb_term_step m a b j hjm]
  exact Nat.mul_le_mul_right _ hcoef

lemma fb_term_mono {m k a b : ℕ} (hk : k ≤ m) (ha : 0 < a)
    (hmono : k * b ≤ (m - k) * a) {i j : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    fb_term m a b i ≤ fb_term m a b j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (fb_term_le_succ hk ha hmono (by omega))

lemma fb_sum_range_le {m k a b j : ℕ} (hk : k ≤ m) (ha : 0 < a)
    (hmono : k * b ≤ (m - k) * a) (hjk : j ≤ k) :
    ∑ i ∈ Finset.range j, fb_term m a b i ≤ j * fb_term m a b j := by
  calc ∑ i ∈ Finset.range j, fb_term m a b i
      ≤ ∑ _i ∈ Finset.range j, fb_term m a b j := by
        apply Finset.sum_le_sum
        intro i hi
        exact fb_term_mono hk ha hmono (Nat.le_of_lt (Finset.mem_range.mp hi)) hjk
    _ = j * fb_term m a b j := by simp

lemma fb_ceil_div_le (num den : ℕ) (hden : 0 < den) :
    num ≤ den * ((num + den - 1) / den) := by
  have h1 := Nat.div_add_mod (num + den - 1) den
  have h2 := Nat.mod_lt (num + den - 1) hden
  omega

def fb_left (m a b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, j, u, acc => acc + j * u
  | _ + 1, 0, _, acc => acc
  | s + 1, j + 1, u, acc =>
    let den := (m - j) * a
    let u' := ((j + 1) * b * u + den - 1) / den
    fb_left m a b s j u' (acc + u')

lemma fb_left_bound (m k a b B : ℕ) (hk : k ≤ m) (ha : 0 < a) (hmono : k * b ≤ (m - k) * a) :
    ∀ s j u acc : ℕ, j ≤ k → B * fb_term m a b j ≤ u * fb_term m a b k →
      B * ∑ i ∈ Finset.range j, fb_term m a b i + acc * fb_term m a b k ≤
        (fb_left m a b s j u acc) * fb_term m a b k
  | 0, j, u, acc, hjk, hu => by
    simp only [fb_left, add_mul]
    have hsum := fb_sum_range_le hk ha hmono hjk
    have h1 : B * ∑ i ∈ Finset.range j, fb_term m a b i ≤ j * u * fb_term m a b k := by
      calc B * ∑ i ∈ Finset.range j, fb_term m a b i
          ≤ B * (j * fb_term m a b j) := Nat.mul_le_mul_left B hsum
        _ = j * (B * fb_term m a b j) := by ring
        _ ≤ j * (u * fb_term m a b k) := Nat.mul_le_mul_left j hu
        _ = j * u * fb_term m a b k := by ring
    omega
  | s + 1, 0, u, acc, _, _ => by
    simp [fb_left]
  | s + 1, j + 1, u, acc, hjk, hu => by
    simp only [fb_left]
    set den := (m - j) * a
    set u' := ((j + 1) * b * u + den - 1) / den
    have hjm : j < m := by omega
    have hden : 0 < den := Nat.mul_pos (by omega) ha
    have hu' : B * fb_term m a b j ≤ u' * fb_term m a b k := by
      apply Nat.le_of_mul_le_mul_left _ hden
      have hceil := fb_ceil_div_le ((j + 1) * b * u) den hden
      calc den * (B * fb_term m a b j)
          = B * ((m - j) * a * fb_term m a b j) := by ring
        _ = B * ((j + 1) * b * fb_term m a b (j + 1)) := by rw [← fb_term_step m a b j hjm]
        _ = (j + 1) * b * (B * fb_term m a b (j + 1)) := by ring
        _ ≤ (j + 1) * b * (u * fb_term m a b k) := Nat.mul_le_mul_left _ hu
        _ = ((j + 1) * b * u) * fb_term m a b k := by ring
        _ ≤ (den * u') * fb_term m a b k := Nat.mul_le_mul_right _ hceil
        _ = den * (u' * fb_term m a b k) := by ring
    have ih := fb_left_bound m k a b B hk ha hmono s j u' (acc + u') (by omega) hu'
    rw [Finset.sum_range_succ, mul_add]
    have hlin : (acc + u') * fb_term m a b k = acc * fb_term m a b k + u' * fb_term m a b k :=
      add_mul acc u' _
    omega

def fb_right (a b target : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, acc => Nat.ble (target + 1) acc
  | _ + 1, 0, _, _, acc => Nat.ble (target + 1) acc
  | s + 1, r + 1, j, v, acc =>
    match Nat.ble (target + 1) acc with
    | true => true
    | false =>
      let v' := ((r + 1) * a * v) / ((j + 1) * b)
      fb_right a b target s r (j + 1) v' (acc + v')

lemma fb_right_bound (m k a b B target : ℕ) (hb : 0 < b) :
    ∀ s r j v acc : ℕ, j + r = m → v * fb_term m a b k ≤ B * fb_term m a b j →
      fb_right a b target s r j v acc = true →
      (target + 1) * fb_term m a b k ≤
        acc * fb_term m a b k + B * ∑ i ∈ Finset.Ico (j + 1) (m + 1), fb_term m a b i
  | 0, r, j, v, acc, _, _, h => by
    simp only [fb_right] at h
    have hle : target + 1 ≤ acc := Nat.ble_eq.mp h
    exact le_trans (Nat.mul_le_mul_right _ hle) (Nat.le_add_right _ _)
  | s + 1, 0, j, v, acc, _, _, h => by
    simp only [fb_right] at h
    have hle : target + 1 ≤ acc := Nat.ble_eq.mp h
    exact le_trans (Nat.mul_le_mul_right _ hle) (Nat.le_add_right _ _)
  | s + 1, r + 1, j, v, acc, hjr, hv, h => by
    simp only [fb_right] at h
    cases hble : Nat.ble (target + 1) acc
    · rw [hble] at h
      set v' := ((r + 1) * a * v) / ((j + 1) * b)
      have hjm : j < m := by omega
      have hrm : r + 1 = m - j := by omega
      have hden : 0 < (j + 1) * b := Nat.mul_pos (by omega) hb
      have hv' : v' * fb_term m a b k ≤ B * fb_term m a b (j + 1) := by
        apply Nat.le_of_mul_le_mul_left _ hden
        have hfl : ((j + 1) * b) * v' ≤ (r + 1) * a * v := Nat.mul_div_le _ _
        calc ((j + 1) * b) * (v' * fb_term m a b k)
            = (((j + 1) * b) * v') * fb_term m a b k := by ring
          _ ≤ ((r + 1) * a * v) * fb_term m a b k := Nat.mul_le_mul_right _ hfl
          _ = (m - j) * a * (v * fb_term m a b k) := by rw [hrm]; ring
          _ ≤ (m - j) * a * (B * fb_term m a b j) := Nat.mul_le_mul_left _ hv
          _ = B * ((m - j) * a * fb_term m a b j) := by ring
          _ = B * ((j + 1) * b * fb_term m a b (j + 1)) := by rw [← fb_term_step m a b j hjm]
          _ = ((j + 1) * b) * (B * fb_term m a b (j + 1)) := by ring
      have ih := fb_right_bound m k a b B target hb s r (j + 1) v' (acc + v') (by omega) hv' h
      have hico : Finset.Ico (j + 1) (m + 1) = insert (j + 1) (Finset.Ico (j + 1 + 1) (m + 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.sum_insert (by simp), mul_add]
      have hlin : (acc + v') * fb_term m a b k = acc * fb_term m a b k + v' * fb_term m a b k :=
        add_mul acc v' _
      omega
    · have hle : target + 1 ≤ acc := Nat.ble_eq.mp hble
      exact le_trans (Nat.mul_le_mul_right _ hle) (Nat.le_add_right _ _)

def fb_check_one (m k a b : ℕ) : Bool :=
  match Nat.ble 1 a, Nat.ble 1 b, Nat.ble (k * b) ((m - k) * a) with
  | true, true, true =>
    let lhs := fb_left m a b 48 k 1048576 1048576
    fb_right a b (39 * lhs) 80 (m - k) k 1048576 0
  | _, _, _ => false

theorem fb_check_one_sound (m k a b : ℕ) (hk : k ≤ m) (h : fb_check_one m k a b = true) :
    40 * ∑ j ∈ Finset.range (k + 1), m.choose j * a ^ j * b ^ (m - j) < (a + b) ^ m := by
  unfold fb_check_one at h
  cases ha_b : Nat.ble 1 a <;> rw [ha_b] at h
  · contradiction
  cases hb_b : Nat.ble 1 b <;> rw [hb_b] at h
  · contradiction
  cases hm_b : Nat.ble (k * b) ((m - k) * a) <;> rw [hm_b] at h
  · contradiction
  dsimp at h
  have ha : 0 < a := Nat.ble_eq.mp ha_b
  have hb : 0 < b := Nat.ble_eq.mp hb_b
  have hmono : k * b ≤ (m - k) * a := Nat.ble_eq.mp hm_b
  set B := (1048576 : ℕ)
  have hB : 0 < B := by decide
  set lhs := fb_left m a b 48 k B B
  have htk : 0 < fb_term m a b k := fb_term_pos hk ha hb
  have hlhs : B * ∑ i ∈ Finset.range (k + 1), fb_term m a b i ≤ lhs * fb_term m a b k := by
    have h0 := fb_left_bound m k a b B hk ha hmono 48 k B B le_rfl le_rfl
    rw [Finset.sum_range_succ, mul_add]
    exact h0
  have hrhs : (39 * lhs + 1) * fb_term m a b k ≤
      B * ∑ i ∈ Finset.Ico (k + 1) (m + 1), fb_term m a b i := by
    have h0 := fb_right_bound m k a b B (39 * lhs) hb 80 (m - k) k B 0 (by omega) le_rfl h
    simpa using h0
  have htot : ∑ i ∈ Finset.range (k + 1), fb_term m a b i +
      ∑ i ∈ Finset.Ico (k + 1) (m + 1), fb_term m a b i = (a + b) ^ m := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega), add_pow]
    apply Finset.sum_congr rfl
    intro j _
    unfold fb_term
    simp only [Nat.cast_id]
    ring
  have hstrict : B * (40 * ∑ i ∈ Finset.range (k + 1), fb_term m a b i) < B * (a + b) ^ m := by
    rw [← htot, mul_add]
    have h1 : 39 * (B * ∑ i ∈ Finset.range (k + 1), fb_term m a b i) ≤ 39 * (lhs * fb_term m a b k) :=
      Nat.mul_le_mul_left 39 hlhs
    have h2 : (39 * lhs + 1) * fb_term m a b k = 39 * (lhs * fb_term m a b k) + fb_term m a b k := by
      ring
    have h3 : B * (40 * ∑ i ∈ Finset.range (k + 1), fb_term m a b i) =
        B * ∑ i ∈ Finset.range (k + 1), fb_term m a b i +
        39 * (B * ∑ i ∈ Finset.range (k + 1), fb_term m a b i) := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left hstrict

def fb_check_k (n m d k : ℕ) : Bool :=
  let a := (2 * k + 3) * n + (m + 3)
  match Nat.ble d a with
  | true => true
  | false => fb_check_one m k a (d - a)

def fb_check_all (n m d : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    match fb_check_k n m d k with
    | true => fb_check_all n m d k
    | false => false

def fb_check_n (n : ℕ) : Bool :=
  let m := 4 * n ^ 2 + n - 2
  let d := 2 * n * (m + 3)
  fb_check_all n m d (m + 1)

lemma fb_check_all_sound (n m d : ℕ) :
    ∀ c k : ℕ, fb_check_all n m d c = true → k < c → fb_check_k n m d k = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | c + 1, k, h, hk => by
    simp only [fb_check_all] at h
    cases hck : fb_check_k n m d c <;> rw [hck] at h
    · contradiction
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · exact hck
    · exact fb_check_all_sound n m d c k h hlt

lemma fb_U_le_of_check_k (n m k : ℕ) (hn : 1 ≤ n) (hk : k ≤ m)
    (h : fb_check_k n m (2 * n * (m + 3)) k = true) :
    U m k ≤ (((2 * k + 3) * n + (m + 3) : ℕ) : ℝ) / ((2 * n * (m + 3) : ℕ) : ℝ) := by
  set d := 2 * n * (m + 3)
  set a := (2 * k + 3) * n + (m + 3)
  have hd_pos : 0 < d := by
    have : 0 < n := by omega
    have : 0 < m + 3 := by omega
    positivity
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  unfold fb_check_k at h
  change (match Nat.ble d a with | true => true | false => fb_check_one m k a (d - a)) = true at h
  cases hda : Nat.ble d a <;> rw [hda] at h
  · have hlt : a < d := by
      by_contra hge
      have hle : d ≤ a := by omega
      have htrue : Nat.ble d a = true := Nat.ble_eq.mpr hle
      rw [hda] at htrue
      contradiction
    set b := d - a
    have hab_eq : a + b = d := by omega
    have hab_pos : 0 < a + b := by omega
    have hsum := fb_check_one_sound m k a b hk h
    have hlo := loT_lt_of_nat m k a b hab_pos hsum
    have hq := ratIcc a b hab_pos
    have hu := U_le_of m k hq hlo
    have hcast : (a : ℝ) + (b : ℝ) = (d : ℝ) := by exact_mod_cast hab_eq
    rwa [hcast] at hu
  · have hle : d ≤ a := Nat.ble_eq.mp hda
    have hle_real : (d : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hle
    have hone : (1 : ℝ) ≤ (a : ℝ) / (d : ℝ) := (one_le_div hd_real).mpr hle_real
    exact le_trans (U_le_one m k) hone

lemma fb_W_le_of_check_n (n : ℕ) (hn : 1 ≤ n) (h : fb_check_n n = true) :
    W (4 * n ^ 2 + n - 2) ≤ 1 / (n : ℝ) := by
  set m := 4 * n ^ 2 + n - 2
  set d := 2 * n * (m + 3)
  apply W_le_of
  intro k hk
  have hmk : m - k ≤ m := Nat.sub_le m k
  have hck1 : fb_check_k n m d k = true :=
    fb_check_all_sound n m d (m + 1) k h (by omega)
  have hck2 : fb_check_k n m d (m - k) = true :=
    fb_check_all_sound n m d (m + 1) (m - k) h (by omega)
  have hu1 := fb_U_le_of_check_k n m k hn hk hck1
  have hu2 := fb_U_le_of_check_k n m (m - k) hn hmk hck2
  have hrefl := L_eq_one_sub_U m k hk
  set a1 := (2 * k + 3) * n + (m + 3)
  set a2 := (2 * (m - k) + 3) * n + (m + 3)
  have hk_sum : (2 * k + 3) + (2 * (m - k) + 3) = 2 * (m + 3) := by omega
  have hnum_nat : a1 + a2 = d + 2 * (m + 3) := by
    calc a1 + a2
        = ((2 * k + 3) + (2 * (m - k) + 3)) * n + 2 * (m + 3) := by dsimp [a1, a2]; ring
      _ = 2 * (m + 3) * n + 2 * (m + 3) := by rw [hk_sum]
      _ = d + 2 * (m + 3) := by dsimp [d]; ring
  have hnum_real : (a1 : ℝ) + (a2 : ℝ) = (d : ℝ) + 2 * ((m + 3 : ℕ) : ℝ) := by
    exact_mod_cast hnum_nat
  have hd_real_eq : (d : ℝ) = 2 * (n : ℝ) * ((m + 3 : ℕ) : ℝ) := by
    dsimp [d]
    push_cast
    ring
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    linarith
  have hm3_ne : ((m + 3 : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + 3 by omega)
    linarith
  have hident : (a1 : ℝ) / (d : ℝ) + (a2 : ℝ) / (d : ℝ) - 1 = 1 / (n : ℝ) := by
    rw [← add_div, hnum_real, hd_real_eq]
    field_simp
    ring
  linarith

lemma fb_cert_6  : fb_check_n 6  = true := by decide +kernel
lemma fb_cert_7  : fb_check_n 7  = true := by decide +kernel
lemma fb_cert_8  : fb_check_n 8  = true := by decide +kernel
lemma fb_cert_9  : fb_check_n 9  = true := by decide +kernel
lemma fb_cert_10 : fb_check_n 10 = true := by decide +kernel
lemma fb_cert_11 : fb_check_n 11 = true := by decide +kernel
lemma fb_cert_12 : fb_check_n 12 = true := by decide +kernel
lemma fb_cert_13 : fb_check_n 13 = true := by decide +kernel
lemma fb_cert_14 : fb_check_n 14 = true := by decide +kernel
lemma fb_cert_15 : fb_check_n 15 = true := by decide +kernel
lemma fb_cert_16 : fb_check_n 16 = true := by decide +kernel
lemma fb_cert_17 : fb_check_n 17 = true := by decide +kernel
lemma fb_cert_18 : fb_check_n 18 = true := by decide +kernel
lemma fb_cert_19 : fb_check_n 19 = true := by decide +kernel

theorem fin_big (n : ℕ) (h6 : 6 ≤ n) (h19 : n ≤ 19) :
    W (4 * n ^ 2 + n - 2) ≤ 1 / (n : ℝ) := by
  apply fb_W_le_of_check_n n (by omega)
  interval_cases n
  · exact fb_cert_6
  · exact fb_cert_7
  · exact fb_cert_8
  · exact fb_cert_9
  · exact fb_cert_10
  · exact fb_cert_11
  · exact fb_cert_12
  · exact fb_cert_13
  · exact fb_cert_14
  · exact fb_cert_15
  · exact fb_cert_16
  · exact fb_cert_17
  · exact fb_cert_18
  · exact fb_cert_19


end Mod_finbig

section Mod_finsmall



lemma fs_choose_step (m j : ℕ) : m.choose j * (m - j) / (j + 1) = m.choose (j + 1) := by
  rw [← Nat.choose_succ_right_eq]
  exact Nat.mul_div_cancel _ (Nat.succ_pos j)

def fs_chooseGo (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | r + 1, j, c => fs_chooseGo m r (j + 1) (c * (m - j) / (j + 1))

def fs_choose (m k : ℕ) : ℕ := fs_chooseGo m k 0 1

lemma fs_chooseGo_eq (m : ℕ) : ∀ r j : ℕ, fs_chooseGo m r j (m.choose j) = m.choose (j + r)
  | 0, j => by simp [fs_chooseGo]
  | r + 1, j => by
    simp only [fs_chooseGo, fs_choose_step]
    rw [fs_chooseGo_eq m r (j + 1)]
    ac_rfl

lemma fs_choose_eq (m k : ℕ) : fs_choose m k = m.choose k := by
  simpa [fs_choose] using fs_chooseGo_eq m k 0

def fs_sumGo (m a b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, j, c, acc => acc + c * a ^ j * b ^ (m - j)
  | r + 1, j, c, acc =>
    fs_sumGo m a b r (j + 1) (c * (m - j) / (j + 1)) (acc + c * a ^ j * b ^ (m - j))

lemma fs_sumGo_eq (m a b : ℕ) : ∀ r j acc : ℕ,
    fs_sumGo m a b r j (m.choose j) acc =
      acc + ∑ i ∈ Finset.Icc j (j + r), m.choose i * a ^ i * b ^ (m - i)
  | 0, j, acc => by simp [fs_sumGo]
  | r + 1, j, acc => by
    simp only [fs_sumGo, fs_choose_step]
    rw [fs_sumGo_eq m a b r (j + 1)]
    have hIcc : Finset.Icc j (j + (r + 1)) = insert j (Finset.Icc (j + 1) (j + 1 + r)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : j ∉ Finset.Icc (j + 1) (j + 1 + r) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hmem]
    omega

def fs_loSum (m k a b : ℕ) : ℕ := fs_sumGo m a b k 0 1 0

def fs_upSum (m k a b : ℕ) : ℕ := fs_sumGo m a b (m - k) k (fs_choose m k) 0

lemma fs_loSum_eq (m k a b : ℕ) :
    fs_loSum m k a b = ∑ i ∈ Finset.range (k + 1), m.choose i * a ^ i * b ^ (m - i) := by
  have h := fs_sumGo_eq m a b k 0 0
  simp only [Nat.choose_zero_right, zero_add] at h
  have hRange : Finset.Icc 0 k = Finset.range (k + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [fs_loSum, h, hRange]

lemma fs_upSum_eq (m k a b : ℕ) (hk : k ≤ m) :
    fs_upSum m k a b = ∑ i ∈ Finset.Icc k m, m.choose i * a ^ i * b ^ (m - i) := by
  rw [fs_upSum, fs_choose_eq]
  have h := fs_sumGo_eq m a b (m - k) k 0
  rw [zero_add, Nat.add_sub_of_le hk] at h
  exact h

def fs_allLe (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | M + 1 => f (M + 1) && fs_allLe f M

lemma fs_allLe_true (f : ℕ → Bool) : ∀ M : ℕ, fs_allLe f M = true → ∀ k ≤ M, f k = true
  | 0, h, k, hk => by
    obtain rfl : k = 0 := by omega
    exact h
  | M + 1, h, k, hk => by
    simp only [fs_allLe, Bool.and_eq_true] at h
    rcases Nat.of_le_succ hk with hk' | rfl
    · exact fs_allLe_true f M h.2 k hk'
    · exact h.1

def fs_checkUpperK (n X k : ℕ) : Bool :=
  let D := 2 * n * (X + 3)
  let a := (2 * k + 3) * n + (X + 3)
  Nat.ble D a ||
    (Nat.ble 1 D && Nat.ble (a + 1) D &&
      Nat.ble (40 * fs_loSum X k a (D - a) + 1) (D ^ X))

def fs_checkUpperN (n : ℕ) : Bool :=
  let X := 4 * n ^ 2 + n - 1
  fs_allLe (fs_checkUpperK n X) X

lemma fs_upperK_sound (n X k : ℕ) (hn : 0 < n) (h : fs_checkUpperK n X k = true) :
    U X k ≤ (((2 * k + 3) * n + (X + 3) : ℕ) : ℝ) / ((2 * n * (X + 3) : ℕ) : ℝ) := by
  let D := 2 * n * (X + 3)
  let a := (2 * k + 3) * n + (X + 3)
  change U X k ≤ (a : ℝ) / (D : ℝ)
  simp only [fs_checkUpperK, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with hge | ⟨⟨hD1, haD⟩, hsum⟩
  · have hDpos : (0 : ℝ) < (D : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) hn) (Nat.succ_pos _))
    have ha_ge : (D : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hge
    have h1 : (1 : ℝ) ≤ (a : ℝ) / (D : ℝ) := by
      rw [← div_self hDpos.ne']
      exact div_le_div_of_nonneg_right ha_ge hDpos.le
    exact (U_le_one X k).trans h1
  · change 1 ≤ D at hD1
    change a + 1 ≤ D at haD
    let b := D - a
    have hab_eq : a + b = D := by omega
    have hab_pos : 0 < a + b := by omega
    have hlt_nat :
        40 * ∑ j ∈ Finset.range (k + 1), X.choose j * a ^ j * b ^ (X - j) < (a + b) ^ X := by
      rw [← fs_loSum_eq, hab_eq]
      change 40 * fs_loSum X k a b + 1 ≤ D ^ X at hsum
      omega
    have hlo : loT X k ((a : ℝ) / ((a : ℝ) + (b : ℝ))) < 1 / 40 :=
      loT_lt_of_nat X k a b hab_pos hlt_nat
    have hU : U X k ≤ (a : ℝ) / ((a : ℝ) + (b : ℝ)) :=
      U_le_of X k (ratIcc a b hab_pos) hlo
    have hab_cast : (a : ℝ) + (b : ℝ) = (D : ℝ) := by exact_mod_cast hab_eq
    simpa only [hab_cast] using hU

lemma fs_upper_of_check (n : ℕ) (hn : 0 < n) (h : fs_checkUpperN n = true) :
    W (4 * n ^ 2 + n - 1) ≤ 1 / (n : ℝ) := by
  set X := 4 * n ^ 2 + n - 1
  apply W_le_of X
  intro k hk
  have hall := fs_allLe_true (fs_checkUpperK n X) X h
  have hk1 := fs_upperK_sound n X k hn (hall k hk)
  have hk2 := fs_upperK_sound n X (X - k) hn (hall (X - k) (Nat.sub_le X k))
  rw [L_eq_one_sub_U X k hk]
  have hsum_nat : ((2 * k + 3) * n + (X + 3)) + ((2 * (X - k) + 3) * n + (X + 3)) =
      2 * n * (X + 3) + 2 * (X + 3) := by
    have hkX : k + (X - k) = X := Nat.add_sub_of_le hk
    calc ((2 * k + 3) * n + (X + 3)) + ((2 * (X - k) + 3) * n + (X + 3))
        = (2 * (k + (X - k)) + 6) * n + 2 * (X + 3) := by ring
      _ = (2 * X + 6) * n + 2 * (X + 3) := by rw [hkX]
      _ = 2 * n * (X + 3) + 2 * (X + 3) := by ring
  have hsum_real :
      (((2 * k + 3) * n + (X + 3) : ℕ) : ℝ) / ((2 * n * (X + 3) : ℕ) : ℝ) +
      (((2 * (X - k) + 3) * n + (X + 3) : ℕ) : ℝ) / ((2 * n * (X + 3) : ℕ) : ℝ) - 1 =
      1 / (n : ℝ) := by
    rw [← add_div, ← Nat.cast_add, hsum_nat]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hX3 : ((X : ℝ) + 3) ≠ 0 := by exact_mod_cast (show X + 3 ≠ 0 by omega)
    push_cast
    field_simp
    ring
  linarith

def fs_checkLowerM (n m : ℕ) : Bool :=
  let k := m / 2
  let R := 1000
  let D := 2 * R * n * (m + 3)
  let mid := R * n * (2 * k + 3)
  let step := (R + 1) * (m + 3)
  let a1 := mid + step
  let a2 := mid - step
  Nat.ble k m &&
    Nat.ble (step + 1) mid &&
    Nat.ble (a1 + 1) D &&
    Nat.ble (D ^ m) (40 * fs_loSum m k a1 (D - a1)) &&
    Nat.ble (D ^ m) (40 * fs_upSum m k a2 (D - a2))

def fs_checkLowerN (n : ℕ) : Bool :=
  let X := 4 * n ^ 2 + n - 1
  fs_allLe (fun i => fs_checkLowerM n (i + 1)) (X - 2)

lemma fs_lower_of_check (n m : ℕ) (hn : 0 < n) (h : fs_checkLowerM n m = true) :
    1 / (n : ℝ) < W m := by
  let k := m / 2
  let R := 1000
  let D := 2 * R * n * (m + 3)
  let mid := R * n * (2 * k + 3)
  let step := (R + 1) * (m + 3)
  let a1 := mid + step
  let a2 := mid - step
  simp only [fs_checkLowerM, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨hk, hstep⟩, ha1D⟩, hlo⟩, hup⟩
  change k ≤ m at hk
  change step + 1 ≤ mid at hstep
  change a1 + 1 ≤ D at ha1D
  let b1 := D - a1
  let b2 := D - a2
  have hab1_eq : a1 + b1 = D := by omega
  have hab1_pos : 0 < a1 + b1 := by omega
  have hab2_eq : a2 + b2 = D := by omega
  have hab2_pos : 0 < a2 + b2 := by omega
  have ha_diff : a1 = a2 + 2 * step := by omega
  have hlo_nat :
      (a1 + b1) ^ m ≤ 40 * ∑ j ∈ Finset.range (k + 1), m.choose j * a1 ^ j * b1 ^ (m - j) := by
    rw [← fs_loSum_eq, hab1_eq]
    exact hlo
  have hup_nat :
      (a2 + b2) ^ m ≤ 40 * ∑ j ∈ Finset.Icc k m, m.choose j * a2 ^ j * b2 ^ (m - j) := by
    rw [← fs_upSum_eq m k a2 b2 hk, hab2_eq]
    exact hup
  have hw := lt_width_of m k hk (ratIcc a1 b1 hab1_pos) (ratIcc a2 b2 hab2_pos)
    (le_loT_of_nat m k a1 b1 hab1_pos hlo_nat)
    (le_upT_of_nat m k a2 b2 hab2_pos hup_nat)
  have hab1_cast : (a1 : ℝ) + (b1 : ℝ) = (D : ℝ) := by exact_mod_cast hab1_eq
  have hab2_cast : (a2 : ℝ) + (b2 : ℝ) = (D : ℝ) := by exact_mod_cast hab2_eq
  have hdiff_cast : (a1 : ℝ) - (a2 : ℝ) = 2 * (step : ℝ) := by
    have h1 : (a1 : ℝ) = (a2 : ℝ) + 2 * (step : ℝ) := by exact_mod_cast ha_diff
    linarith
  have hp_eq : (a1 : ℝ) / ((a1 : ℝ) + (b1 : ℝ)) - (a2 : ℝ) / ((a2 : ℝ) + (b2 : ℝ)) =
      1001 / (1000 * (n : ℝ)) := by
    rw [hab1_cast, hab2_cast, ← sub_div, hdiff_cast]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm3 : ((m : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
    dsimp only [D, step, R]
    push_cast
    field_simp
    ring
  have hgt : 1 / (n : ℝ) < 1001 / (1000 * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsub : 1001 / (1000 * (n : ℝ)) - 1 / (n : ℝ) = 1 / (1000 * (n : ℝ)) := by
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
      ring
    have hpos : (0 : ℝ) < 1 / (1000 * (n : ℝ)) := one_div_pos.mpr (mul_pos (by norm_num) hn_pos)
    linarith
  exact lt_W_of m k hk (by linarith)

lemma fs_lowerN_sound (n : ℕ) (hn : 2 ≤ n) (h : fs_checkLowerN n = true) :
    ∀ m : ℕ, 1 ≤ m → m < 4 * n ^ 2 + n - 1 → 1 / (n : ℝ) < W m := by
  unfold fs_checkLowerN at h
  set X := 4 * n ^ 2 + n - 1
  intro m hm1 hmX
  have hall := fs_allLe_true (fun i => fs_checkLowerM n (i + 1)) (X - 2) h
  have hi : m - 1 ≤ X - 2 := by omega
  have hm_chk := hall (m - 1) hi
  rw [Nat.sub_add_cancel hm1] at hm_chk
  exact fs_lower_of_check n m (by omega) hm_chk

def fs_checkN (n : ℕ) : Bool :=
  fs_checkUpperN n && fs_checkLowerN n

lemma fs_soundN (n : ℕ) (hn : 2 ≤ n) (h : fs_checkN n = true) :
    W (4 * n ^ 2 + n - 1) ≤ 1 / (n : ℝ) ∧
      ∀ m : ℕ, 1 ≤ m → m < 4 * n ^ 2 + n - 1 → 1 / (n : ℝ) < W m := by
  simp only [fs_checkN, Bool.and_eq_true] at h
  exact ⟨fs_upper_of_check n (by omega) h.1, fs_lowerN_sound n hn h.2⟩

lemma fs_cert_n2 : fs_checkN 2 = true := by decide +kernel
lemma fs_cert_n3 : fs_checkN 3 = true := by decide +kernel
lemma fs_cert_n4 : fs_checkN 4 = true := by decide +kernel
lemma fs_cert_n5 : fs_checkN 5 = true := by decide +kernel

theorem fin_small (n : ℕ) (h2 : 2 ≤ n) (h5 : n ≤ 5) :
    W (4 * n ^ 2 + n - 1) ≤ 1 / (n : ℝ) ∧ ∀ m : ℕ, 1 ≤ m → m < 4 * n ^ 2 + n - 1 → 1 / (n : ℝ) < W m := by
  interval_cases n
  · exact fs_soundN 2 h2 fs_cert_n2
  · exact fs_soundN 3 h2 fs_cert_n3
  · exact fs_soundN 4 h2 fs_cert_n4
  · exact fs_soundN 5 h2 fs_cert_n5


end Mod_finsmall

end A389110

theorem OMA.solution : type_of% @OMA.S_oeis_a389110.main := by
  apply A389110.main_of
  · intro n hn
    by_cases h : n ≤ 19
    · exact A389110.fin_big n hn h
    · exact A389110.core_big n (by omega)
  · intro n h2 h5
    exact A389110.fin_small n h2 h5
