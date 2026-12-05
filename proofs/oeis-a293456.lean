import OMAStatements.S_oeis_a293456

-- Problem: OEIS A293456, G.f. A(x) with A(9x - 8A(x)) = x - 49x^2: Kotesovec's conjectured asymptotic
-- Upstream: statements/oeis-a293456.lean (declaration OMA.S_oeis_a293456.main)
-- Credit: @tmarkovich

/-!
Proof of `a(n) ~ (-1)^n c (56/log 8)^n n! / n^(6/8 + 5 log 8/7)` (with a constant `c > 0`) for OEIS A293456.
The asymptotic was conjectured numerically by Vaclav Kotesovec (OEIS, Oct 2017). The argument below was found and
formalized by an AI agent (Claude Code) working for @tmarkovich; it is elementary (no Borel-plane analysis). It is an
adaptation of our proof of the sibling case A292814 (`k = 4`), with a sharper crude bound.

* With `f = 9x - 8A` the equation is `f(f(x)) = 9 f(x) - 8x + 392x^2`. Put `f(x) = -phi(-56x)/56`. Then `phi = x + x^2 + ...`
  has positive coefficients and `7 phi_n = sum_{2 <= k < n} phi_k [x^n] phi^k` for `n >= 3`.
* Crude bound `phi_n <= u_n = (n-1)! (4/5)^(n-2)` for `n >= 2`, `u_1 = 1`: for `U = sum u_m x^m` the equation
  `(4/5) x^2 U' = U - x - x^2/5` gives a recurrence for `[x^n] U^k`, from which `sum_{2 <= k < n} u_k [x^n] U^k <= 7 u_n`.
* Write `sigma_n = prod_{3 <= i <= n} (i - alpha) / L^n` with `L = log 8`, `alpha = 3/4 + 5L/7`, and `g_n = phi_n / sigma_n`.
  Expanding `phi^k` around `x + x^2 + 2x^3/7` for `k >= n/2`, isolating the largest entry for `k < n/2`, and using the Chernoff
  bound `[x^n] phi^k <= x^(-n) (sum_{m <= N} phi_m x^m)^k` at `x = 25/(8N)`, one gets
  `g_n = sum_j W(n,j) g_(n-j) + O(n^(-2)) max_{m<n} g_m` with `W >= 0`, `W(n,j) = O(2^(-j))`, `W(n,1) >= 1/8`.
  The choice of `L` and `alpha` is exactly what makes `sum_j W(n,j) = 1 + O(n^(-2))`.
* Such a perturbed renewal recurrence forces `g_n` to converge to a positive limit.
-/

section SecR
open Filter Topology Finset

namespace OMA.A293456.REN

/-- tail of a geometric bound -/
lemma geo_tail (K : ℝ) (hK : 0 ≤ K) (i n : ℕ) :
    ∑ j ∈ Finset.Ioc i n, K / 2 ^ j ≤ K / 2 ^ i := by
  have h : ∀ n, i ≤ n → ∑ j ∈ Finset.Ioc i n, K / 2 ^ j ≤ K / 2 ^ i - K / 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have : K / 2 ^ (m+1) = K / 2 ^ m / 2 := by rw [pow_succ]; field_simp
      linarith
  rcases le_total i n with hn | hn
  · have := h n hn
    have h2 : 0 ≤ K / 2 ^ n := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega)]; simp; positivity

lemma sq_tail (C : ℝ) (hC : 0 ≤ C) (a n : ℕ) (ha : 2 ≤ a) :
    ∑ m ∈ Finset.Icc a n, C / (m:ℝ) ^ 2 ≤ C / ((a:ℝ) - 1) := by
  have h : ∀ n, a ≤ n + 1 → ∑ m ∈ Finset.Icc a n, C / (m:ℝ) ^ 2 ≤ C / ((a:ℝ) - 1) - C / n := by
    intro n hn
    have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have hb : 1 ≤ b := by omega
    have : b ≤ n := by omega
    induction n, this using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have := ih (by omega)
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast hb.trans hm
      have : C / ((m+1:ℕ):ℝ)^2 ≤ C / m - C / ((m+1:ℕ):ℝ) := by
        push_cast
        have : C / (m:ℝ) - C / (m+1) = C / (m * (m+1)) := by field_simp; ring
        rw [this]
        apply div_le_div_of_nonneg_left hC (by positivity)
        nlinarith
      linarith
  rcases le_total a (n+1) with hn | hn
  · have := h n hn
    have : 0 ≤ C / (n:ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty (by omega)]
    have : (2:ℝ) ≤ a := by exact_mod_cast ha
    simp; apply div_nonneg hC; linarith

structure Ren (g : ℕ → ℝ) (W : ℕ → ℕ → ℝ) (C K c : ℝ) (n0 : ℕ) : Prop where
  hC : 0 ≤ C
  hK : 0 ≤ K
  hc : 0 < c
  hn0 : 2 ≤ n0
  hg : ∀ n, 1 ≤ n → 0 < g n
  hW0 : ∀ n j, 0 ≤ W n j
  hWw : ∀ n j, n0 ≤ n → W n j ≤ K / 2 ^ j
  hs : ∀ n, n0 ≤ n → |∑ j ∈ Finset.Icc 1 (n-1), W n j - 1| ≤ C / (n:ℝ)^2
  hlo : ∀ n, n0 ≤ n → ∑ j ∈ Finset.Icc 1 (n-1), W n j * g (n-j) ≤ g n
  hup : ∀ n, n0 ≤ n → ∀ M, (∀ m, 1 ≤ m → m < n → g m ≤ M) →
    g n ≤ ∑ j ∈ Finset.Icc 1 (n-1), W n j * g (n-j) + C / (n:ℝ)^2 * M
  hW1 : ∀ n, n0 ≤ n → c ≤ W n 1

variable {g : ℕ → ℝ} {W : ℕ → ℕ → ℝ} {C K c : ℝ} {n0 : ℕ}

lemma window (h : Ren g W C K c n0) (n1 J : ℕ) (hn1 : n0 ≤ n1) (hJ : J < n1) (a : ℝ) (ha : 0 ≤ a)
    (hw : ∀ m, n1 - J ≤ m → m < n1 → a ≤ g m) :
    ∀ n, n1 - J ≤ n → a * (1 - ∑ m ∈ Finset.Icc n1 n, (C / (m:ℝ)^2 + K / 2 ^ (J + m - n1))) ≤ g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases lt_or_ge n n1 with hlt | hge
  · rw [Finset.Icc_eq_empty (by omega)]; simp; exact hw n hn hlt
  set y : ℕ → ℝ := fun n => 1 - ∑ m ∈ Finset.Icc n1 n, (C / (m:ℝ)^2 + K / 2 ^ (J + m - n1)) with hy
  have hnn : ∀ m : ℕ, 0 ≤ C / (m:ℝ)^2 + K / 2 ^ (J + m - n1) := fun m => by
    have := h.hC; have := h.hK; positivity
  have hmono : ∀ p q, p ≤ q → y q ≤ y p := by
    intro p q hpq
    simp only [hy]
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => C / (m:ℝ)^2 + K / 2 ^ (J + m - n1))
      (Finset.Icc_subset_Icc_right (a := n1) hpq) (fun i _ _ => hnn i)
    linarith
  have hstep : y n = y (n-1) - (C / (n:ℝ)^2 + K / 2 ^ (J + n - n1)) := by
    simp only [hy]
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n-1, by have := h.hn0; omega⟩
    rw [Finset.sum_Icc_succ_top (by omega)]
    simp only [Nat.add_sub_cancel]; ring
  have hy1 : y (n-1) ≤ 1 := by
    simp only [hy]
    have := Finset.sum_nonneg (s := Finset.Icc n1 (n-1)) (f := fun m : ℕ => C / (m:ℝ)^2 + K / 2 ^ (J + m - n1)) (fun i _ => hnn i)
    linarith
  change a * y n ≤ g n
  rcases lt_or_ge (y n) 0 with hneg | hpos
  · have := h.hg n (by have := h.hn0; omega)
    nlinarith
  have hy0 : 0 ≤ y (n-1) := by have := hnn n; linarith
  have hlo := h.hlo n (by omega)
  set i := J + n - n1 with hi
  have hi1 : i ≤ n - 1 := by omega
  have e1 : ∑ j ∈ Finset.Icc 1 i, W n j * (a * y (n-1)) ≤ ∑ j ∈ Finset.Icc 1 (n-1), W n j * g (n-j) := by
    calc _ ≤ ∑ j ∈ Finset.Icc 1 i, W n j * g (n-j) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_Icc] at hj
            apply mul_le_mul_of_nonneg_left _ (h.hW0 n j)
            refine le_trans ?_ (ih (n-j) (by omega) (by omega))
            exact mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) ha
      _ ≤ _ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hi1)
            intro j hj _
            rw [Finset.mem_Icc] at hj
            exact mul_nonneg (h.hW0 n j) (h.hg _ (by omega)).le
  have e2 : 1 - C / (n:ℝ)^2 - K / 2 ^ i ≤ ∑ j ∈ Finset.Icc 1 i, W n j := by
    have hs := (abs_le.mp (h.hs n (by omega))).1
    have hsplit : ∑ j ∈ Finset.Icc 1 (n-1), W n j = ∑ j ∈ Finset.Icc 1 i, W n j + ∑ j ∈ Finset.Ioc i (n-1), W n j := by
      rw [← Finset.sum_union]
      · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      · rw [Finset.disjoint_left]; intro j; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have ht : ∑ j ∈ Finset.Ioc i (n-1), W n j ≤ K / 2 ^ i :=
      (Finset.sum_le_sum (fun j _ => h.hWw n j (by omega))).trans (geo_tail K h.hK i (n-1))
    linarith
  rw [← Finset.sum_mul] at e1
  have hay : 0 ≤ a * y (n-1) := mul_nonneg ha hy0
  have e3 := mul_le_mul_of_nonneg_right e2 hay
  have e4 : a * y n ≤ (1 - C / (n:ℝ)^2 - K / 2 ^ i) * (a * y (n-1)) := by
    rw [hstep]
    have := hnn n
    have : a * y (n-1) * (C / (n:ℝ)^2 + K / 2 ^ (J + n - n1)) ≤ a * 1 * (C / (n:ℝ)^2 + K / 2 ^ (J + n - n1)) := by
      apply mul_le_mul_of_nonneg_right _ this
      exact mul_le_mul_of_nonneg_left hy1 ha
    rw [hi]
    nlinarith
  linarith

lemma window' (h : Ren g W C K c n0) (n1 J : ℕ) (hn1 : n0 ≤ n1) (hJ : J < n1) (a : ℝ) (ha : 0 ≤ a)
    (hw : ∀ m, n1 - J ≤ m → m < n1 → a ≤ g m) (n : ℕ) (hn : n1 ≤ n) :
    a * (1 - C / ((n1:ℝ) - 1) - 2 * K / 2 ^ J) ≤ g n := by
  refine le_trans ?_ (window h n1 J hn1 hJ a ha hw n (by omega))
  apply mul_le_mul_of_nonneg_left _ ha
  rw [Finset.sum_add_distrib]
  have e1 := sq_tail C h.hC n1 n (h.hn0.trans hn1)
  have e2 : ∑ m ∈ Finset.Icc n1 n, K / 2 ^ (J + m - n1) ≤ 2 * K / 2 ^ J := by
    have : ∑ m ∈ Finset.Icc n1 n, K / 2 ^ (J + m - n1) = ∑ j ∈ Finset.Icc J (J + n - n1), K / (2:ℝ) ^ j := by
      apply Finset.sum_bij' (fun m _ => J + m - n1) (fun j _ => j + n1 - J)
      all_goals (intros; (try simp only [Finset.mem_Icc] at *); (try omega))
    rw [this, ← Finset.insert_Icc_succ_left_eq_Icc (by omega), Finset.sum_insert (by simp)]
    have e := geo_tail K h.hK J (J + n - n1)
    have e' : Finset.Icc (Order.succ J) (J+n-n1) = Finset.Ioc J (J+n-n1) := by ext; simp
    rw [e']
    have : 2 * K / 2 ^ J = K / 2 ^ J + K / 2 ^ J := by ring
    linarith
  linarith

lemma bounded (h : Ren g W C K c n0) : ∃ B, 0 < B ∧ ∀ n, 1 ≤ n → g n ≤ B := by
  set P : ℕ → ℝ := fun n => ∏ m ∈ Finset.Icc n0 n, (1 + 2 * C / (m:ℝ)^2) with hP
  have hf : ∀ m : ℕ, 1 ≤ 1 + 2 * C / (m:ℝ)^2 := fun m => by
    have : 0 ≤ 2 * C / (m:ℝ)^2 := by have := h.hC; positivity
    linarith
  have hP1 : ∀ n, 1 ≤ P n := fun n => Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun i _ => hf i)
  have hPm : ∀ n, P n ≤ P (n+1) := by
    intro n
    simp only [hP]
    rcases le_total n0 (n+1) with hh | hh
    · rw [Finset.prod_Icc_succ_top hh]
      exact le_mul_of_one_le_right (zero_le_one.trans (hP1 n)) (hf _)
    · rcases hh.eq_or_lt with hh | hh
      · rw [Finset.prod_Icc_succ_top hh.ge]
        exact le_mul_of_one_le_right (zero_le_one.trans (hP1 n)) (hf _)
      · rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega)]
  have hPmono : Monotone P := monotone_nat_of_le_succ hPm
  set B0 := ∑ m ∈ Finset.range (n0+1), |g m| with hB0
  have hB0' : ∀ m, m ≤ n0 → g m ≤ B0 := by
    intro m hm
    refine (le_abs_self _).trans ?_
    exact Finset.single_le_sum (f := fun m => |g m|) (fun i _ => abs_nonneg _) (by simp; omega)
  have hB0p : 0 < B0 := (h.hg 1 le_rfl).trans_le (hB0' 1 (by have := h.hn0; omega))
  have key : ∀ n, 1 ≤ n → g n ≤ B0 * P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hn
    rcases lt_or_ge n n0 with hlt | hge
    · exact (hB0' n hlt.le).trans (le_mul_of_one_le_right hB0p.le (hP1 n))
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n-1, by omega⟩
    have hM : ∀ m, 1 ≤ m → m < p+1 → g m ≤ B0 * P p := by
      intro m hm1 hm2
      exact (ih m hm2 hm1).trans (mul_le_mul_of_nonneg_left (hPmono (by omega)) hB0p.le)
    have hu := h.hup (p+1) hge _ hM
    have hs := (abs_le.mp (h.hs (p+1) hge)).2
    have hM0 : 0 ≤ B0 * P p := mul_nonneg hB0p.le (zero_le_one.trans (hP1 p))
    have e1 : ∑ j ∈ Finset.Icc 1 (p+1-1), W (p+1) j * g (p+1-j) ≤ (∑ j ∈ Finset.Icc 1 (p+1-1), W (p+1) j) * (B0 * P p) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact mul_le_mul_of_nonneg_left (hM _ (by omega) (by omega)) (h.hW0 _ _)
    have e2 : P (p+1) = P p * (1 + 2 * C / ((p+1:ℕ):ℝ)^2) := by
      simp only [hP]; rw [Finset.prod_Icc_succ_top hge]
    rw [e2]
    have e3 : (∑ j ∈ Finset.Icc 1 (p+1-1), W (p+1) j) * (B0 * P p) ≤ (1 + C / ((p+1:ℕ):ℝ)^2) * (B0 * P p) :=
      mul_le_mul_of_nonneg_right (by linarith) hM0
    have : 2 * C / ((p+1:ℕ):ℝ)^2 = C / ((p+1:ℕ):ℝ)^2 + C / ((p+1:ℕ):ℝ)^2 := by ring
    rw [this]
    nlinarith
  refine ⟨B0 * Real.exp (2 * C / ((n0:ℝ)-1)), by positivity, fun n hn => (key n hn).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hB0p.le
  have : P n ≤ Real.exp (∑ m ∈ Finset.Icc n0 n, 2 * C / (m:ℝ)^2) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod (fun i _ => zero_le_one.trans (hf i))
    intro i _
    have := Real.add_one_le_exp (2 * C / (i:ℝ)^2)
    linarith
  refine this.trans (Real.exp_le_exp.mpr ?_)
  exact sq_tail (2*C) (by have := h.hC; linarith) n0 n h.hn0

lemma lower (h : Ren g W C K c n0) : ∃ b, 0 < b ∧ ∀ n, 1 ≤ n → b ≤ g n := by
  have t1 : Tendsto (fun n : ℕ => C / ((n:ℝ) - 1) + 2 * K / 2 ^ (n-1)) atTop (𝓝 (0 + 0)) := by
    apply Tendsto.add
    · apply Tendsto.div_atTop tendsto_const_nhds
      exact tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
    · apply Tendsto.div_atTop tendsto_const_nhds
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp (tendsto_sub_atTop_nat 1)
  rw [add_zero] at t1
  obtain ⟨n1, hn1, hlt⟩ := ((eventually_ge_atTop (n0+1)).and (t1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  have hne : (Finset.Icc 1 n1).Nonempty := ⟨1, by simp; have := h.hn0; omega⟩
  obtain ⟨m0, hm0, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 n1) g hne
  rw [Finset.mem_Icc] at hm0
  have ha := h.hg m0 hm0.1
  refine ⟨g m0 / 2, by linarith, fun n hn => ?_⟩
  rcases lt_or_ge n n1 with hl | hl
  · have := hmin n (by simp; omega); linarith
  · have := window' h n1 (n1-1) (by omega) (by omega) (g m0) ha.le
      (fun m hm1 hm2 => hmin m (by simp; omega)) n hl
    nlinarith

theorem conv (h : Ren g W C K c n0) : ∃ l, 0 < l ∧ Tendsto g atTop (𝓝 l) := by
  obtain ⟨B, hB, hgB⟩ := bounded h
  obtain ⟨b, hb, hgb⟩ := lower h
  have bdd : IsBoundedUnder (· ≤ ·) atTop g := ⟨B, by
    rw [eventually_map]; filter_upwards [eventually_ge_atTop 1] with n hn using hgB n hn⟩
  have bdd' : IsBoundedUnder (· ≥ ·) atTop g := ⟨b, by
    rw [eventually_map]; filter_upwards [eventually_ge_atTop 1] with n hn using hgb n hn⟩
  have cob : IsCoboundedUnder (· ≤ ·) atTop g := bdd'.isCoboundedUnder_le
  set M := limsup g atTop with hM
  have hup : ∀ ε, 0 < ε → ∀ᶠ n in atTop, g n < M + ε := fun ε hε =>
    eventually_lt_of_limsup_lt (by rw [← hM]; linarith) bdd
  have hfr : ∀ ε, 0 < ε → ∃ᶠ n in atTop, M - ε < g n := fun ε hε =>
    frequently_lt_of_lt_limsup cob (by rw [← hM]; linarith)
  have hMb : b ≤ M := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, h1, h2⟩ := ((hup (b - M) (by linarith)).and (eventually_ge_atTop 1)).exists
    have := hgb n h2; linarith
  have hC := h.hC
  have hK := h.hK
  have hc := h.hc
  have key : ∀ J : ℕ, ∀ δ, 0 < δ → ∀ N : ℕ, ∃ n, N ≤ n ∧ J < n ∧ ∀ i, i ≤ J → M - δ ≤ g (n - i) := by
    intro J
    induction J with
    | zero =>
      intro δ hδ N
      obtain ⟨n, h1, h2⟩ := ((hfr δ hδ).and_eventually (eventually_ge_atTop (N+1))).exists
      exact ⟨n, by omega, by omega, fun i hi => by obtain rfl : i = 0 := by omega
                                                   simpa using h1.le⟩
    | succ J ih =>
      intro δ hδ N
      obtain ⟨m0, hm0⟩ := eventually_atTop.mp (hup (c*δ/8) (by positivity))
      have t1 : Tendsto (fun n : ℕ => C / (n:ℝ)^2 * (M + c*δ/8 + B) + K * B / 2 ^ (n - (m0+1))) atTop (𝓝 (0 * (M + c*δ/8 + B) + 0)) := by
        apply Tendsto.add
        · apply Tendsto.mul_const
          apply Tendsto.div_atTop tendsto_const_nhds
          exact (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
        · apply Tendsto.div_atTop tendsto_const_nhds
          exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp (tendsto_sub_atTop_nat _)
      rw [zero_mul, add_zero] at t1
      obtain ⟨N2, hN2⟩ := eventually_atTop.mp (t1.eventually (gt_mem_nhds (by positivity : (0:ℝ) < c*δ/8)))
      obtain ⟨n, hn1, hn2, hn3⟩ := ih (min (c*δ/2) δ) (by positivity) (N + N2 + n0 + m0 + J + 5)
      refine ⟨n, by omega, by omega, fun i hi => ?_⟩
      rcases Nat.lt_or_ge J i with hJ | hJ
      swap
      · have := hn3 i hJ
        have := min_le_right (c*δ/2) δ
        linarith
      obtain rfl : i = J + 1 := by omega
      by_contra hcon
      push Not at hcon
      set n' := n - J with hn'
      have e0 : n - (J+1) = n' - 1 := by omega
      rw [e0] at hcon
      have g1 : M - c*δ/2 ≤ g n' := by
        have := hn3 J le_rfl
        have := min_le_left (c*δ/2) δ
        linarith
      have hsm := hN2 n' (by omega)
      have hu := h.hup n' (by omega) B (fun m hm _ => hgB m hm)
      have hs := (abs_le.mp (h.hs n' (by omega))).2
      have hW := h.hW1 n' (by omega)
      set q := n' - (m0+1) with hq
      have hMe : 0 ≤ M + c*δ/8 := by have : 0 < c*δ/8 := by positivity
                                     linarith
      have pw : ∀ j ∈ Finset.Icc 1 (n'-1), W n' j * g (n'-j) ≤
          W n' j * (M + c*δ/8) - (if j = 1 then c * (δ + c*δ/8) else 0) + (if q < j then K / 2^j * B else 0) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hW0 := h.hW0 n' j
        have hgn := hgB (n'-j) (by omega)
        have hWw := h.hWw n' j (by omega)
        by_cases hj1 : j = 1
        · subst hj1
          rw [if_pos rfl, if_neg (by omega)]
          have hm : 0 < δ + c*δ/8 := by positivity
          have := mul_le_mul_of_nonneg_right hW hm.le
          have := mul_le_mul_of_nonneg_left hcon.le hW0
          linarith
        · rw [if_neg hj1]
          by_cases hj2 : q < j
          · rw [if_pos hj2]
            have a1 : W n' j * g (n'-j) ≤ W n' j * B := mul_le_mul_of_nonneg_left hgn hW0
            have a2 : W n' j * B ≤ K / 2^j * B := mul_le_mul_of_nonneg_right hWw hB.le
            have a3 := mul_nonneg hW0 hMe
            linarith
          · rw [if_neg hj2]
            have := hm0 (n'-j) (by omega)
            have := mul_le_mul_of_nonneg_left this.le hW0
            linarith
      have hsum := Finset.sum_le_sum pw
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq' , if_pos (by simp; omega), ← Finset.sum_filter] at hsum
      have htail : ∑ j ∈ (Finset.Icc 1 (n'-1)).filter (fun j => q < j), K / 2^j * B ≤ K / 2^q * B := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ hB.le
        refine le_trans (le_of_eq ?_) (geo_tail K hK q (n'-1))
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hs2 : (∑ j ∈ Finset.Icc 1 (n'-1), W n' j) * (M + c*δ/8) ≤ (1 + C/(n':ℝ)^2) * (M + c*δ/8) :=
        mul_le_mul_of_nonneg_right (by linarith) hMe
      have hcc : 0 < c * (c*δ/8) := by positivity
      have e5 : K / 2^q * B = K * B / 2^q := by ring
      have : 0 < c * δ := by positivity
      nlinarith
  refine ⟨M, hb.trans_le hMb, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hMp : 0 < M := hb.trans_le hMb
  have t1 : Tendsto (fun n : ℕ => C / ((n:ℝ) - 1)) atTop (𝓝 0) := by
    apply Tendsto.div_atTop tendsto_const_nhds
    exact tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun n : ℕ => 2 * K / 2 ^ n) atTop (𝓝 0) := by
    apply Tendsto.div_atTop tendsto_const_nhds
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  set η := ε / (4 * M) with hη
  have hηp : 0 < η := by positivity
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (t1.eventually (gt_mem_nhds hηp))
  obtain ⟨J, hJ⟩ := (t2.eventually (gt_mem_nhds hηp)).exists
  set δ := min (ε/4) (M/2) with hδ
  have hδp : 0 < δ := by positivity
  obtain ⟨n, hn1, hn2, hn3⟩ := key J δ hδp (N1 + n0 + 2)
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp (hup ε hε)
  refine ⟨n + 1 + m0, fun t ht => ?_⟩
  have hδ1 := min_le_left (ε/4) (M/2)
  have hδ2 := min_le_right (ε/4) (M/2)
  have hw := window' h (n+1) J (by omega) (by omega) (M - δ) (by linarith)
    (fun m h1 h2 => by have := hn3 (n - m) (by omega)
                       rwa [show n - (n - m) = m by omega] at this) t (by omega)
  have hN := hN1 (n+1) (by omega)
  have hu := hm0 t (by omega)
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by linarith⟩
  have hl : 1 - 2 * η ≤ 1 - C / (((n+1:ℕ):ℝ) - 1) - 2 * K / 2 ^ J := by linarith
  have h1 := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ M - δ)
  have h2 : M * η = ε / 4 := by rw [hη]; field_simp
  have h3 : 0 ≤ δ * η := by positivity
  nlinarith

end OMA.A293456.REN
end SecR

section SecP
open Finset PowerSeries

namespace OMA.A293456.PSL

def Nn (f : ℝ⟦X⟧) : Prop := ∀ n, 0 ≤ coeff n f

lemma Nn.add {f g : ℝ⟦X⟧} (hf : Nn f) (hg : Nn g) : Nn (f + g) := fun n => by
  rw [map_add]; exact add_nonneg (hf n) (hg n)
lemma Nn.mul {f g : ℝ⟦X⟧} (hf : Nn f) (hg : Nn g) : Nn (f * g) := fun n => by
  rw [coeff_mul]; exact Finset.sum_nonneg fun p _ => mul_nonneg (hf _) (hg _)
lemma Nn.one : Nn 1 := fun n => by rw [coeff_one]; split_ifs <;> norm_num
lemma Nn.pow {f : ℝ⟦X⟧} (hf : Nn f) (k : ℕ) : Nn (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Nn.one
  | succ k ih => rw [pow_succ]; exact ih.mul hf
lemma Nn.nat (k : ℕ) : Nn ((k : ℕ) : ℝ⟦X⟧) := fun n => by
  rw [← map_natCast (C (R := ℝ)), coeff_C]; split_ifs <;> positivity
lemma coeff_natmul (k n : ℕ) (f : ℝ⟦X⟧) : coeff n ((k : ℝ⟦X⟧) * f) = k * coeff n f := by
  rw [← map_natCast (C (R := ℝ)), coeff_C_mul]

lemma pow_mono {a b : ℝ⟦X⟧} (ha : Nn a) (hb : Nn b) (hab : Nn (a - b)) (k : ℕ) : Nn (a ^ k - b ^ k) := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    have : a ^ (k+1) - b ^ (k+1) = a * (a^k - b^k) + (a - b) * b ^ k := by ring
    rw [this]; exact (ha.mul ih).add (hab.mul (hb.pow k))

lemma pow1 {a b : ℝ⟦X⟧} (ha : Nn a) (hb : Nn b) (hab : Nn (a - b)) (k : ℕ) :
    Nn (b ^ (k+1) + ((k+1 : ℕ) : ℝ⟦X⟧) * ((a - b) * a ^ k) - a ^ (k+1)) := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    have : b ^ (k+1+1) + ((k+1+1 : ℕ) : ℝ⟦X⟧) * ((a - b) * a ^ (k+1)) - a ^ (k+1+1) =
      a * (b ^ (k+1) + ((k+1 : ℕ) : ℝ⟦X⟧) * ((a - b) * a ^ k) - a ^ (k+1)) + (a - b) * (a^(k+1) - b^(k+1)) := by
      push_cast; ring
    rw [this]; exact (ha.mul ih).add (hab.mul (pow_mono ha hb hab _))

lemma pow2 {b c : ℝ⟦X⟧} (hb : Nn b) (hc : Nn c) (k : ℕ) :
    Nn (b ^ (k+2) + ((k+2 : ℕ) : ℝ⟦X⟧) * (c * b ^ (k+1)) + (((k+2)^2 : ℕ) : ℝ⟦X⟧) * (c^2 * (b+c)^k) - (b+c)^(k+2)) := by
  induction k with
  | zero =>
    have : b ^ (0+2) + ((0+2 : ℕ) : ℝ⟦X⟧) * (c * b ^ (0+1)) + (((0+2)^2 : ℕ) : ℝ⟦X⟧) * (c^2 * (b+c)^0) - (b+c)^(0+2)
      = ((3:ℕ) : ℝ⟦X⟧) * c^2 := by push_cast; ring
    rw [this]; exact (Nn.nat 3).mul (hc.pow 2)
  | succ k ih =>
    have : b ^ (k+1+2) + ((k+1+2 : ℕ) : ℝ⟦X⟧) * (c * b ^ (k+1+1)) + (((k+1+2)^2 : ℕ) : ℝ⟦X⟧) * (c^2 * (b+c)^(k+1)) - (b+c)^(k+1+2)
      = (b+c) * (b ^ (k+2) + ((k+2 : ℕ) : ℝ⟦X⟧) * (c * b ^ (k+1)) + (((k+2)^2 : ℕ) : ℝ⟦X⟧) * (c^2 * (b+c)^k) - (b+c)^(k+2))
        + c^2 * (((k+2:ℕ) : ℝ⟦X⟧) * ((b+c)^(k+1) - b^(k+1)) + ((k+3:ℕ) : ℝ⟦X⟧) * (b+c)^(k+1)) := by
      push_cast; ring
    rw [this]
    have hbc : Nn ((b+c) - b) := by rw [add_sub_cancel_left]; exact hc
    exact ((hb.add hc).mul ih).add ((hc.pow 2).mul
      (((Nn.nat _).mul (pow_mono (hb.add hc) hb hbc _)).add ((Nn.nat _).mul ((hb.add hc).pow _))))

lemma low2 {b c : ℝ⟦X⟧} (hb : Nn b) (hc : Nn c) (k : ℕ) :
    Nn ((b+c)^(k+1) - b^(k+1) - ((k+1:ℕ) : ℝ⟦X⟧) * (c * b^k)) := by
  induction k with
  | zero => intro n; simp
  | succ k ih =>
    have : (b+c)^(k+1+1) - b^(k+1+1) - ((k+1+1:ℕ) : ℝ⟦X⟧) * (c * b^(k+1)) =
      (b+c) * ((b+c)^(k+1) - b^(k+1) - ((k+1:ℕ) : ℝ⟦X⟧) * (c * b^k)) + ((k+1:ℕ) : ℝ⟦X⟧) * (c^2 * b^k) := by
      push_cast; ring
    rw [this]; exact ((hb.add hc).mul ih).add ((Nn.nat _).mul ((hc.pow 2).mul (hb.pow k)))

/-- upper expansion -/
lemma expand_up {f b c p : ℝ⟦X⟧} (hb : Nn b) (hc : Nn c) (hp : Nn p) (hf : f = b + c + p) (k n : ℕ) (hk : 2 ≤ k) :
    coeff n (f^k) ≤ coeff n (b^k) + k * coeff n (c * b^(k-1)) + k^2 * coeff n (c^2 * f^(k-2)) + k * coeff n (p * f^(k-1)) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k-2, by omega⟩
  have hbc := hb.add hc
  have hfn : Nn f := hf ▸ hbc.add hp
  have hd : f - (b + c) = p := by rw [hf]; ring
  have h1 := pow1 hfn hbc (by rw [hd]; exact hp) (k+1) n
  have h2 := pow2 hb hc k n
  have h3 := ((hc.pow 2).mul (pow_mono hfn hbc (by rw [hd]; exact hp) k)) n
  rw [hd] at h1
  rw [mul_sub, map_sub] at h3
  simp only [map_sub, map_add, coeff_natmul] at h1 h2
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from rfl]
  have h4 := mul_le_mul_of_nonneg_left (sub_nonneg.mp h3) (by positivity : (0:ℝ) ≤ ((k:ℝ)+2)^2)
  push_cast at h1 h2 ⊢
  have e : (k:ℝ) + 1 + 1 = k + 2 := by ring
  rw [e] at h1
  linarith

lemma expand_low {f b c p : ℝ⟦X⟧} (hb : Nn b) (hc : Nn c) (hp : Nn p) (hf : f = b + c + p) (k n : ℕ) (hk : 1 ≤ k) :
    coeff n (b^k) + k * coeff n (c * b^(k-1)) ≤ coeff n (f^k) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  have hbc := hb.add hc
  have hfn : Nn f := hf ▸ hbc.add hp
  have hd : f - (b + c) = p := by rw [hf]; ring
  have h1 := pow_mono hfn hbc (by rw [hd]; exact hp) (k+1) n
  have h2 := low2 hb hc k n
  simp only [map_sub, coeff_natmul] at h1 h2
  simp only [Nat.add_sub_cancel]
  linarith

/-- coefficient of a power vanishes below the order -/
lemma coeff_pow_low {f : ℝ⟦X⟧} (h0 : coeff 0 f = 0) (k n : ℕ) (hn : n < k) : coeff n (f^k) = 0 := by
  have : (X : ℝ⟦X⟧)^k ∣ f^k := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simpa using h0)) k
  exact X_pow_dvd_iff.mp this n hn

lemma chernoff0 {f : ℝ⟦X⟧} (hf : Nn f) {x S : ℝ} (hx : 0 < x)
    (hS : ∀ n, ∑ a ∈ range (n+1), coeff a f * x^a ≤ S) (k n : ℕ) : coeff n (f^k) * x^n ≤ S^k := by
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun a _ => mul_nonneg (hf a) (by positivity)).trans (hS 0)
  induction k generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]; split_ifs with h
    · simp [h]
    · simp
  | succ k ih =>
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul, pow_succ']
    calc _ ≤ ∑ a ∈ range (n+1), coeff a f * x^a * S^k := by
            apply Finset.sum_le_sum
            intro a ha
            rw [mem_range] at ha
            have e : x^n = x^a * x^(n-a) := by rw [← pow_add]; congr 1; omega
            rw [e]
            have := mul_le_mul_of_nonneg_left (ih (n-a)) (mul_nonneg (hf a) (pow_pos hx a).le)
            simp only
            linarith
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hS n) (by positivity)

lemma chernoff1 {f : ℝ⟦X⟧} (hf : Nn f) (h0 : coeff 0 f = 0) {x S : ℝ} (hx : 0 < x) (N : ℕ)
    (hS : ∑ a ∈ range (N+1), coeff a f * x^a ≤ S) (k n : ℕ) (hn : n + 1 ≤ k + N) : coeff n (f^k) * x^n ≤ S^k := by
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun a _ => mul_nonneg (hf a) (by positivity)).trans hS
  induction k generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, coeff_one]; split_ifs with h
    · simp [h]
    · simp
  | succ k ih =>
    rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul, pow_succ']
    have hnn : ∀ a, 0 ≤ coeff a f * x^a * S^k := fun a =>
      mul_nonneg (mul_nonneg (hf a) (by positivity)) (by positivity)
    calc _ ≤ ∑ a ∈ range (n+1), (if a ∈ range (N+1) then coeff a f * x^a * S^k else 0) := by
            apply Finset.sum_le_sum
            intro a ha
            rw [mem_range] at ha
            simp only
            by_cases ha0 : a = 0
            · subst ha0; rw [h0, if_pos (by simp)]; simp
            by_cases hk : n - a < k
            · rw [coeff_pow_low h0 k _ hk, mul_zero, zero_mul]
              split_ifs
              · exact hnn a
              · exact le_rfl
            · rw [if_pos (by rw [mem_range]; omega)]
              have e : x^n = x^a * x^(n-a) := by rw [← pow_add]; congr 1; omega
              rw [e]
              have := mul_le_mul_of_nonneg_left (ih (n-a) (by omega)) (mul_nonneg (hf a) (pow_pos hx a).le)
              linarith
      _ = ∑ a ∈ (range (n+1)).filter (· ∈ range (N+1)), coeff a f * x^a * S^k := by rw [Finset.sum_filter]
      _ ≤ ∑ a ∈ range (N+1), coeff a f * x^a * S^k := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro a ha; exact (Finset.mem_filter.mp ha).2
            · intro a _ _; exact hnn a
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hS (by positivity)

lemma chernoff2 {f p : ℝ⟦X⟧} (hf : Nn f) (h0 : coeff 0 f = 0) (hp : Nn p) (hp0 : coeff 0 p = 0) {x S T : ℝ} (hx : 0 < x) (N : ℕ)
    (hS : ∑ a ∈ range (N+1), coeff a f * x^a ≤ S) (hT : ∑ a ∈ range (N+1), coeff a p * x^a ≤ T)
    (k n : ℕ) (hn : n ≤ k + N) : coeff n (p * f^k) * x^n ≤ T * S^k := by
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun a _ => mul_nonneg (hf a) (by positivity)).trans hS
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  have hnn : ∀ a, 0 ≤ coeff a p * x^a * S^k := fun a =>
    mul_nonneg (mul_nonneg (hp a) (by positivity)) (by positivity)
  calc _ ≤ ∑ a ∈ range (n+1), (if a ∈ range (N+1) then coeff a p * x^a * S^k else 0) := by
          apply Finset.sum_le_sum
          intro a ha
          rw [mem_range] at ha
          simp only
          by_cases ha0 : a = 0
          · subst ha0; rw [hp0, if_pos (by simp)]; simp
          by_cases hk : n - a < k
          · rw [coeff_pow_low h0 k _ hk, mul_zero, zero_mul]
            split_ifs
            · exact hnn a
            · exact le_rfl
          · rw [if_pos (by rw [mem_range]; omega)]
            have e : x^n = x^a * x^(n-a) := by rw [← pow_add]; congr 1; omega
            rw [e]
            have := mul_le_mul_of_nonneg_left (chernoff1 hf h0 hx N hS k (n-a) (by omega)) (mul_nonneg (hp a) (pow_pos hx a).le)
            linarith
    _ = ∑ a ∈ (range (n+1)).filter (· ∈ range (N+1)), coeff a p * x^a * S^k := by rw [Finset.sum_filter]
    _ ≤ ∑ a ∈ range (N+1), coeff a p * x^a * S^k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha; exact (Finset.mem_filter.mp ha).2
          · intro a _ _; exact hnn a
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hT (by positivity)

lemma coeff_b (k n : ℕ) : coeff n ((X + X^2 : ℝ⟦X⟧)^k) = if k ≤ n then ((k.choose (n-k) : ℕ) : ℝ) else 0 := by
  have e : (X + X^2 : ℝ⟦X⟧)^k = X^k * (((1 + Polynomial.X : Polynomial ℝ)^k : Polynomial ℝ) : ℝ⟦X⟧) := by
    push_cast; rw [← mul_pow]; ring
  rw [e, coeff_X_pow_mul']
  split_ifs with h
  · rw [Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  · rfl

/-- The comparison coefficients `u_m = (m-1)! (4/5)^(m-2)` (`u_1 = 1`). -/
noncomputable def uu (m : ℕ) : ℝ := ((m-1).factorial : ℝ) * (4/5)^(m-2)
lemma uu_pos (m : ℕ) : 0 < uu m := by rw [uu]; positivity
lemma uu_succ (m : ℕ) (hm : 2 ≤ m) : uu (m+1) = 4/5 * m * uu m := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m-2, by omega⟩
  rw [uu, uu, show p + 2 + 1 - 1 = (p+1) + 1 by omega, show p + 2 - 1 = p + 1 by omega, show p + 2 + 1 - 2 = p + 1 by omega,
    show p + 2 - 2 = p by omega, Nat.factorial_succ (p+1), pow_succ]
  push_cast; ring
lemma uu_one : uu 1 = 1 := by simp [uu]
lemma uu_two : uu 2 = 1 := by simp [uu]
noncomputable def U : ℝ⟦X⟧ := mk fun m => if m = 0 then 0 else uu m

lemma U_ode : C (4/5:ℝ) * (X^2 * (derivative ℝ U)) = U - X - C (1/5:ℝ) * X^2 := by
  ext n
  rw [coeff_C_mul, coeff_X_pow_mul', map_sub, map_sub, coeff_C_mul, coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | n
  · simp [U]
  · simp [U, uu_one]
  · simp [U, coeff_derivative, uu_one, uu_two]; norm_num
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    have : n + 1 + 1 + 1 - 2 = n + 1 := by omega
    rw [this, coeff_derivative]
    simp only [U, coeff_mk]
    rw [if_neg (by omega), if_neg (by omega), uu_succ (n+1+1) (by omega)]
    push_cast; ring

lemma V_rec (k n : ℕ) (hn : 1 ≤ n) :
    ((k+1:ℕ):ℝ) * coeff (n+1) (U^(k+1)) = ((k+1:ℕ):ℝ) * coeff n (U^k) + ((k+1:ℕ):ℝ) * (1/5) * coeff (n-1) (U^k)
      + 4/5 * n * coeff n (U^(k+1)) := by
  have h : C (4/5:ℝ) * (X^2 * derivative ℝ (U^(k+1))) =
      ((k+1:ℕ):ℝ⟦X⟧) * (U^(k+1) - X * U^k - C (1/5:ℝ) * (X^2 * U^k)) := by
    rw [Derivation.leibniz_pow]
    simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
    have := U_ode
    calc _ = ((k+1:ℕ):ℝ⟦X⟧) * (U^k * (C (4/5:ℝ) * (X^2 * derivative ℝ U))) := by ring
      _ = _ := by rw [this]; ring
  have := congrArg (coeff (n+1)) h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), coeff_natmul, map_sub, map_sub, coeff_C_mul, coeff_succ_X_mul,
    coeff_X_pow_mul', if_pos (by omega)] at this
  rw [show m + 1 + 1 - 2 = m by omega, coeff_derivative] at this
  rw [Nat.add_sub_cancel]
  push_cast at this ⊢
  linarith

end OMA.A293456.PSL
end SecP

section SecQ
open Finset PowerSeries

namespace OMA.A293456.PSL

lemma U_nn : Nn U := fun n => by
  simp only [U, coeff_mk]; split_ifs
  · exact le_rfl
  · exact (uu_pos n).le
lemma U_zero : coeff 0 U = 0 := by simp [U]
lemma U_coeff (n : ℕ) (hn : 1 ≤ n) : coeff n U = uu n := by
  simp only [U, coeff_mk]; rw [if_neg (by omega)]

lemma V_diag (k : ℕ) (hk : 1 ≤ k) : coeff k (U^k) = 1 := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one, U_coeff 1 le_rfl, uu_one]
  | succ k hk ih =>
    have h := V_rec k k hk
    rw [ih, coeff_pow_low U_zero (k+1) k (by omega), coeff_pow_low U_zero k (k-1) (by omega)] at h
    have : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ this (by linarith)

lemma V_sub (k : ℕ) (hk : 1 ≤ k) : coeff (k+1) (U^k) = k := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_one, U_coeff 2 (by omega), uu_two]; simp
  | succ k hk ih =>
    have h := V_rec k (k+1) (by omega)
    rw [ih, V_diag (k+1) (by omega), Nat.add_sub_cancel, V_diag k hk] at h
    have : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
    push_cast at h this ⊢
    have : ((k:ℝ)+1) * (coeff (k+1+1) (U^(k+1)) - (k+1)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h ‹_›
    · linarith

noncomputable def R (k n : ℕ) : ℝ := uu k * coeff n (U^k)
noncomputable def T (n : ℕ) : ℝ := ∑ k ∈ Ico 2 n, R k n

lemma R_nn (k n : ℕ) : 0 ≤ R k n := mul_nonneg (uu_pos k).le (U_nn.pow k n)

lemma R_rec (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    R (k+1) (n+1) = 4/5 * k * R k n + 4/25 * k * R k (n-1) + 4/5 * (n / ((k+1:ℕ):ℝ)) * R (k+1) n := by
  have h := V_rec k n hn
  simp only [R]
  rw [uu_succ k hk]
  have : ((k+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp
  push_cast at h ⊢
  linear_combination (125 * uu k) * h

lemma R_two (n : ℕ) (hn : 2 ≤ n) :
    R 2 (n+1) = R 1 n + 1/5 * R 1 (n-1) + 4/5 * (n / 2) * R 2 n := by
  have h := V_rec 1 n (by omega)
  simp only [R, uu_one, uu_two, one_mul]
  push_cast at h
  linarith

lemma T_step (n : ℕ) (hn : 3 ≤ n) (d0 d d' : ℝ) (hd0' : 0 ≤ d0) (hd0 : T (n-1) ≤ d0 * uu (n-1)) (hd : T n ≤ d * uu n)
    (hdd : 2 + 1/4 / ((n:ℝ)-1) + n + 1 / ((n:ℝ)-1) + 4/5 * (((n:ℝ) - 1 + 2 / ((n:ℝ)-2)) * (d - 5/4)) + 1/5 * d0 ≤ d' * (4/5 * n)) :
    T (n+1) ≤ d' * uu (n+1) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hF : 0 < uu n := uu_pos n
  have e1 : T (n+1) = R 1 n + 1/5 * R 1 (n-1) + 4/5 * R n n + 4/5 * ∑ k ∈ Ico 2 n, ((k:ℝ) + n / k) * R k n
      + 4/25 * ∑ k ∈ Ico 2 n, (k:ℝ) * R k (n-1) := by
    have a1 : T (n+1) = R 2 (n+1) + ∑ k ∈ Ico 2 n, R (k+1) (n+1) := by
      rw [T, Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_Ico_add' (fun k => R k (n+1)) 2 n 1]
    rw [a1, Finset.sum_congr rfl (fun k hk => R_rec k n (by rw [mem_Ico] at hk; omega) (by omega)), Finset.sum_add_distrib, Finset.sum_add_distrib]
    have a3 : ∑ k ∈ Ico 2 n, 4/5 * ((n:ℝ) / ((k+1:ℕ):ℝ)) * R (k+1) n + 4/5 * (n/2) * R 2 n = 4/5 * ∑ k ∈ Ico 2 n, ((n:ℝ) / k) * R k n + 4/5 * R n n := by
      rw [Finset.sum_Ico_add' (fun k => 4/5 * ((n:ℝ) / ((k:ℕ):ℝ)) * R k n) 2 n 1, Finset.sum_Ico_succ_top (by omega), div_self (by positivity)]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < n), mul_add, Finset.mul_sum]
      simp only [mul_assoc]
      push_cast
      ring
    rw [R_two n (by omega)]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_assoc] at a3 ⊢
    linarith
  have r1 : R 1 n = uu n := by rw [R, uu_one, pow_one, U_coeff n (by omega), one_mul]
  have r1' : R 1 (n-1) = uu (n-1) := by rw [R, uu_one, pow_one, U_coeff (n-1) (by omega), one_mul]
  have r2 : ∀ p, 1 ≤ p → R p p = uu p := fun p hp => by simp [R, V_diag p hp]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have hm : (2:ℝ) ≤ m := by push_cast at hn'; linarith
  have hu : uu (m+1) = 4/5 * m * uu m := uu_succ m (by omega)
  have hum := uu_pos m
  have r3 : R m (m+1) = 5/4 * uu (m+1) := by
    rw [R, V_sub m (by omega), hu]; ring
  simp only [Nat.add_sub_cancel] at hd0 r1'
  have e2 : T (m+1) = ∑ k ∈ Ico 2 m, R k (m+1) + 5/4 * uu (m+1) := by
    rw [T, Finset.sum_Ico_succ_top (by omega), r3]
  have e3 : ∑ k ∈ Ico 2 m, ((k:ℝ) + ((m+1:ℕ):ℝ) / k) * R k (m+1) ≤ ((m:ℝ) + 2 / ((m:ℝ)-1)) * ∑ k ∈ Ico 2 m, R k (m+1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [mem_Ico] at hk
    apply mul_le_mul_of_nonneg_right _ (R_nn _ _)
    have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk.1
    have h3 : (k:ℝ) + 1 ≤ m := by exact_mod_cast hk.2
    have : (m:ℝ) + 2 / ((m:ℝ)-1) - (k + ((m+1:ℕ):ℝ) / k) = (m - 1 - k) * (k * (m-1) - (m + 1)) / (k * (m-1)) := by
      have : (m:ℝ) - 1 ≠ 0 := by linarith
      push_cast; field_simp; ring
    have h4 : 0 ≤ (m:ℝ) - 1 - k := by linarith
    have h5 : 0 ≤ (k:ℝ) * (m-1) - (m+1) := by nlinarith
    have : 0 ≤ (m - 1 - k) * (k * (m-1) - (m + 1)) / ((k:ℝ) * (m-1)) :=
      div_nonneg (mul_nonneg h4 h5) (mul_nonneg (by linarith) (by linarith))
    linarith
  have e3' : 4/25 * ∑ k ∈ Ico 2 (m+1), (k:ℝ) * R k m ≤ 1/5 * uu (m+1) + 1/5 * d0 * uu (m+1) := by
    rw [Finset.sum_Ico_succ_top (by omega), r2 m (by omega)]
    have : ∑ k ∈ Ico 2 m, (k:ℝ) * R k m ≤ m * T m := by
      rw [T, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      rw [mem_Ico] at hk
      apply mul_le_mul_of_nonneg_right _ (R_nn _ _)
      exact_mod_cast hk.2.le
    have h6 : (m:ℝ) * T m ≤ m * (d0 * uu m) := mul_le_mul_of_nonneg_left hd0 (by linarith)
    rw [hu]
    nlinarith
  rw [e1, r1, r2 (m+1) (by omega), Nat.add_sub_cancel, r1', Finset.sum_Ico_succ_top (by omega), r3]
  have e4 : ∑ k ∈ Ico 2 m, R k (m+1) ≤ (d - 5/4) * uu (m+1) := by linarith
  have hc : 0 ≤ (m:ℝ) + 2 / ((m:ℝ)-1) := by
    have : 0 ≤ 2 / ((m:ℝ)-1) := div_nonneg (by norm_num) (by linarith)
    linarith
  have e5 := mul_le_mul_of_nonneg_left e4 hc
  have e6 := mul_le_mul_of_nonneg_right hdd hF.le
  rw [uu_succ (m+1) (by omega)]
  have hum' : uu m = 5/4 / m * uu (m+1) := by rw [hu]; field_simp
  push_cast at e3 e6 ⊢
  have e7 : (m:ℝ) + 1 - 1 = m := by ring
  have e8 : (m:ℝ) + 1 - 2 = m - 1 := by ring
  rw [e7, e8] at e6
  have e9 : (m:ℝ) + (m+1)/m = m + 1 + 1/m := by field_simp; ring
  rw [e9, hum']
  have e10 : 1/5 * (5/4 / (m:ℝ) * uu (m+1)) = 1/4 / (m:ℝ) * uu (m+1) := by ring
  rw [e10]
  linarith

lemma T_le (n : ℕ) (hn : 3 ≤ n) : T n ≤ 7 * uu n := by
  have h2 : T 2 ≤ 0 * uu 2 := by simp [T]
  have h3 : T 3 ≤ 1.25 * uu 3 := by
    have : T 3 = R 2 3 := by simp [T]
    rw [this, R, V_sub 2 (by omega), uu_succ 2 le_rfl, uu_two]; norm_num
  have h4 := T_step 3 (by omega) 0 1.25 2.4 (by norm_num) h2 h3 (by norm_num)
  have h5 := T_step 4 (by omega) 1.25 2.4 3.3 (by norm_num) h3 h4 (by norm_num)
  have h6 := T_step 5 (by omega) 2.4 3.3 3.9 (by norm_num) h4 h5 (by norm_num)
  have h7 := T_step 6 (by omega) 3.3 3.9 4.3 (by norm_num) h5 h6 (by norm_num)
  have h8 := T_step 7 (by omega) 3.9 4.3 4.6 (by norm_num) h6 h7 (by norm_num)
  have h9 := T_step 8 (by omega) 4.3 4.6 4.8 (by norm_num) h7 h8 (by norm_num)
  have h10 := T_step 9 (by omega) 4.6 4.8 5 (by norm_num) h8 h9 (by norm_num)
  have h11 := T_step 10 (by omega) 4.8 5 5.2 (by norm_num) h9 h10 (by norm_num)
  have mono : ∀ (a : ℝ) (m : ℕ), a ≤ 7 → T m ≤ a * uu m → T m ≤ 7 * uu m :=
    fun a m ha h => h.trans (mul_le_mul_of_nonneg_right ha (uu_pos m).le)
  rcases lt_or_ge n 11 with hl | hl
  · interval_cases n
    · exact mono _ 3 (by norm_num) h3
    · exact mono _ 4 (by norm_num) h4
    · exact mono _ 5 (by norm_num) h5
    · exact mono _ 6 (by norm_num) h6
    · exact mono _ 7 (by norm_num) h7
    · exact mono _ 8 (by norm_num) h8
    · exact mono _ 9 (by norm_num) h9
    · exact mono _ 10 (by norm_num) h10
  · have key : T (n-1) ≤ 7 * uu (n-1) ∧ T n ≤ 7 * uu n := by
      clear hn
      induction n, hl using Nat.le_induction with
      | base => exact ⟨mono _ 10 (by norm_num) h10, mono _ 11 (by norm_num) h11⟩
      | succ n hn9 ih =>
        refine ⟨ih.2, T_step n (by omega) 7 7 7 (by norm_num) ih.1 ih.2 ?_⟩
        have : (11:ℝ) ≤ n := by exact_mod_cast hn9
        have a1 : 2 / ((n:ℝ)-2) ≤ 2/9 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have a2 : 1 / ((n:ℝ)-1) ≤ 1/10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        have a3 : 1/4 / ((n:ℝ)-1) = 1/4 * (1 / ((n:ℝ)-1)) := by ring
        rw [a3]
        linarith
    exact key.2

/-- The normalized sequence. -/
structure Seq (φ : ℕ → ℝ) : Prop where
  h0 : φ 0 = 0
  h1 : φ 1 = 1
  h2 : φ 2 = 1
  hr : ∀ n, 3 ≤ n → 7 * φ n = ∑ k ∈ Ico 2 n, φ k * coeff n ((mk φ)^k)

variable {φ : ℕ → ℝ}

lemma pow_coeff_le (N : ℕ) (h0 : φ 0 = 0) (hp : ∀ m, m ≤ N → 0 ≤ φ m) (hle : ∀ m, 1 ≤ m → m ≤ N → φ m ≤ uu m)
    (k n : ℕ) (hn : n + 1 ≤ k + N) : 0 ≤ coeff n ((mk φ)^k) ∧ coeff n ((mk φ)^k) ≤ coeff n (U^k) := by
  induction k generalizing n with
  | zero => rw [pow_zero, pow_zero, coeff_one]; split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ', pow_succ', coeff_mul, coeff_mul]
    have key : ∀ p ∈ antidiagonal n, 0 ≤ coeff p.1 (mk φ) * coeff p.2 ((mk φ)^k) ∧
        coeff p.1 (mk φ) * coeff p.2 ((mk φ)^k) ≤ coeff p.1 U * coeff p.2 (U^k) := by
      rintro ⟨a, b⟩ hab
      rw [HasAntidiagonal.mem_antidiagonal] at hab
      simp only at hab ⊢
      rw [coeff_mk]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rw [h0, U_zero]; simp
      by_cases hb : b < k
      · rw [coeff_pow_low (by rw [coeff_mk, h0]) k b hb, coeff_pow_low U_zero k b hb]; simp
      have := ih b (by omega)
      have h1 := hp a (by omega)
      have h2 := hle a ha (by omega)
      rw [U_coeff a ha]
      exact ⟨mul_nonneg h1 this.1, mul_le_mul h2 this.2 this.1 (h1.trans h2)⟩
    exact ⟨Finset.sum_nonneg fun p hp => (key p hp).1, Finset.sum_le_sum fun p hp => (key p hp).2⟩

lemma crude (h : Seq φ) : ∀ n, 1 ≤ n → 0 < φ n ∧ φ n ≤ uu n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  rcases lt_or_ge n 3 with h3 | h3
  · interval_cases n
    · rw [h.h1, uu_one]; norm_num
    · rw [h.h2, uu_two]; norm_num
  have hp : ∀ m, m ≤ n-1 → 0 ≤ φ m := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [h.h0]
    · exact (ih m (by omega) hm0).1.le
  have hle : ∀ m, 1 ≤ m → m ≤ n-1 → φ m ≤ uu m := fun m h1 h2 => (ih m (by omega) h1).2
  have hr := h.hr n h3
  have hc : ∀ k ∈ Ico 2 n, 0 ≤ coeff n ((mk φ)^k) ∧ coeff n ((mk φ)^k) ≤ coeff n (U^k) := by
    intro k hk; rw [mem_Ico] at hk
    exact pow_coeff_le (n-1) h.h0 hp hle k n (by omega)
  constructor
  · have hpos : 0 < ∑ k ∈ Ico 2 n, φ k * coeff n ((mk φ)^k) := by
      apply Finset.sum_pos'
      · intro k hk
        have := hc k hk
        rw [mem_Ico] at hk
        exact mul_nonneg (hp k (by omega)) this.1
      · refine ⟨2, by rw [mem_Ico]; omega, ?_⟩
        rw [h.h2, one_mul, pow_two, coeff_mul]
        apply Finset.sum_pos'
        · rintro ⟨a, b⟩ hab
          rw [HasAntidiagonal.mem_antidiagonal] at hab
          simp only [coeff_mk] at hab ⊢
          rcases Nat.eq_zero_or_pos a with rfl | ha
          · rw [h.h0]; simp
          rcases Nat.eq_zero_or_pos b with rfl | hb
          · rw [h.h0]; simp
          exact mul_nonneg (hp a (by omega)) (hp b (by omega))
        · refine ⟨(1, n-1), by rw [HasAntidiagonal.mem_antidiagonal]; simp; omega, ?_⟩
          simp only [coeff_mk]
          rw [h.h1, one_mul]
          exact (ih (n-1) (by omega) (by omega)).1
    linarith
  · have : ∑ k ∈ Ico 2 n, φ k * coeff n ((mk φ)^k) ≤ T n := by
      apply Finset.sum_le_sum
      intro k hk
      have h1 := hc k hk
      rw [mem_Ico] at hk
      exact mul_le_mul (hle k (by omega) (by omega)) h1.2 h1.1 (uu_pos k).le
    have := T_le n h3
    linarith

lemma crude2 (h : Seq φ) (k : ℕ) (hk : 1 ≤ k) : φ k ≤ 25/16 * ((k-1).factorial : ℝ) * (4/5)^k := by
  refine (crude h k hk).2.trans ?_
  rcases hk.eq_or_lt with rfl | h2
  · rw [uu_one]; norm_num
  · obtain ⟨p, rfl⟩ : ∃ p, k = p + 2 := ⟨k-2, by omega⟩
    rw [uu, show p + 2 - 2 = p by omega, pow_add]
    apply le_of_eq; ring

lemma phi_nn (h : Seq φ) : Nn (mk φ) := fun n => by
  rw [coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h.h0]
  · exact (crude h n hn).1.le

lemma phi3 (h : Seq φ) : φ 3 = 2/7 := by
  have := h.hr 3 le_rfl
  have e : Ico 2 3 = {2} := by decide
  rw [e, Finset.sum_singleton, h.h2, pow_two, coeff_mul] at this
  simp only [coeff_mk, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_cons, Finset.sum_map, Finset.map_cons] at this
  simp [h.h0, h.h1, h.h2] at this
  linarith

end OMA.A293456.PSL
end SecQ

section SecA
open Finset PowerSeries

namespace OMA.A293456.PSL

lemma geo_bd (p : ℕ) (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : ∃ K : ℝ, 0 < K ∧ ∀ s : Finset ℕ, ∑ m ∈ s, (m:ℝ)^p * r^m ≤ K := by
  have hs : Summable (fun m : ℕ => (m:ℝ)^p * r^m) :=
    summable_pow_mul_geometric_of_norm_lt_one p (by rw [Real.norm_of_nonneg h0]; exact h1)
  refine ⟨∑' m : ℕ, (m:ℝ)^p * r^m + 1, ?_, fun s => ?_⟩
  · have : 0 ≤ ∑' m : ℕ, (m:ℝ)^p * r^m := tsum_nonneg (fun m => by positivity)
    linarith
  · have := hs.sum_le_tsum s (fun m _ => by positivity); linarith

lemma fact_le (m : ℕ) (hm : 1 ≤ m) : (m.factorial : ℝ) ≤ Real.exp 1 * m * (m / Real.exp 1)^m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm0 : (0:ℝ) < m := by exact_mod_cast hm
    have he := Real.exp_pos 1
    rw [Nat.factorial_succ]
    push_cast
    have h1 : Real.exp 1 ≤ (1 + 1/(m:ℝ))^(m+1) := by
      have : 1 / ((m:ℝ)+1) ≤ Real.log (1 + 1/m) := by
        have := Real.one_sub_inv_le_log_of_pos (by positivity : (0:ℝ) < 1 + 1/m)
        have e : 1 - (1 + 1/(m:ℝ))⁻¹ = 1 / ((m:ℝ)+1) := by field_simp; ring
        linarith
      have h2 : 1 ≤ ((m:ℝ)+1) * Real.log (1 + 1/m) := by
        have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ m+1)
        rwa [mul_one_div_cancel (by positivity)] at this
      calc Real.exp 1 ≤ Real.exp (((m:ℝ)+1) * Real.log (1 + 1/m)) := Real.exp_le_exp.mpr h2
        _ = _ := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by positivity)]
          exact_mod_cast Real.rpow_natCast _ _
    have h3 : Real.exp 1 * (m:ℝ)^(m+1) ≤ ((m:ℝ)+1)^(m+1) := by
      have : (1 + 1/(m:ℝ))^(m+1) * (m:ℝ)^(m+1) = ((m:ℝ)+1)^(m+1) := by
        rw [← mul_pow]; congr 1; field_simp
      rw [← this]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc ((m:ℝ)+1) * m.factorial ≤ (m+1) * (Real.exp 1 * m * (m / Real.exp 1)^m) := by gcongr
      _ = (m+1) * (Real.exp 1 * (m:ℝ)^(m+1)) / Real.exp 1 ^ m := by rw [div_pow, pow_succ]; field_simp
      _ ≤ (m+1) * ((m:ℝ)+1)^(m+1) / Real.exp 1 ^ m := by gcongr
      _ = _ := by rw [div_pow, pow_succ (Real.exp 1)]; field_simp

lemma fact_ge (m : ℕ) : (m:ℝ)^m ≤ Real.exp 1 ^ m * m.factorial := by
  have := Real.pow_div_factorial_le_exp (m:ℝ) (by positivity) m
  rw [div_le_iff₀ (by positivity)] at this
  rwa [← Real.exp_nat_mul, mul_one]

lemma e_lt : Real.exp 1 < 2.7183 := by have := Real.exp_one_lt_d9; linarith
lemma e_gt : 2.718 < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith

/-- `m! x^m` with `x = t/N`. -/
lemma fact_x (m N : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    (m.factorial : ℝ) * ((5/2)/N)^m ≤ Real.exp 1 * m * ((5/2)/Real.exp 1)^m * (m/N)^m := by
  have h := mul_le_mul_of_nonneg_right (fact_le m hm) (by positivity : (0:ℝ) ≤ ((5/2)/N)^m)
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc, mul_assoc _ _ ((m/(N:ℝ))^m), ← mul_pow, ← mul_pow]
  congr 2
  have := Real.exp_pos 1
  have : (0:ℝ) < N := by exact_mod_cast hN
  field_simp

lemma th0 : (0:ℝ) ≤ (5/2)/Real.exp 1 := by positivity
lemma th1 : (5/2)/Real.exp 1 < 1 := by
  rw [div_lt_one (Real.exp_pos 1)]; have := e_gt; linarith

lemma sumU (p0 q : ℕ) (hp : q ≤ p0) (hp1 : 1 ≤ p0) : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N →
    ∑ m ∈ Ico p0 N, (m.factorial : ℝ) * ((5/2)/N)^m ≤ K / N^q := by
  obtain ⟨K, hK, hb⟩ := geo_bd (q+1) _ th0 th1
  refine ⟨Real.exp 1 * K, by positivity, fun N hN => ?_⟩
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  calc _ ≤ ∑ m ∈ Ico p0 N, Real.exp 1 / N^q * ((m:ℝ)^(q+1) * ((5/2)/Real.exp 1)^m) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [mem_Ico] at hm
        refine (fact_x m N (by omega) hN).trans ?_
        have h1 : ((m:ℝ)/N)^m ≤ ((m:ℝ)/N)^q := by
          apply pow_le_pow_of_le_one (by positivity) _ (by omega)
          rw [div_le_one hN0]; exact_mod_cast hm.2.le
        calc _ ≤ Real.exp 1 * m * ((5/2)/Real.exp 1)^m * ((m:ℝ)/N)^q := by
              apply mul_le_mul_of_nonneg_left h1; positivity
          _ = _ := by rw [div_pow]; ring
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left (hb (Ico p0 N)) (by positivity : 0 ≤ Real.exp 1 / (N:ℝ)^q)
        calc _ ≤ _ := this
          _ = _ := by ring

variable {φ : ℕ → ℝ}

lemma sum_phi (h : Seq φ) : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
    ∑ a ∈ range (N+1), coeff a (mk φ) * ((25/8)/(N:ℝ))^a ≤ ((25/8)/(N:ℝ)) * (1 + c/N) := by
  obtain ⟨K, hK, hb⟩ := sumU 1 1 le_rfl le_rfl
  refine ⟨5/4 * K, by positivity, fun N hN => ?_⟩
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  set x : ℝ := (25/8)/N with hx
  rw [Finset.sum_range_succ']
  simp only [coeff_mk, h.h0, zero_mul, add_zero]
  have hz : 4/5 * x = (5/2)/N := by rw [hx]; ring
  calc _ ≤ ∑ m ∈ range N, (if m = 0 then 1 else 5/4 * ((m.factorial : ℝ) * (4/5*x)^m)) * x := by
        apply Finset.sum_le_sum
        intro m _
        split_ifs with hm
        · subst hm; simp [h.h1]
        · have := crude2 h (m+1) (by omega)
          rw [Nat.add_sub_cancel] at this
          calc φ (m+1) * x^(m+1) ≤ (25/16 * (m.factorial : ℝ) * (4/5)^(m+1)) * x^(m+1) := by gcongr
            _ = _ := by rw [mul_pow]; ring
    _ = x * (1 + 5/4 * ∑ m ∈ Ico 1 N, (m.factorial : ℝ) * (4/5*x)^m) := by
        rw [← Finset.sum_mul, mul_comm, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN, if_pos rfl, Finset.mul_sum]
        congr 2
        apply Finset.sum_congr rfl
        intro m hm
        rw [mem_Ico] at hm
        rw [if_neg (by omega)]
    _ ≤ _ := by
        have := hb N hN
        rw [pow_one, ← hz] at this
        rw [mul_div_assoc]
        gcongr

/-- the remainder `φ - x - x^2 - 2x^3/7` -/
noncomputable def rem (φ : ℕ → ℝ) : ℝ⟦X⟧ := mk fun m => if 4 ≤ m then φ m else 0
noncomputable def bb : ℝ⟦X⟧ := X + X^2
noncomputable def cc : ℝ⟦X⟧ := mk fun m => if m = 3 then (2/7:ℝ) else 0

lemma cc_eq : cc = C (2/7:ℝ) * X^3 := by
  ext n; simp [cc, coeff_C_mul, coeff_X_pow]
lemma bb_nn : Nn bb := fun n => by
  simp only [bb, map_add, coeff_X, coeff_X_pow]; split_ifs <;> norm_num
lemma cc_nn : Nn cc := fun n => by simp only [cc, coeff_mk]; split_ifs <;> norm_num
lemma rem_nn (h : Seq φ) : Nn (rem φ) := fun n => by
  simp only [rem, coeff_mk]; split_ifs with h4
  · exact (crude h n (by omega)).1.le
  · exact le_rfl
lemma phi_eq (h : Seq φ) : mk φ = bb + cc + rem φ := by
  ext n
  simp only [bb, cc, rem, map_add, coeff_mk, coeff_X, coeff_X_pow]
  rcases n with _ | _ | _ | _ | n
  · simp [h.h0]
  · simp [h.h1]
  · simp [h.h2]
  · simp [phi3 h]
  · simp

lemma sum_rem (h : Seq φ) : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
    ∑ a ∈ range (N+1), coeff a (rem φ) * ((25/8)/(N:ℝ))^a ≤ ((25/8)/(N:ℝ)) * (c/N^3) := by
  obtain ⟨K, hK, hb⟩ := sumU 3 3 le_rfl (by norm_num)
  refine ⟨5/4 * K, by positivity, fun N hN => ?_⟩
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  set x : ℝ := (25/8)/N with hx
  have hx0 : 0 < x := by positivity
  have hz : 4/5 * x = (5/2)/N := by rw [hx]; ring
  rw [Finset.sum_range_succ']
  have e0 : coeff 0 (rem φ) * x^0 = 0 := by simp [rem]
  rw [e0, add_zero]
  calc _ ≤ ∑ m ∈ range N, (if m ∈ Ico 3 N then 5/4 * ((m.factorial : ℝ) * (4/5*x)^m) * x else 0) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [mem_range] at hm
        simp only [rem, coeff_mk]
        by_cases h3 : 3 ≤ m
        · rw [if_pos (by omega), if_pos (by rw [mem_Ico]; omega)]
          have := crude2 h (m+1) (by omega)
          rw [Nat.add_sub_cancel] at this
          calc φ (m+1) * x^(m+1) ≤ (25/16 * (m.factorial : ℝ) * (4/5)^(m+1)) * x^(m+1) := by gcongr
            _ = _ := by rw [mul_pow]; ring
        · rw [if_neg (by omega), if_neg (by rw [mem_Ico]; omega)]; simp
    _ = x * (5/4 * ∑ m ∈ Ico 3 N, (m.factorial : ℝ) * (4/5*x)^m) := by
        rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm, ← Finset.mul_sum]
        congr 3
        ext m; simp only [Finset.mem_filter, mem_range, mem_Ico]; omega
    _ ≤ _ := by
        have := hb N hN
        rw [← hz] at this
        rw [mul_div_assoc]
        gcongr

/-- power bound -/
lemma one_add_pow_le (c : ℝ) (hc : 0 < c) (N k : ℕ) (hN : 1 ≤ N) (hk : k ≤ 2 * N) :
    (1 + c / N)^k ≤ Real.exp (2 * c) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  calc (1 + c / N)^k ≤ (Real.exp (c/N))^k := by
        gcongr; have := Real.add_one_le_exp (c/(N:ℝ)); linarith
    _ = Real.exp (k * (c / N)) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have : (k:ℝ) ≤ 2 * N := by exact_mod_cast hk
        rw [← mul_div_assoc, div_le_iff₀ hN0]
        nlinarith

/-- sigma -/
noncomputable def sg (L α : ℝ) (n : ℕ) : ℝ := (∏ i ∈ Ico 3 (n+1), ((i:ℝ) - α)) / L^n

structure Par (L α : ℝ) : Prop where
  hL1 : 1 < L
  hL2 : L < 2.1
  ha1 : 1 ≤ α
  ha2 : α ≤ 9/4
  heL : Real.exp L = 8
  hα : α = 3/4 + 5/7*L

variable {L α : ℝ}

lemma sg_succ (h : Par L α) (n : ℕ) (hn : 2 ≤ n) : sg L α (n+1) = sg L α n * ((n+1:ℕ) - α) / L := by
  rw [sg, sg, Finset.prod_Ico_succ_top (by omega), pow_succ]
  have := h.hL1
  field_simp

lemma sg_pos (h : Par L α) (n : ℕ) : 0 < sg L α n := by
  apply div_pos
  · apply Finset.prod_pos
    intro i hi
    rw [mem_Ico] at hi
    have : (3:ℝ) ≤ i := by exact_mod_cast hi.1
    have := h.ha2; linarith
  · have := h.hL1; positivity

lemma sg_ratio0 (h : Par L α) (k n : ℕ) (hk : 3 ≤ k) (hkn : k ≤ n) :
    sg L α k * ((n-2).factorial : ℝ) * ((k:ℝ)-2) ≤ sg L α n * L^(n-k) * ((k-2).factorial : ℝ) * ((n:ℝ)-2) := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hL := h.hL1
    rw [sg_succ h n (by omega), show n + 1 - k = (n-k) + 1 by omega, pow_succ]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
    rw [show m + 2 + 1 - 2 = m + 1 by omega, Nat.factorial_succ]
    rw [show m + 2 - 2 = m by omega] at ih
    push_cast at ih ⊢
    have e : sg L α (m+2) * ((m:ℝ) + 2 + 1 - α) / L * (L^(m+2-k) * L) * ((k-2).factorial:ℝ) * ((m:ℝ)+2+1-2)
      = ((m:ℝ)+1) * (((m:ℝ) + 2 + 1 - α) * (sg L α (m+2) * L^(m+2-k) * ((k-2).factorial:ℝ))) := by field_simp; ring
    rw [e]
    have h2 := h.ha2
    have hp : 0 ≤ sg L α (m+2) * L^(m+2-k) * ((k-2).factorial:ℝ) := by
      have := sg_pos h (m+2); positivity
    calc _ = ((m:ℝ)+1) * (sg L α k * m.factorial * ((k:ℝ)-2)) := by ring
      _ ≤ ((m:ℝ)+1) * (sg L α (m+2) * L^(m+2-k) * ((k-2).factorial:ℝ) * ((m:ℝ)+2-2)) := by gcongr
      _ = ((m:ℝ)+1) * ((m:ℝ) * (sg L α (m+2) * L^(m+2-k) * ((k-2).factorial:ℝ))) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hp; linarith

lemma sg_ratio (h : Par L α) (k n : ℕ) (hn : 10 ≤ n) (hk : n ≤ 2 * k) (hkn : k ≤ n) :
    sg L α k * ((n-2).factorial : ℝ) ≤ 3 * (sg L α n * L^(n-k) * ((k-2).factorial : ℝ)) := by
  have h0 := sg_ratio0 h k n (by omega) hkn
  have hL := h.hL1
  have hp : 0 ≤ sg L α n * L^(n-k) * ((k-2).factorial:ℝ) := by
    have := sg_pos h n; positivity
  have hk' : (n:ℝ) ≤ 2 * k := by exact_mod_cast hk
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hk2 : (0:ℝ) < k - 2 := by linarith
  have : sg L α n * L^(n-k) * ((k-2).factorial : ℝ) * ((n:ℝ)-2) ≤ sg L α n * L^(n-k) * ((k-2).factorial : ℝ) * (3 * ((k:ℝ)-2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hp
  refine le_of_mul_le_mul_right ?_ hk2
  linarith

end OMA.A293456.PSL
end SecA

section SecB
open Finset PowerSeries

namespace OMA.A293456.PSL
variable {φ : ℕ → ℝ} {L α : ℝ}

noncomputable def AA (k n : ℕ) : ℝ := coeff n (bb^k) + k * coeff n (cc * bb^(k-1))

lemma AA_nn (k n : ℕ) : 0 ≤ AA k n :=
  add_nonneg (bb_nn.pow k n) (mul_nonneg (by positivity) ((cc_nn.mul (bb_nn.pow _)) n))

lemma fact_prod (N k n : ℕ) (hN : 8 ≤ N) (hk : 2 ≤ k) (hkn : k ≤ n) (h1 : N ≤ k + 3) (h2 : n - k ≤ N) :
    ((k-2).factorial : ℝ) * (N:ℝ)^(n-k) ≤ Real.exp 8 * ((n-2).factorial : ℝ) := by
  have hN0 : (8:ℝ) ≤ N := by exact_mod_cast hN
  have key : ∀ j, ((k-2).factorial : ℝ) * ((N:ℝ)-4)^j ≤ ((k+j-2).factorial : ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show k + (j+1) - 2 = (k + j - 2) + 1 by omega, Nat.factorial_succ, pow_succ]
      have : (N:ℝ) - 4 ≤ ((k+j-2+1:ℕ):ℝ) := by
        have : (N:ℝ) ≤ ((k+j-2+1+4:ℕ):ℝ) := by exact_mod_cast (by omega)
        push_cast at this ⊢; linarith
      push_cast at this ⊢
      calc _ = ((N:ℝ)-4) * (((k-2).factorial : ℝ) * ((N:ℝ)-4)^j) := by ring
        _ ≤ ((N:ℝ)-4) * ((k+j-2).factorial : ℝ) := by apply mul_le_mul_of_nonneg_left ih; linarith
        _ ≤ _ := by apply mul_le_mul_of_nonneg_right this; positivity
  have h3 := key (n-k)
  rw [show k + (n-k) - 2 = n - 2 by omega] at h3
  have h4 : (N:ℝ)^(n-k) ≤ Real.exp 8 * ((N:ℝ)-4)^(n-k) := by
    have e : (N:ℝ) = (1 + 4/((N:ℝ)-4)) * (N-4) := by
      have : (N:ℝ) - 4 ≠ 0 := by linarith
      field_simp; ring
    have hp : (0:ℝ) < N - 4 := by linarith
    calc (N:ℝ)^(n-k) = (1 + 4/((N:ℝ)-4))^(n-k) * ((N:ℝ)-4)^(n-k) := by rw [← mul_pow, ← e]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (1 + 4/((N:ℝ)-4))^(n-k) ≤ (Real.exp (4/((N:ℝ)-4)))^(n-k) := by
              gcongr; have := Real.add_one_le_exp (4/((N:ℝ)-4)); linarith
          _ = Real.exp ((n-k:ℕ) * (4/((N:ℝ)-4))) := by rw [← Real.exp_nat_mul]
          _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            have : ((n-k:ℕ):ℝ) ≤ N := by exact_mod_cast h2
            rw [← mul_div_assoc, div_le_iff₀ hp]
            linarith
  calc _ ≤ ((k-2).factorial : ℝ) * (Real.exp 8 * ((N:ℝ)-4)^(n-k)) := by gcongr
    _ = Real.exp 8 * (((k-2).factorial : ℝ) * ((N:ℝ)-4)^(n-k)) := by ring
    _ ≤ _ := by gcongr

/-- near-diagonal part -/
lemma part1 (h : Seq φ) (hp : Par L α) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 10 ≤ n → ∀ M : ℝ,
    (∀ k, 1 ≤ k → k < n → φ k ≤ M * sg L α k) →
    ∑ k ∈ Ico (n - n/2) n, φ k * coeff n ((mk φ)^k) ≤
      ∑ k ∈ Ico (n - n/2) n, φ k * AA k n + C / (n:ℝ)^2 * (M * sg L α n) := by
  obtain ⟨c1, hc1, hS⟩ := sum_phi h
  obtain ⟨c3, hc3, hT⟩ := sum_rem h
  have hL := hp.hL1
  obtain ⟨K, hK, hgeo⟩ := geo_bd 0 (L / (25/8)) (by positivity) (by rw [div_lt_one (by norm_num)]; have := hp.hL2; linarith)
  set E := Real.exp (2*c1) with hE
  have hEp : 0 < E := Real.exp_pos _
  set D := (100 + 2 * c3) * E * (3 * Real.exp 8) with hD
  refine ⟨4 * D * K, by positivity, fun n hn M hM => ?_⟩
  have hn0 : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hM0 : 0 < M := by
    have h1 := hM 1 le_rfl (by omega)
    rw [h.h1] at h1
    have := sg_pos hp 1
    by_contra hcon
    push Not at hcon
    nlinarith
  set N := n/2 + 3 with hN
  have hN8 : 8 ≤ N := by omega
  have hNr : (8:ℝ) ≤ N := by exact_mod_cast hN8
  have hNn : (n:ℝ) ≤ 2 * N := by exact_mod_cast (by omega : n ≤ 2 * N)
  set x : ℝ := (25/8)/N with hx
  have hx0 : 0 < x := by positivity
  set Sx := x * (1 + c1/N) with hSx
  have hSN := hS N (by omega)
  have hTN := hT N (by omega)
  have hS4 : ∑ a ∈ range (N+1), coeff a (cc^2) * x^a ≤ (4/49) * x^6 := by
    have e : cc^2 = C (4/49:ℝ) * X^6 := by
      rw [cc_eq, mul_pow, ← map_pow, ← pow_mul]; norm_num
    rw [e]
    simp only [coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single 6]
    · simp
    · intro b _ hb; simp [hb]
    · intro hb; exact absurd (by rw [mem_range]; omega) hb
  have hm0 : coeff 0 (mk φ) = 0 := by rw [coeff_mk, h.h0]
  have main : ∀ k ∈ Ico (n - n/2) n, φ k * coeff n ((mk φ)^k) ≤ φ k * AA k n +
      (D / (N:ℝ)^2 * (M * sg L α n)) * ((n-k:ℕ):ℝ)^0 * (L/(25/8))^(n-k) := by
    intro k hk
    rw [mem_Ico] at hk
    have hk2 : 2 ≤ k := by omega
    have ex := expand_up bb_nn cc_nn (rem_nn h) (phi_eq h) k n hk2
    have u1 := chernoff2 (phi_nn h) hm0 (cc_nn.pow 2) (by simp [cc]) hx0 N hSN hS4 (k-2) n (by omega)
    have u2 := chernoff2 (phi_nn h) hm0 (rem_nn h) (by simp [rem]) hx0 N hSN hTN (k-1) n (by omega)
    have p1 : Sx^(k-2) ≤ x^(k-2) * E := by
      rw [hSx, mul_pow]; exact mul_le_mul_of_nonneg_left (one_add_pow_le c1 hc1 N _ (by omega) (by omega)) (by positivity)
    have p2 : Sx^(k-1) ≤ x^(k-1) * E := by
      rw [hSx, mul_pow]; exact mul_le_mul_of_nonneg_left (one_add_pow_le c1 hc1 N _ (by omega) (by omega)) (by positivity)
    have hkn : (k:ℝ) ≤ 2 * N := by
      have : (k:ℝ) ≤ n := by exact_mod_cast hk.2.le
      linarith
    have v1 : (k:ℝ)^2 * coeff n (cc^2 * (mk φ)^(k-2)) * x^n ≤ 100 * E / (N:ℝ)^2 * x^k := by
      calc _ = (k:ℝ)^2 * (coeff n (cc^2 * (mk φ)^(k-2)) * x^n) := by ring
        _ ≤ (2 * N)^2 * ((4/49) * x^6 * (x^(k-2) * E)) := by
            have a1 : 0 ≤ coeff n (cc^2 * (mk φ)^(k-2)) * x^n :=
              mul_nonneg (((cc_nn.pow 2).mul ((phi_nn h).pow _)) n) (by positivity)
            have a2 : coeff n (cc^2 * (mk φ)^(k-2)) * x^n ≤ (4/49) * x^6 * (x^(k-2) * E) :=
              u1.trans (mul_le_mul_of_nonneg_left p1 (by positivity))
            have a3 : (k:ℝ)^2 ≤ (2*N)^2 := by gcongr
            exact mul_le_mul a3 a2 a1 (by positivity)
        _ = 16/49 * ((N:ℝ)^2 * x^4) * E * x^k := by
            have : x^k = x^(k-2) * x^2 := by rw [← pow_add]; congr 1; omega
            rw [this]; ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have : (16/49:ℝ) * ((N:ℝ)^2 * x^4) = (16/49 * (25/8)^4) / (N:ℝ)^2 := by rw [hx]; field_simp
            rw [this, div_mul_eq_mul_div]
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith
    have v2 : (k:ℝ) * coeff n (rem φ * (mk φ)^(k-1)) * x^n ≤ 2 * c3 * E / (N:ℝ)^2 * x^k := by
      calc _ = (k:ℝ) * (coeff n (rem φ * (mk φ)^(k-1)) * x^n) := by ring
        _ ≤ (2 * N) * (x * (c3 / (N:ℝ)^3) * (x^(k-1) * E)) := by
            have a1 : 0 ≤ coeff n (rem φ * (mk φ)^(k-1)) * x^n :=
              mul_nonneg (((rem_nn h).mul ((phi_nn h).pow _)) n) (by positivity)
            have a2 : coeff n (rem φ * (mk φ)^(k-1)) * x^n ≤ x * (c3 / (N:ℝ)^3) * (x^(k-1) * E) :=
              u2.trans (mul_le_mul_of_nonneg_left p2 (by positivity))
            exact mul_le_mul hkn a2 a1 (by positivity)
        _ = _ := by
            have : x^k = x * x^(k-1) := by rw [← pow_succ']; congr 1; omega
            rw [this]; field_simp
    have hxn : 0 < x^n := by positivity
    have v3 : (k:ℝ)^2 * coeff n (cc^2 * (mk φ)^(k-2)) + (k:ℝ) * coeff n (rem φ * (mk φ)^(k-1)) ≤
        (100 + 2 * c3) * E / (N:ℝ)^2 * (x^k / x^n) := by
      rw [← mul_div_assoc, le_div_iff₀ hxn]
      calc _ = (k:ℝ)^2 * coeff n (cc^2 * (mk φ)^(k-2)) * x^n + (k:ℝ) * coeff n (rem φ * (mk φ)^(k-1)) * x^n := by ring
        _ ≤ 100 * E / (N:ℝ)^2 * x^k + 2 * c3 * E / (N:ℝ)^2 * x^k := add_le_add v1 v2
        _ = _ := by ring
    have v4 : x^k / x^n = (N:ℝ)^(n-k) / (25/8)^(n-k) := by
      have : x^n = x^k * x^(n-k) := by rw [← pow_add]; congr 1; omega
      rw [this, div_mul_eq_div_div, div_self (by positivity), hx, div_pow (25/8) (N:ℝ), one_div_div]
    have hphi0 := (crude h k (by omega)).1.le
    have hphi := hM k (by omega) hk.2
    have v5 : sg L α k * (N:ℝ)^(n-k) ≤ 3 * Real.exp 8 * (sg L α n * L^(n-k)) := by
      have r := sg_ratio hp k n hn (by omega) hk.2.le
      have f := fact_prod N k n hN8 hk2 hk.2.le (by omega) (by omega)
      have hF : 0 < ((n-2).factorial : ℝ) := by positivity
      have s1 := sg_pos hp n
      have hmul : sg L α k * (N:ℝ)^(n-k) * ((n-2).factorial:ℝ) ≤ 3 * Real.exp 8 * (sg L α n * L^(n-k)) * ((n-2).factorial:ℝ) := by
        calc _ = (sg L α k * ((n-2).factorial:ℝ)) * (N:ℝ)^(n-k) := by ring
          _ ≤ (3 * (sg L α n * L^(n-k) * ((k-2).factorial : ℝ))) * (N:ℝ)^(n-k) := by gcongr
          _ = 3 * (sg L α n * L^(n-k)) * (((k-2).factorial : ℝ) * (N:ℝ)^(n-k)) := by ring
          _ ≤ 3 * (sg L α n * L^(n-k)) * (Real.exp 8 * ((n-2).factorial : ℝ)) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right hmul hF
    calc φ k * coeff n ((mk φ)^k) ≤ φ k * (AA k n + ((k:ℝ)^2 * coeff n (cc^2 * (mk φ)^(k-2)) + (k:ℝ) * coeff n (rem φ * (mk φ)^(k-1)))) := by
          apply mul_le_mul_of_nonneg_left _ hphi0
          rw [AA]; linarith
      _ ≤ φ k * AA k n + (M * sg L α k) * ((100 + 2 * c3) * E / (N:ℝ)^2 * ((N:ℝ)^(n-k) / (25/8)^(n-k))) := by
          rw [mul_add, ← v4]
          apply add_le_add le_rfl
          refine (mul_le_mul_of_nonneg_left v3 hphi0).trans ?_
          apply mul_le_mul_of_nonneg_right hphi (by positivity)
      _ = φ k * AA k n + (M * ((100 + 2 * c3) * E / (N:ℝ)^2) / (25/8)^(n-k)) * (sg L α k * (N:ℝ)^(n-k)) := by ring
      _ ≤ φ k * AA k n + (M * ((100 + 2 * c3) * E / (N:ℝ)^2) / (25/8)^(n-k)) * (3 * Real.exp 8 * (sg L α n * L^(n-k))) := by
          gcongr
      _ = _ := by rw [hD, pow_zero, div_pow L (25/8)]; generalize ((25:ℝ)/8)^(n-k) = y; ring
  refine (Finset.sum_le_sum main).trans ?_
  rw [Finset.sum_add_distrib]
  apply add_le_add le_rfl
  have e1 : ∑ k ∈ Ico (n - n/2) n, (D / (N:ℝ)^2 * (M * sg L α n)) * ((n-k:ℕ):ℝ)^0 * (L/(25/8))^(n-k) =
      (D / (N:ℝ)^2 * (M * sg L α n)) * ∑ j ∈ Icc 1 (n/2), (j:ℝ)^0 * (L/(25/8))^j := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij' (fun k _ => n - k) (fun j _ => n - j)
    all_goals (intros; (try simp only [Finset.mem_Icc, Finset.mem_Ico] at *); (first | omega | ring))
  rw [e1]
  have hsg := sg_pos hp n
  calc _ ≤ (D / (N:ℝ)^2 * (M * sg L α n)) * K := by
        apply mul_le_mul_of_nonneg_left (hgeo _)
        positivity
    _ ≤ (4 * D / (n:ℝ)^2 * (M * sg L α n)) * K := by
        have : D / (N:ℝ)^2 ≤ 4 * D / (n:ℝ)^2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (n:ℝ)^2 ≤ (2*N)^2 := by gcongr
          have hDp : 0 < D := by positivity
          nlinarith
        gcongr
    _ = _ := by ring

end OMA.A293456.PSL
end SecB

section SecC
open Finset PowerSeries

namespace OMA.A293456.PSL
variable {φ : ℕ → ℝ} {L α : ℝ}

lemma two_pow_le_choose (p q : ℕ) (h : 2 * p ≤ q) : 2^p ≤ q.choose p := by
  have : 2^p ≤ p.centralBinom := by
    induction p with
    | zero => simp
    | succ p ih =>
      have h1 := Nat.succ_mul_centralBinom_succ p
      have h2 := ih (by omega)
      have : (p+1) * 2^(p+1) ≤ (p+1) * (p+1).centralBinom := by
        rw [h1, pow_succ]; nlinarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
  exact this.trans (Nat.choose_le_choose p h)

lemma fact_split (n l : ℕ) (hl : 2 ≤ l) (hn : 2 * l + 2 ≤ n) :
    (l.factorial : ℝ) * ((n-l-2).factorial : ℝ) * (((n:ℝ)-2) * (n-3)) * 2^l ≤ 4 * (l:ℝ)^2 * ((n-2).factorial : ℝ) := by
  obtain ⟨p, rfl⟩ : ∃ p, l = p + 2 := ⟨l-2, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 4 := ⟨n-4, by omega⟩
  rw [show q + 4 - (p+2) - 2 = q - p by omega, show q + 4 - 2 = q + 1 + 1 by omega,
    Nat.factorial_succ (q+1), Nat.factorial_succ q, show p + 2 = p + 1 + 1 by omega, Nat.factorial_succ (p+1), Nat.factorial_succ p]
  have h1 := two_pow_le_choose p q (by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show p ≤ q by omega)
  have h3 : (2:ℝ)^p * (p.factorial : ℝ) * ((q-p).factorial : ℝ) ≤ (q.factorial : ℝ) := by
    rw [← h2]; push_cast
    have : (2:ℝ)^p ≤ (q.choose p : ℝ) := by exact_mod_cast h1
    gcongr
  push_cast
  have e : ((p:ℝ)+1+1) * ((p+1) * (p.factorial:ℝ)) * ((q-p).factorial:ℝ) * (((q:ℝ)+4-2) * (q+4-3)) * 2^(p+1+1)
    = 4 * ((p:ℝ)+2) * (p+1) * ((q+2) * (q+1)) * (2^p * (p.factorial:ℝ) * ((q-p).factorial:ℝ)) := by ring
  rw [e]
  calc _ ≤ 4 * ((p:ℝ)+2) * (p+1) * ((q+2) * (q+1)) * (q.factorial:ℝ) := by gcongr
    _ ≤ 4 * ((p:ℝ)+2) * (p+2) * ((q+2) * (q+1)) * (q.factorial:ℝ) := by gcongr; norm_num
    _ = _ := by ring

noncomputable def tr (N : ℕ) (φ : ℕ → ℝ) : ℝ⟦X⟧ := mk fun m => if m ≤ N then φ m else 0

lemma tr_nn (h : Seq φ) (N : ℕ) : Nn (tr N φ) := fun n => by
  simp only [tr, coeff_mk]; split_ifs
  · exact phi_nn h n |>.trans_eq (coeff_mk _ _)
  · exact le_rfl

lemma hi_coeff (N n : ℕ) : coeff n (mk φ - tr N φ) = if N < n then φ n else 0 := by
  simp only [map_sub, tr, coeff_mk]
  split_ifs <;> first | omega | simp

lemma hi_nn (h : Seq φ) (N : ℕ) : Nn (mk φ - tr N φ) := fun n => by
  rw [hi_coeff]; split_ifs
  · exact phi_nn h n |>.trans_eq (coeff_mk _ _)
  · exact le_rfl

lemma r_lt (hp : Par L α) : Real.exp 1 * L * (4/25) < 1 := by
  have := e_lt; have := hp.hL1; have := hp.hL2; have := Real.exp_pos 1
  nlinarith

/-- far part, no big entry -/
lemma part3 (h : Seq φ) (hp : Par L α) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 10 ≤ n → ∀ M : ℝ, φ 1 ≤ M * sg L α 1 →
    ∑ k ∈ Ico 2 (n - n/2), φ k * coeff n ((tr (n/2+3) φ)^k) ≤ C / (n:ℝ)^2 * (M * sg L α n) := by
  obtain ⟨c1, hc1, hS⟩ := sum_phi h
  have hL := hp.hL1
  have he := Real.exp_pos 1
  obtain ⟨K, hK, hgeo⟩ := geo_bd 7 (Real.exp 1 * L * (4/25)) (by positivity) (r_lt hp)
  set E := Real.exp (2*c1) with hE
  have hEp : 0 < E := Real.exp_pos _
  refine ⟨25/8 * (E * Real.exp 1 * Real.exp 6 * K), by positivity, fun n hn M hM1 => ?_⟩
  have hn0 : (10:ℝ) ≤ n := by exact_mod_cast hn
  set N := n/2 + 3 with hN
  have hNn : N ≤ n := by omega
  have hNr : (N:ℝ) ≤ n := by exact_mod_cast hNn
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set x : ℝ := (25/8)/N with hx
  have hx0 : 0 < x := by positivity
  have hSN := hS N (by omega)
  have hS' : ∀ m, ∑ a ∈ range (m+1), coeff a (tr N φ) * x^a ≤ x * (1 + c1/N) := by
    intro m
    refine le_trans ?_ hSN
    calc _ = ∑ a ∈ (range (m+1)).filter (· ≤ N), coeff a (mk φ) * x^a := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro a _
          simp only [tr, coeff_mk]; split_ifs <;> simp
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a; simp only [Finset.mem_filter, mem_range]; omega
          · intro a _ _; exact mul_nonneg (phi_nn h a) (by positivity)
  have hxn : 0 < x^n := by positivity
  have main : ∀ k ∈ Ico 2 (n - n/2), φ k * coeff n ((tr N φ)^k) ≤ 25/16 * (E * Real.exp 1 * N) / x^n := by
    intro k hk
    rw [mem_Ico] at hk
    have hkN : k ≤ N := by omega
    have u := chernoff0 (tr_nn h N) hx0 hS' k n
    have p1 : (x * (1 + c1/N))^k ≤ x^k * E := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (one_add_pow_le c1 hc1 N _ (by omega) (by omega)) (by positivity)
    have cr := crude h k (by omega)
    have f1 : φ k ≤ 25/16 * (k.factorial : ℝ) * (4/5)^k := by
      refine (crude2 h k (by omega)).trans ?_
      have : ((k-1).factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
      gcongr
    have hz : 4/5 * x = (5/2)/N := by rw [hx]; ring
    have f2 := fact_x k N (by omega) (by omega)
    have f3 : Real.exp 1 * k * ((5/2)/Real.exp 1)^k * ((k:ℝ)/N)^k ≤ Real.exp 1 * N := by
      have a1 : ((5/2)/Real.exp 1)^k ≤ 1 := pow_le_one₀ (by positivity) th1.le
      have hk' : (k:ℝ) ≤ N := by exact_mod_cast hkN
      have a2 : ((k:ℝ)/N)^k ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact hk')
      calc _ ≤ Real.exp 1 * N * 1 * 1 := by gcongr
        _ = _ := by ring
    rw [le_div_iff₀ hxn]
    calc φ k * coeff n ((tr N φ)^k) * x^n = φ k * (coeff n ((tr N φ)^k) * x^n) := by ring
      _ ≤ (25/16 * (k.factorial : ℝ) * (4/5)^k) * (x^k * E) := by
          apply mul_le_mul f1 (u.trans p1) (mul_nonneg ((tr_nn h N).pow k n) hxn.le) (by positivity)
      _ = 25/16 * (E * ((k.factorial : ℝ) * ((5/2)/N)^k)) := by rw [← hz, mul_pow]; ring
      _ ≤ 25/16 * (E * (Real.exp 1 * N)) := by
          have := mul_le_mul_of_nonneg_left (f2.trans f3) hEp.le
          linarith
      _ = _ := by ring
  refine (Finset.sum_le_sum main).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
  have hcard : ((n - n/2 - 2 : ℕ):ℝ) ≤ n := by exact_mod_cast (by omega)
  -- lower bound for M * sg n
  have s1 : sg L α 1 = 1 / L := by simp [sg]
  have s2 : sg L α 2 = 1 / L^2 := by simp [sg]
  have hML : L ≤ M := by
    rw [h.h1, s1] at hM1
    have : L * 1 ≤ L * (M * (1/L)) := mul_le_mul_of_nonneg_left hM1 (by linarith)
    have e : L * (M * (1/L)) = M := by field_simp
    linarith
  have low : ((n-2).factorial : ℝ) / L^n ≤ 2 * n * (M * sg L α n) := by
    have r := sg_ratio0 hp 3 n le_rfl (by omega)
    have s3 : sg L α 3 = (3 - α) / L^3 := by simp [sg]
    rw [s3] at r
    norm_num at r
    have ha := hp.ha2
    have hsg := sg_pos hp n
    rw [div_le_iff₀ (by positivity)]
    have e : L^n = L^(n-3) * L^3 := by rw [← pow_add]; congr 1; omega
    have r2 : (3 - α) * ((n-2).factorial : ℝ) ≤ sg L α n * L^(n-3) * (n - 2) * L^3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at r; linarith
    rw [e]
    have hM1 : 1 ≤ M := by linarith
    have hF : (0:ℝ) < (n-2).factorial := by positivity
    have r3 : ((n-2).factorial : ℝ) ≤ 2 * ((3 - α) * ((n-2).factorial : ℝ)) := by nlinarith
    have hq : 0 ≤ sg L α n * L^(n-3) * L^3 := by positivity
    calc ((n-2).factorial : ℝ) ≤ 2 * (sg L α n * L^(n-3) * (n - 2) * L^3) := by linarith
      _ = 2 * (n - 2) * (sg L α n * L^(n-3) * L^3) := by ring
      _ ≤ 2 * n * (sg L α n * L^(n-3) * L^3) := by apply mul_le_mul_of_nonneg_right _ hq; linarith
      _ ≤ M * (2 * n * (sg L α n * L^(n-3) * L^3)) := le_mul_of_one_le_left (by positivity) hM1
      _ = _ := by ring
  have hxi : 1 / x^n ≤ Real.exp 6 * (n:ℝ)^n * (4/25)^n := by
    have : (N:ℝ) ≤ (n/2) * (1 + 6/n) := by
      have : (2*N:ℝ) ≤ n + 6 := by exact_mod_cast (by omega : 2 * N ≤ n + 6)
      have e : ((n:ℝ)/2) * (1 + 6/n) = (n+6)/2 := by field_simp
      rw [e]; linarith
    rw [hx, div_pow, one_div_div]
    calc (N:ℝ)^n / (25/8)^n ≤ ((n/2) * (1 + 6/(n:ℝ)))^n / (25/8)^n := by gcongr
      _ = (1 + 6/(n:ℝ))^n * (n:ℝ)^n * (4/25)^n := by
          rw [← div_pow, ← mul_pow, ← mul_pow]; congr 1; ring
      _ ≤ _ := by
          gcongr
          calc (1 + 6/(n:ℝ))^n ≤ (Real.exp (6/n))^n := by
                gcongr; have := Real.add_one_le_exp (6/(n:ℝ)); linarith
            _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hnn : (n:ℝ)^n ≤ Real.exp 1^n * ((n:ℝ)^2 * ((n-2).factorial : ℝ)) := by
    refine (fact_ge n).trans ?_
    gcongr
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
    rw [show m + 2 - 2 = m by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have : (0:ℝ) < m.factorial := by positivity
    have : 0 ≤ (m:ℝ) := by positivity
    nlinarith
  have hg1 : (n:ℝ)^7 * (Real.exp 1 * L * (4/25))^n ≤ K := by simpa using hgeo {n}
  calc ((n - n/2 - 2 : ℕ):ℝ) * (25/16 * (E * Real.exp 1 * N) / x^n) ≤ n * (25/16 * (E * Real.exp 1 * n) * (Real.exp 6 * (Real.exp 1^n * ((n:ℝ)^2 * ((n-2).factorial : ℝ))) * (4/25)^n)) := by
        rw [div_eq_mul_one_div _ (x^n)]
        have : 1 / x^n ≤ Real.exp 6 * (Real.exp 1^n * ((n:ℝ)^2 * ((n-2).factorial : ℝ))) * (4/25)^n := by
          refine hxi.trans ?_; gcongr
        gcongr
    _ = 25/16 * (E * Real.exp 1 * Real.exp 6) * ((n:ℝ)^4 * (Real.exp 1 * L * (4/25))^n) * (((n-2).factorial : ℝ) / L^n) := by
        rw [mul_pow, mul_pow]
        have : (0:ℝ) < L^n := by positivity
        field_simp
    _ ≤ 25/16 * (E * Real.exp 1 * Real.exp 6) * ((n:ℝ)^4 * (Real.exp 1 * L * (4/25))^n) * (2 * n * (M * sg L α n)) := by gcongr
    _ = 25/8 * (E * Real.exp 1 * Real.exp 6) * ((n:ℝ)^7 * (Real.exp 1 * L * (4/25))^n) / (n:ℝ)^2 * (M * sg L α n) := by
        field_simp; ring
    _ ≤ 25/8 * (E * Real.exp 1 * Real.exp 6) * K / (n:ℝ)^2 * (M * sg L α n) := by
        have := sg_pos hp n
        have hM0 : 0 ≤ M := by linarith
        gcongr
    _ = _ := by ring

lemma G_bd (h : Seq φ) : ∃ C : ℝ, 0 < C ∧ ∀ K l : ℕ, 2 ≤ l →
    ∑ k ∈ Ico 2 K, k * φ k * coeff l ((mk φ)^(k-1)) ≤ C * (l:ℝ)^3 * (Real.exp 1 / (25/8))^l * l.factorial := by
  obtain ⟨c1, hc1, hS⟩ := sum_phi h
  set E := Real.exp (2*c1) with hE
  have hEp : 0 < E := Real.exp_pos _
  have he := Real.exp_pos 1
  refine ⟨25/16 * (E * Real.exp 1 * Real.exp 2 * 2), by positivity, fun K l hl => ?_⟩
  have hl0 : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hm0 : coeff 0 (mk φ) = 0 := by rw [coeff_mk, h.h0]
  set y : ℝ := (25/8)/l with hy
  have hy0 : 0 < y := by positivity
  have main : ∀ k ∈ Ico 2 K, k * φ k * coeff l ((mk φ)^(k-1)) ≤
      if k ∈ Ico 2 (l+2) then 25/16 * (E * Real.exp 1 * Real.exp 2 * (l+1)) / y^(l+1) else 0 := by
    intro k hk
    rw [mem_Ico] at hk
    by_cases hkl : k < l + 2
    swap
    · rw [if_neg (by rw [mem_Ico]; omega), coeff_pow_low hm0 _ _ (by omega), mul_zero]
    rw [if_pos (by rw [mem_Ico]; omega)]
    have u := chernoff1 (phi_nn h) hm0 hy0 l (hS l (by omega)) (k-1) l (by omega)
    have p1 : (y * (1 + c1/l))^(k-1) ≤ y^(k-1) * E := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (one_add_pow_le c1 hc1 l _ (by omega) (by omega)) (by positivity)
    have cr := crude h k (by omega)
    have f1 : k * φ k ≤ 25/16 * (k.factorial : ℝ) * (4/5)^k := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
      rw [Nat.factorial_succ]; push_cast
      have := crude2 h (j+1) (by omega)
      rw [Nat.add_sub_cancel] at this
      calc ((j:ℝ)+1) * φ (j+1) ≤ ((j:ℝ)+1) * (25/16 * (j.factorial : ℝ) * (4/5)^(j+1)) := by gcongr
        _ = _ := by ring
    have hz : 4/5 * y = (5/2)/l := by rw [hy]; ring
    have f2 := fact_x k l (by omega) (by omega)
    have hk' : (k:ℝ) ≤ l + 1 := by exact_mod_cast (by omega : k ≤ l + 1)
    have f3 : Real.exp 1 * k * ((5/2)/Real.exp 1)^k * ((k:ℝ)/l)^k ≤ Real.exp 1 * (l+1) * Real.exp 2 := by
      have a1 : ((5/2)/Real.exp 1)^k ≤ 1 := pow_le_one₀ (by positivity) th1.le
      have a2 : ((k:ℝ)/l)^k ≤ Real.exp 2 := by
        calc ((k:ℝ)/l)^k ≤ (Real.exp (1/l))^k := by
              gcongr
              have := Real.add_one_le_exp (1/(l:ℝ))
              refine le_trans ?_ this
              rw [div_add_one (by positivity)]
              gcongr; linarith
          _ = Real.exp (k * (1/l)) := by rw [← Real.exp_nat_mul]
          _ ≤ _ := by
              apply Real.exp_le_exp.mpr
              rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      calc _ ≤ Real.exp 1 * (l+1) * 1 * Real.exp 2 := by gcongr
        _ = _ := by ring
    have hyl : 0 < y^l := by positivity
    rw [le_div_iff₀ (by positivity)]
    calc k * φ k * coeff l ((mk φ)^(k-1)) * y^(l+1) = (k * φ k) * (coeff l ((mk φ)^(k-1)) * y^l) * y := by ring
      _ ≤ (25/16 * (k.factorial : ℝ) * (4/5)^k) * (y^(k-1) * E) * y := by
          apply mul_le_mul_of_nonneg_right _ hy0.le
          exact mul_le_mul f1 (u.trans p1) (mul_nonneg ((phi_nn h).pow _ l) hyl.le) (by positivity)
      _ = 25/16 * (E * ((k.factorial : ℝ) * ((5/2)/l)^k)) := by
          have : y^k = y^(k-1) * y := by rw [← pow_succ]; congr 1; omega
          rw [← hz, mul_pow, this]; ring
      _ ≤ 25/16 * (E * (Real.exp 1 * (l+1) * Real.exp 2)) := by
          have := mul_le_mul_of_nonneg_left (f2.trans f3) hEp.le
          linarith
      _ = _ := by ring
  refine (Finset.sum_le_sum main).trans ?_
  rw [← Finset.sum_filter]
  have hsub : ∑ k ∈ (Ico 2 K).filter (· ∈ Ico 2 (l+2)), 25/16 * (E * Real.exp 1 * Real.exp 2 * (l+1)) / y^(l+1) ≤
      ∑ k ∈ Ico 2 (l+2), 25/16 * (E * Real.exp 1 * Real.exp 2 * (l+1)) / y^(l+1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk; exact (Finset.mem_filter.mp hk).2
    · intros; positivity
  refine hsub.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel]
  have hyi : 1 / y^(l+1) ≤ (l:ℝ) * (Real.exp 1 / (25/8))^l * l.factorial := by
    rw [hy, div_pow, one_div_div]
    calc (l:ℝ)^(l+1) / (25/8)^(l+1) ≤ (l:ℝ)^(l+1) / (25/8)^l := by
          gcongr
          · norm_num
          · omega
      _ = (l:ℝ) * (l:ℝ)^l / (25/8)^l := by rw [pow_succ']
      _ ≤ (l:ℝ) * (Real.exp 1^l * l.factorial) / (25/8)^l := by gcongr; exact fact_ge l
      _ = _ := by rw [div_pow (Real.exp 1) (25/8)]; generalize ((25:ℝ)/8)^l = z; ring
  calc (l:ℝ) * (25/16 * (E * Real.exp 1 * Real.exp 2 * (l+1)) / y^(l+1)) = (l:ℝ) * (25/16 * (E * Real.exp 1 * Real.exp 2 * (l+1))) * (1 / y^(l+1)) := by ring
    _ ≤ (l:ℝ) * (25/16 * (E * Real.exp 1 * Real.exp 2 * (2 * l))) * ((l:ℝ) * (Real.exp 1 / (25/8))^l * l.factorial) := by
        have : (l:ℝ) + 1 ≤ 2 * l := by linarith
        gcongr
    _ = _ := by ring

/-- far part, one big entry -/
lemma part2 (h : Seq φ) (hp : Par L α) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 12 ≤ n → ∀ M : ℝ,
    (∀ k, 1 ≤ k → k < n → φ k ≤ M * sg L α k) →
    ∑ k ∈ Ico 2 (n - n/2), φ k * (k * coeff n ((mk φ - tr (n/2+3) φ) * (mk φ)^(k-1))) ≤
      2 * φ (n-1) + C / (n:ℝ)^2 * (M * sg L α n) := by
  obtain ⟨CG, hCG, hG⟩ := G_bd h
  have hL := hp.hL1
  have he := Real.exp_pos 1
  obtain ⟨K, hK, hgeo⟩ := geo_bd 5 (Real.exp 1 * L * (4/25)) (by positivity) (r_lt hp)
  refine ⟨48 * CG * K, by positivity, fun n hn M hM => ?_⟩
  have hn0 : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hM0 : 0 < M := by
    have h1 := hM 1 le_rfl (by omega)
    rw [h.h1] at h1
    have := sg_pos hp 1
    by_contra hcon
    push Not at hcon
    nlinarith
  set N := n/2 + 3 with hN
  have hm0 : coeff 0 (mk φ) = 0 := by rw [coeff_mk, h.h0]
  have e1 : ∀ k ∈ Ico 2 (n - n/2), φ k * (k * coeff n ((mk φ - tr N φ) * (mk φ)^(k-1))) =
      ∑ l ∈ Ico 1 (n - N), φ (n-l) * (k * φ k * coeff l ((mk φ)^(k-1))) := by
    intro k hk
    rw [mem_Ico] at hk
    rw [mul_comm (mk φ - tr N φ), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [hi_coeff]
    rw [← Finset.sum_subset (s₁ := Ico 1 (n-N)) (s₂ := range (n+1))]
    · rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      rw [mem_Ico] at hl
      rw [if_pos (by omega)]; ring
    · intro l; rw [mem_Ico, mem_range]; omega
    · intro l hl hl2
      rw [mem_range] at hl
      rw [mem_Ico] at hl2
      rcases Nat.eq_zero_or_pos l with rfl | hl0
      · rw [coeff_pow_low hm0 _ _ (by omega), zero_mul]
      · rw [if_neg (by omega), mul_zero]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n - N)]
  apply add_le_add
  · have : ∑ k ∈ Ico 2 (n - n/2), k * φ k * coeff 1 ((mk φ)^(k-1)) = 2 := by
      rw [Finset.sum_eq_single 2]
      · simp [h.h1, h.h2]
      · intro k hk hk2
        rw [mem_Ico] at hk
        rw [coeff_pow_low hm0 _ _ (by omega), mul_zero]
      · intro hk; exact absurd (by rw [mem_Ico]; omega) hk
    rw [this]; linarith
  have hsg := sg_pos hp n
  have main : ∀ l ∈ Ico (1+1) (n - N), φ (n-l) * ∑ k ∈ Ico 2 (n - n/2), k * φ k * coeff l ((mk φ)^(k-1)) ≤
      (12 * CG * (M * sg L α n) / (((n:ℝ)-2) * (n-3))) * ((l:ℝ)^5 * (Real.exp 1 * L * (4/25))^l) := by
    intro l hl
    rw [mem_Ico] at hl
    have g1 := hG (n - n/2) l (by omega)
    have g0 : 0 ≤ ∑ k ∈ Ico 2 (n - n/2), k * φ k * coeff l ((mk φ)^(k-1)) := by
      apply Finset.sum_nonneg
      intro k hk
      rw [mem_Ico] at hk
      exact mul_nonneg (mul_nonneg (by positivity) (crude h k (by omega)).1.le) ((phi_nn h).pow _ l)
    have p1 := hM (n-l) (by omega) (by omega)
    have r := sg_ratio hp (n-l) n (by omega) (by omega) (by omega)
    rw [show n - (n-l) = l by omega] at r
    have f := fact_split n l (by omega) (by omega)
    have hF : 0 < ((n-2).factorial : ℝ) := by positivity
    have hq : 0 < ((n:ℝ)-2) * (n-3) := mul_pos (by linarith) (by linarith)
    have key : sg L α (n-l) * (l.factorial : ℝ) * (((n:ℝ)-2) * (n-3)) * 2^l ≤ sg L α n * L^l * (12 * (l:ℝ)^2) := by
      have : sg L α (n-l) * (l.factorial : ℝ) * (((n:ℝ)-2) * (n-3)) * 2^l * ((n-2).factorial : ℝ) ≤ sg L α n * L^l * (12 * (l:ℝ)^2) * ((n-2).factorial : ℝ) := by
        calc _ = (sg L α (n-l) * ((n-2).factorial : ℝ)) * ((l.factorial : ℝ) * (((n:ℝ)-2) * (n-3)) * 2^l) := by ring
          _ ≤ (3 * (sg L α n * L^l * ((n-l-2).factorial : ℝ))) * ((l.factorial : ℝ) * (((n:ℝ)-2) * (n-3)) * 2^l) := by gcongr
          _ = 3 * (sg L α n * L^l) * ((l.factorial : ℝ) * ((n-l-2).factorial : ℝ) * (((n:ℝ)-2) * (n-3)) * 2^l) := by ring
          _ ≤ 3 * (sg L α n * L^l) * (4 * (l:ℝ)^2 * ((n-2).factorial : ℝ)) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right this hF
    have key2 : sg L α (n-l) * (l.factorial : ℝ) ≤ sg L α n * (12 * (l:ℝ)^2) * (L/2)^l / (((n:ℝ)-2) * (n-3)) := by
      rw [le_div_iff₀ hq, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
    calc _ ≤ (M * sg L α (n-l)) * (CG * (l:ℝ)^3 * (Real.exp 1 / (25/8))^l * l.factorial) := by
          exact mul_le_mul p1 g1 g0 (by have := sg_pos hp (n-l); positivity)
      _ = M * CG * (l:ℝ)^3 * (Real.exp 1 / (25/8))^l * (sg L α (n-l) * l.factorial) := by ring
      _ ≤ M * CG * (l:ℝ)^3 * (Real.exp 1 / (25/8))^l * (sg L α n * (12 * (l:ℝ)^2) * (L/2)^l / (((n:ℝ)-2) * (n-3))) := by gcongr
      _ = _ := by
          have : (Real.exp 1 * L * (4/25))^l = (Real.exp 1 / (25/8))^l * (L/2)^l := by rw [← mul_pow]; congr 1; ring
          rw [this]; ring
  refine (Finset.sum_le_sum main).trans ?_
  rw [← Finset.mul_sum]
  have hq : (n:ℝ)^2 / 4 ≤ ((n:ℝ)-2) * (n-3) := by nlinarith
  calc _ ≤ (12 * CG * (M * sg L α n) / (((n:ℝ)-2) * (n-3))) * K := by
        apply mul_le_mul_of_nonneg_left (hgeo _)
        apply div_nonneg (by positivity)
        exact mul_nonneg (by linarith) (by linarith)
    _ ≤ (12 * CG * (M * sg L α n) / ((n:ℝ)^2 / 4)) * K := by gcongr
    _ = _ := by field_simp; ring

/-- Upper estimate. -/
theorem upper (h : Seq φ) (hp : Par L α) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 12 ≤ n → ∀ M : ℝ,
    (∀ k, 1 ≤ k → k < n → φ k ≤ M * sg L α k) →
    7 * φ n ≤ ∑ k ∈ Ico (n - n/2) n, φ k * AA k n + 2 * φ (n-1) + C / (n:ℝ)^2 * (M * sg L α n) := by
  obtain ⟨C1, h1, H1⟩ := part1 h hp
  obtain ⟨C2, h2, H2⟩ := part2 h hp
  obtain ⟨C3, h3, H3⟩ := part3 h hp
  refine ⟨C1 + C2 + C3, by positivity, fun n hn M hM => ?_⟩
  have a1 := H1 n (by omega) M hM
  have a2 := H2 n hn M hM
  have a3 := H3 n (by omega) M (hM 1 le_rfl (by omega))
  rw [h.hr n (by omega), ← Finset.sum_Ico_consecutive _ (by omega : 2 ≤ n - n/2) (by omega : n - n/2 ≤ n)]
  have a4 : ∑ k ∈ Ico 2 (n - n/2), φ k * coeff n ((mk φ)^k) ≤
      ∑ k ∈ Ico 2 (n - n/2), φ k * coeff n ((tr (n/2+3) φ)^k) +
      ∑ k ∈ Ico 2 (n - n/2), φ k * (k * coeff n ((mk φ - tr (n/2+3) φ) * (mk φ)^(k-1))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    rw [mem_Ico] at hk
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (crude h k (by omega)).1.le
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    have := pow1 (phi_nn h) (tr_nn h (n/2+3)) (hi_nn h (n/2+3)) j n
    simp only [map_sub, map_add, coeff_natmul] at this
    simp only [Nat.add_sub_cancel]
    linarith
  have e : (C1 + C2 + C3) / (n:ℝ)^2 * (M * sg L α n) = C1 / (n:ℝ)^2 * (M * sg L α n) + C2 / (n:ℝ)^2 * (M * sg L α n) + C3 / (n:ℝ)^2 * (M * sg L α n) := by ring
  rw [e]
  linarith

/-- Lower estimate. -/
theorem lower' (h : Seq φ) (n : ℕ) (hn : 12 ≤ n) :
    ∑ k ∈ Ico (n - n/2) n, φ k * AA k n + 2 * φ (n-1) ≤ 7 * φ n := by
  rw [h.hr n (by omega), ← Finset.sum_Ico_consecutive _ (by omega : 2 ≤ n - n/2) (by omega : n - n/2 ≤ n), add_comm]
  apply add_le_add
  · have hnn : ∀ k ∈ Ico 2 (n - n/2), 0 ≤ φ k * coeff n ((mk φ)^k) := by
      intro k hk
      rw [mem_Ico] at hk
      exact mul_nonneg (crude h k (by omega)).1.le ((phi_nn h).pow _ n)
    refine le_trans ?_ (Finset.single_le_sum hnn (by rw [mem_Ico]; omega : 2 ∈ Ico 2 (n - n/2)))
    rw [h.h2, one_mul, pow_two, coeff_mul]
    have hs : ({(1, n-1), (n-1, 1)} : Finset (ℕ × ℕ)) ⊆ antidiagonal n := by
      intro p hp
      rw [HasAntidiagonal.mem_antidiagonal]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp <;> omega
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => mul_nonneg (phi_nn h _) (phi_nn h _)))
    rw [Finset.sum_pair (by simp; omega)]
    simp only [coeff_mk, h.h1]; ring
  · apply Finset.sum_le_sum
    intro k hk
    rw [mem_Ico] at hk
    apply mul_le_mul_of_nonneg_left _ (crude h k (by omega)).1.le
    exact expand_low bb_nn cc_nn (rem_nn h) (phi_eq h) k n (by omega)

end OMA.A293456.PSL
end SecC

section SecD
open Finset PowerSeries

namespace OMA.A293456.PSL
variable {φ : ℕ → ℝ} {L α : ℝ}

lemma hs0 (L : ℝ) : HasSum (fun j : ℕ => L^j / (j.factorial : ℝ)) (Real.exp L) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp L

lemma hs1 (L : ℝ) : HasSum (fun j : ℕ => (j:ℝ) * (L^j / (j.factorial : ℝ))) (L * Real.exp L) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have e : (fun j : ℕ => ((j+1:ℕ):ℝ) * (L^(j+1) / ((j+1).factorial : ℝ))) = fun j : ℕ => L * (L^j / (j.factorial : ℝ)) := by
    funext j
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  rw [e]; exact (hs0 L).mul_left L

lemma hs2 (L : ℝ) : HasSum (fun j : ℕ => (j:ℝ) * (j-1) * (L^j / (j.factorial : ℝ))) (L^2 * Real.exp L) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have e : (fun j : ℕ => ((j+1:ℕ):ℝ) * (((j+1:ℕ):ℝ) - 1) * (L^(j+1) / ((j+1).factorial : ℝ))) = fun j : ℕ => L * ((j:ℝ) * (L^j / (j.factorial : ℝ))) := by
    funext j
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  rw [e, show L^2 * Real.exp L = L * (L * Real.exp L) by ring]; exact (hs1 L).mul_left L

/-- limiting weights with first correction -/
noncomputable def aa (L α : ℝ) (n j : ℕ) : ℝ :=
  L^j / (j.factorial : ℝ) * (1 + (-(j:ℝ) * (j - α) + 2/7 * (j * (j-1))) / n)

lemma hs_aa (hp : Par L α) (n : ℕ) (hn : 1 ≤ n) : HasSum (aa L α n) (8 - 2 * L / n) := by
  have h := ((hs0 L).add ((((hs1 L).mul_left (α - 1)).sub ((hs2 L).mul_left (5/7))).mul_left (1/(n:ℝ))))
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  convert h using 2 with j
  · rw [aa]; field_simp; ring
  · rw [hp.heL, hp.hα]; field_simp; ring

lemma prod_one_sub (s : Finset ℕ) (ε : ℕ → ℝ) (h : ∀ i ∈ s, 0 ≤ ε i ∧ ε i ≤ 1) :
    1 - ∑ i ∈ s, ε i ≤ ∏ i ∈ s, (1 - ε i) ∧ ∏ i ∈ s, (1 - ε i) ≤ 1 - ∑ i ∈ s, ε i + (∑ i ∈ s, ε i)^2 := by
  constructor
  · have key : 1 - ∑ i ∈ s, ε i ≤ ∏ i ∈ s, (1 - ε i) ∧ 0 ≤ ∏ i ∈ s, (1 - ε i) ∧ ∏ i ∈ s, (1 - ε i) ≤ 1 := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        obtain ⟨i1, i2, i3⟩ := ih (fun i hi => h i (Finset.mem_cons_of_mem hi))
        obtain ⟨h1, h2⟩ := h a (Finset.mem_cons_self a s)
        rw [Finset.sum_cons, Finset.prod_cons]
        refine ⟨by nlinarith, mul_nonneg (by linarith) i2, by nlinarith⟩
    exact key.1
  · set x := ∑ i ∈ s, ε i
    have hx : 0 ≤ x := Finset.sum_nonneg fun i hi => (h i hi).1
    have h1 : ∏ i ∈ s, (1 - ε i) ≤ Real.exp (-x) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      apply Finset.prod_le_prod
      · intro i hi; have := (h i hi).2; linarith
      · intro i hi; have := Real.add_one_le_exp (-ε i); linarith
    refine h1.trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by nlinarith [sq_nonneg (x - 1/2)])]
    refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg hx)
    rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (x - 1/2)])]
    nlinarith [mul_nonneg hx (sq_nonneg x), sq_nonneg x, mul_nonneg (mul_nonneg hx hx) (sq_nonneg (x - 1/2)), sq_nonneg (x*x)]

noncomputable def BB (α : ℝ) (n j m : ℕ) : ℝ := ∏ i ∈ range m, (((n:ℝ) - j - i) / (n - α - i))

lemma BB_est (hp : Par L α) (n j : ℕ) (hn : 12 ≤ n) (hj : 3 ≤ j) (hjn : 2 * j ≤ n) (m : ℕ) (hm : m ≤ j) (hm1 : j ≤ m + 1) :
    BB α n j m ≤ 1 ∧ 1 - 3 * (j:ℝ)^2 / n ≤ BB α n j m ∧
    (m = j → |BB α n j m - (1 - (j:ℝ) * (j - α) / n)| ≤ 12 * ((j:ℝ)+1)^4 / (n:ℝ)^2) := by
  have hn0 : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hj0 : (3:ℝ) ≤ j := by exact_mod_cast hj
  have hjn' : 2 * (j:ℝ) ≤ n := by exact_mod_cast hjn
  have ha1 := hp.ha1
  have ha2 := hp.ha2
  set ε : ℕ → ℝ := fun i => (j - α) / (n - α - i) with hε
  have hden : ∀ i ∈ range m, (n:ℝ)/3 ≤ n - α - i ∧ (i:ℝ) + 1 ≤ j := by
    intro i hi
    rw [mem_range] at hi
    have : (i:ℝ) + 1 ≤ j := by exact_mod_cast (by omega : i + 1 ≤ j)
    exact ⟨by linarith, this⟩
  have hnp : (0:ℝ) < n/3 := by positivity
  have e : BB α n j m = ∏ i ∈ range m, (1 - ε i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have := (hden i hi).1
    have : (n:ℝ) - α - i ≠ 0 := by linarith
    simp only [hε]; field_simp; ring
  have hε01 : ∀ i ∈ range m, 0 ≤ ε i ∧ ε i ≤ 1 := by
    intro i hi
    have h1 := hden i hi
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_one (by linarith)]; linarith
  have hε3 : ∀ i ∈ range m, ε i ≤ 3 * j / n := by
    intro i hi
    have h1 := hden i hi
    have : ε i ≤ j / (n/3) := div_le_div₀ (by linarith) (by linarith) hnp h1.1
    refine this.trans (le_of_eq ?_)
    field_simp
  have hmj : (m:ℝ) ≤ j := by exact_mod_cast hm
  have hsum : ∑ i ∈ range m, ε i ≤ 3 * (j:ℝ)^2 / n := by
    calc _ ≤ ∑ i ∈ range m, 3 * (j:ℝ) / n := Finset.sum_le_sum hε3
      _ = m * (3 * j / n) := by rw [Finset.sum_const, nsmul_eq_mul, card_range]
      _ ≤ j * (3 * j / n) := by gcongr
      _ = _ := by ring
  have hs0 : 0 ≤ ∑ i ∈ range m, ε i := Finset.sum_nonneg fun i hi => (hε01 i hi).1
  obtain ⟨l1, l2⟩ := prod_one_sub (range m) ε hε01
  rw [e]
  refine ⟨?_, by linarith, ?_⟩
  · apply Finset.prod_le_one
    · intro i hi; have := (hε01 i hi).2; linarith
    · intro i hi; have := (hε01 i hi).1; linarith
  · intro hmm
    subst hmm
    have hlow : (m:ℝ) * (m - α) / n ≤ ∑ i ∈ range m, ε i := by
      calc (m:ℝ) * (m - α) / n = ∑ i ∈ range m, ((m:ℝ) - α) / n := by
            rw [Finset.sum_const, nsmul_eq_mul, card_range]; ring
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro i hi
            have h1 := hden i hi
            have : (0:ℝ) ≤ i := by positivity
            exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    have hupp : ∑ i ∈ range m, ε i ≤ (m:ℝ) * (m - α) / n + 3 * ((m:ℝ)+1)^3 / (n:ℝ)^2 := by
      calc _ ≤ ∑ i ∈ range m, (((m:ℝ) - α) / n + m * (m+2) * 3 / (n:ℝ)^2) := by
            apply Finset.sum_le_sum
            intro i hi
            have h1 := hden i hi
            have hi0 : (0:ℝ) ≤ i := by positivity
            have e2 : ε i - ((m:ℝ) - α) / n = (m - α) * (α + i) / (n * (n - α - i)) := by
              have : (n:ℝ) - α - i ≠ 0 := by linarith
              simp only [hε]; field_simp; ring
            have : ((m:ℝ) - α) * (α + i) / (n * (n - α - i)) ≤ m * (m+2) / (n * (n/3)) := by
              apply div_le_div₀ (by positivity) _ (by positivity)
              · gcongr; exact h1.1
              · apply mul_le_mul <;> linarith
            have e3 : (m:ℝ) * (m+2) / (n * (n/3)) = m * (m+2) * 3 / (n:ℝ)^2 := by field_simp
            linarith
        _ = (m:ℝ) * (m - α) / n + 3 * (m^2 * (m+2)) / (n:ℝ)^2 := by
            rw [Finset.sum_const, nsmul_eq_mul, card_range]; ring
        _ ≤ _ := by
            have : (m:ℝ)^2 * (m+2) ≤ (m+1)^3 := by nlinarith
            gcongr
    have hsq : (∑ i ∈ range m, ε i)^2 ≤ 9 * ((m:ℝ)+1)^4 / (n:ℝ)^2 := by
      calc _ ≤ (3 * (m:ℝ)^2 / n)^2 := by gcongr
        _ = 9 * (m:ℝ)^4 / (n:ℝ)^2 := by ring
        _ ≤ _ := by gcongr; linarith
    have h34 : 3 * ((m:ℝ)+1)^3 / (n:ℝ)^2 ≤ 3 * ((m:ℝ)+1)^4 / (n:ℝ)^2 := by
      have : ((m:ℝ)+1)^3 ≤ (m+1)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      gcongr
    have e4 : 12 * ((m:ℝ)+1)^4 / (n:ℝ)^2 = 3 * ((m:ℝ)+1)^4 / (n:ℝ)^2 + 9 * ((m:ℝ)+1)^4 / (n:ℝ)^2 := by ring
    rw [e4, abs_le]
    have p1 : 0 ≤ 3 * ((m:ℝ)+1)^4 / (n:ℝ)^2 := by positivity
    have p2 : 0 ≤ 9 * ((m:ℝ)+1)^4 / (n:ℝ)^2 := by positivity
    constructor <;> linarith

/-- The weight (before dividing by 7). -/
noncomputable def w0 (L α : ℝ) (n j : ℕ) : ℝ := AA (n-j) n * (sg L α (n-j) / sg L α n)

lemma sg_quot (hp : Par L α) (n j : ℕ) (hj : j + 2 ≤ n) :
    sg L α (n-j) / sg L α n = L^j / ∏ i ∈ range j, ((n:ℝ) - α - i) := by
  have hL := hp.hL1
  have ha := hp.ha2
  have hpr : ∏ i ∈ range j, ((n:ℝ) - α - i) = ∏ i ∈ Ico (n-j+1) (n+1), ((i:ℝ) - α) := by
    rw [← Finset.prod_range_reflect, Finset.prod_Ico_eq_prod_range]
    rw [show n + 1 - (n-j+1) = j by omega]
    apply Finset.prod_congr rfl
    intro i hi
    rw [mem_range] at hi
    have : ((j - 1 - i : ℕ):ℝ) = j - 1 - i := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this]
    push_cast [Nat.cast_sub (by omega : j ≤ n)]
    ring
  have hpos : ∀ a b : ℕ, 3 ≤ a → 0 < ∏ i ∈ Ico a b, ((i:ℝ) - α) := by
    intro a b hab
    apply Finset.prod_pos
    intro i hi
    rw [mem_Ico] at hi
    have : (3:ℝ) ≤ i := by exact_mod_cast hab.trans hi.1
    linarith
  rw [hpr, sg, sg, ← Finset.prod_Ico_consecutive (fun i : ℕ => ((i:ℝ) - α)) (by omega : 3 ≤ n-j+1) (by omega : n-j+1 ≤ n+1)]
  have h1 := hpos 3 (n-j+1) le_rfl
  have h2 := hpos (n-j+1) (n+1) (by omega)
  have e : L^n = L^(n-j) * L^j := by rw [← pow_add]; congr 1; omega
  rw [e]
  field_simp

lemma choose_prod (a j : ℕ) : ((a.choose j : ℕ):ℝ) * j.factorial = ∏ i ∈ range j, ((a:ℝ) - i) := by
  have := Nat.descFactorial_eq_factorial_mul_choose a j
  rw [← Nat.cast_mul, mul_comm, ← this]
  clear this
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih, Nat.cast_mul]
    rcases le_total j a with h | h
    · rw [Nat.cast_sub h]; ring
    · rcases h.eq_or_lt with h | h
      · subst h; simp
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp

end OMA.A293456.PSL
end SecD

section SecE
open Finset PowerSeries

namespace OMA.A293456.PSL
variable {φ : ℕ → ℝ} {L α : ℝ}

noncomputable def vv (L : ℝ) (j : ℕ) : ℝ := ((j:ℝ)+1)^4 * (L^j / (j.factorial : ℝ))

lemma j1_le (j : ℕ) : ((j:ℝ)+1) ≤ 2^j := by
  have : j + 1 ≤ 2^j := Nat.lt_two_pow_self
  exact_mod_cast this

lemma vv_le (hL : 0 < L) (j : ℕ) : vv L j ≤ (16*L)^j / (j.factorial : ℝ) := by
  rw [vv, mul_pow, mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc ((j:ℝ)+1)^4 ≤ (2^j)^4 := by gcongr; exact j1_le j
    _ = 16^j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma vv_nn (hL : 0 < L) (j : ℕ) : 0 ≤ vv L j := by rw [vv]; positivity

lemma vv_sum (hL : 0 < L) : Summable (vv L) :=
  Summable.of_nonneg_of_le (vv_nn hL) (vv_le hL) (Real.summable_pow_div_factorial _)

lemma vv_two (hL : 0 < L) (j : ℕ) : vv L j ≤ Real.exp (32*L) / 2^j := by
  rw [le_div_iff₀ (by positivity)]
  calc vv L j * 2^j ≤ (16*L)^j / (j.factorial : ℝ) * 2^j := by gcongr; exact vv_le hL j
    _ = (32*L)^j / (j.factorial : ℝ) := by
        rw [div_mul_eq_mul_div, ← mul_pow]; congr 2; ring
    _ ≤ _ := Real.pow_div_factorial_le_exp _ (by positivity) j

lemma AA_choose (n j : ℕ) (hj : 2 ≤ j) (hjn : 2 * j ≤ n) :
    AA (n-j) n = ((n-j).choose j : ℕ) + ((n-j:ℕ):ℝ) * ((2/7) * ((n-j-1).choose (j-2) : ℕ)) := by
  rw [AA, cc_eq, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]
  rw [show bb = X + X^2 from rfl, coeff_b, coeff_b, if_pos (by omega), if_pos (by omega)]
  rw [show n - (n-j) = j by omega, show n - 3 - (n - j - 1) = j - 2 by omega]

lemma w0_eq (hp : Par L α) (n j : ℕ) (hn : 12 ≤ n) (hj : 2 ≤ j) (hjn : 2 * j ≤ n) :
    w0 L α n j = L^j / (j.factorial : ℝ) * (BB α n j j + 2/7 * (j * (j-1)) * (BB α n j (j-1) / (n - α - j + 1))) := by
  have ha := hp.ha2
  have hL := hp.hL1
  rw [w0, sg_quot hp n j (by omega), AA_choose n j hj hjn]
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 2 := ⟨j-2, by omega⟩
  have hjr : 2 * ((p:ℝ)+2) ≤ n := by exact_mod_cast hjn
  have hden : ∀ m, m ≤ p + 2 → 0 < ∏ i ∈ range m, ((n:ℝ) - α - i) := by
    intro m hm
    apply Finset.prod_pos
    intro i hi
    rw [mem_range] at hi
    have : (i:ℝ) + 1 ≤ p + 2 := by exact_mod_cast (by omega : i + 1 ≤ p + 2)
    have : (12:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have c1 := choose_prod (n-(p+2)) (p+2)
  have c2 := choose_prod (n-(p+2)-1) p
  have cast1 : ((n-(p+2):ℕ):ℝ) = n - (p+2) := by push_cast [Nat.cast_sub (by omega : p+2 ≤ n)]; ring
  have cast2 : ((n-(p+2)-1:ℕ):ℝ) = n - (p+2) - 1 := by
    rw [Nat.cast_sub (by omega), cast1]; simp
  rw [cast1] at c1
  rw [cast2] at c2
  have b1 : BB α n (p+2) (p+2) = (∏ i ∈ range (p+2), ((n:ℝ) - (p+2) - i)) / ∏ i ∈ range (p+2), ((n:ℝ) - α - i) := by
    rw [BB, Finset.prod_div_distrib]; push_cast; rfl
  have b2 : BB α n (p+2) (p+2-1) = (((n:ℝ) - (p+2)) * ∏ i ∈ range p, ((n:ℝ) - (p+2) - 1 - i)) / ∏ i ∈ range (p+1), ((n:ℝ) - α - i) := by
    rw [BB, Finset.prod_div_distrib, show p + 2 - 1 = p + 1 by omega]
    congr 1
    rw [Finset.prod_range_succ', mul_comm]
    push_cast
    congr 1
    · ring
    · apply Finset.prod_congr rfl; intro i _; ring
  rw [b1, b2, ← c1, ← c2]
  have d1 := hden (p+1) (by omega)
  have d2 : (0:ℝ) < n - α - (p+1) := by
    have : (12:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Finset.prod_range_succ _ (p+1), cast1]
  have f : ((p+2).factorial : ℝ) = (p+2) * (p+1) * p.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [f, show p + 2 - 2 = p by omega]
  push_cast
  have d3 : (n:ℝ) - α - (p+2) + 1 = n - α - (p+1) := by ring
  rw [d3]
  have hF : (0:ℝ) < p.factorial := by positivity
  field_simp
  ring

lemma w0_one (hp : Par L α) (n : ℕ) (hn : 12 ≤ n) : w0 L α n 1 = L * ((n-1) / (n - α)) := by
  rw [w0, sg_quot hp n 1 (by omega), AA, cc_eq, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]
  rw [show bb = X + X^2 from rfl, coeff_b, coeff_b, if_pos (by omega), if_neg (by omega)]
  rw [show n - (n-1) = 1 by omega, Nat.choose_one_right, Nat.cast_sub (by omega)]
  simp; ring

lemma w0_two (hp : Par L α) (n : ℕ) (hn : 12 ≤ n) :
    |w0 L α n 2 - aa L α n 2| ≤ 15 * vv L 2 / (n:ℝ)^2 := by
  have hL := hp.hL1
  have ha1 := hp.ha1
  have ha2 := hp.ha2
  have hn0 : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  have hd1 : (0:ℝ) < n - α := by linarith
  have hd2 : (0:ℝ) < n - α - 1 := by linarith
  rw [w0_eq hp n 2 hn le_rfl (by omega), aa, vv]
  have e1 : BB α n 2 2 = ((n:ℝ)-2) * (n-3) / ((n - α) * (n - α - 1)) := by
    simp [BB, Finset.prod_range_succ]; field_simp; ring
  have e2 : BB α n 2 (2-1) = ((n:ℝ)-2) / (n - α) := by simp [BB]
  rw [e1, e2]
  push_cast
  have e : L^2 / ((Nat.factorial 2 : ℕ):ℝ) * (((n:ℝ)-2) * (n-3) / ((n - α) * (n - α - 1)) + 2/7 * (2 * (2-1)) * (((n:ℝ)-2) / (n - α) / (n - α - 2 + 1))) -
      L^2 / ((Nat.factorial 2 : ℕ):ℝ) * (1 + (-2 * (2 - α) + 2/7 * (2 * (2-1))) / n) =
      L^2 / ((Nat.factorial 2 : ℕ):ℝ) * ((n * (6 - 8/7 - α * (α+1) + (2 * α - 4 + 4/7) * (2*α+1)) - (2 * α - 4 + 4/7) * (α * (α+1))) / (n * ((n - α) * (n - α - 1)))) := by
    have : (n:ℝ) - α - 2 + 1 = n - α - 1 := by ring
    rw [this]
    have h1 := hd1.ne'
    have h2 := hd2.ne'
    field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  have hb : |(n:ℝ) * (6 - 8/7 - α * (α+1) + (2 * α - 4 + 4/7) * (2*α+1)) - (2 * α - 4 + 4/7) * (α * (α+1))| ≤ 14 * n := by
    have c1 : -13 ≤ 6 - 8/7 - α * (α+1) + (2 * α - 4 + 4/7) * (2*α+1) ∧ 6 - 8/7 - α * (α+1) + (2 * α - 4 + 4/7) * (2*α+1) ≤ 13 := by
      constructor <;> nlinarith
    have hq : 0 ≤ α * (α+1) ∧ α * (α+1) ≤ 8 := by constructor <;> nlinarith
    have c2 : -12 ≤ (2 * α - 4 + 4/7) * (α * (α+1)) ∧ (2 * α - 4 + 4/7) * (α * (α+1)) ≤ 12 := by
      constructor <;> nlinarith
    rw [abs_le]; constructor <;> nlinarith
  have hD : (n:ℝ)^2 / 2 ≤ (n - α) * (n - α - 1) := by nlinarith
  have hk : |((n:ℝ) * (6 - 8/7 - α * (α+1) + (2 * α - 4 + 4/7) * (2*α+1)) - (2 * α - 4 + 4/7) * (α * (α+1))) / (n * ((n - α) * (n - α - 1)))| ≤ 28 / (n:ℝ)^2 := by
    have hDp : 0 < ((n:ℝ) - α) * (n - α - 1) := mul_pos hd1 hd2
    rw [abs_div, abs_of_pos (mul_pos hnp hDp)]
    calc _ ≤ 14 * (n:ℝ) / (n * ((n:ℝ)^2/2)) := by gcongr
      _ = _ := by field_simp; norm_num
  calc _ ≤ L^2 / ((Nat.factorial 2 : ℕ):ℝ) * (28 / (n:ℝ)^2) := by gcongr
    _ = 28 * (L^2 / ((Nat.factorial 2 : ℕ):ℝ)) / (n:ℝ)^2 := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : 0 ≤ L^2 / ((Nat.factorial 2 : ℕ):ℝ) := by positivity
      push_cast at this ⊢
      nlinarith

lemma w0_est (hp : Par L α) (n j : ℕ) (hn : 12 ≤ n) (hj : 1 ≤ j) (hjn : 2 * j ≤ n) :
    |w0 L α n j - aa L α n j| ≤ 15 * vv L j / (n:ℝ)^2 := by
  have hL := hp.hL1
  have ha1 := hp.ha1
  have ha2 := hp.ha2
  have hn0 : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  rcases hj.eq_or_lt with rfl | hj2
  · rw [w0_one hp n hn, aa, vv]
    have hd : (n:ℝ) - α ≠ 0 := by linarith
    have e : L * ((n-1) / (n - α)) - L^1 / ((Nat.factorial 1 : ℕ):ℝ) * (1 + (-((1:ℕ):ℝ) * (((1:ℕ):ℝ) - α) + 2/7 * (((1:ℕ):ℝ) * (((1:ℕ):ℝ)-1))) / n) =
        L * ((α - 1) * α / (n * (n - α))) := by
      simp; field_simp; ring
    rw [e, abs_of_nonneg (by
      apply mul_nonneg (by linarith)
      apply div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hnp.le (by linarith)))]
    have : (α - 1) * α / (n * (n - α)) ≤ 6 / (n:ℝ)^2 := by
      rw [div_le_div_iff₀ (mul_pos hnp (by linarith)) (by positivity)]
      have h1 : (α - 1) * α ≤ 3 := by nlinarith
      have h2 : (n:ℝ)^2 ≤ 2 * (n * (n - α)) := by nlinarith
      have h3 : 0 < (n:ℝ)^2 := by positivity
      nlinarith
    calc L * ((α - 1) * α / (n * (n - α))) ≤ L * (6 / (n:ℝ)^2) := by gcongr
      _ ≤ _ := by
        rw [mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (by positivity)
        simp; linarith
  rcases (show 2 ≤ j from hj2).eq_or_lt with rfl | hj3
  · exact w0_two hp n hn
  · replace hj3 : 3 ≤ j := hj3
    obtain ⟨_, b1, b2⟩ := BB_est hp n j hn hj3 hjn j le_rfl (by omega)
    obtain ⟨c1, c2, _⟩ := BB_est hp n j hn hj3 hjn (j-1) (by omega) (by omega)
    have b3 := b2 rfl
    have hjr : 2 * (j:ℝ) ≤ n := by exact_mod_cast hjn
    have hj0 : (3:ℝ) ≤ j := by exact_mod_cast hj3
    rw [w0_eq hp n j hn hj2 hjn, aa, vv]
    have e : L^j / (j.factorial : ℝ) * (BB α n j j + 2/7 * (j * (j-1)) * (BB α n j (j-1) / (n - α - j + 1))) -
        L^j / (j.factorial : ℝ) * (1 + (-(j:ℝ) * (j - α) + 2/7 * (j * (j-1))) / n) =
        L^j / (j.factorial : ℝ) * ((BB α n j j - (1 - (j:ℝ) * (j - α) / n)) + 2/7 * (j * (j-1)) * (BB α n j (j-1) / (n - α - j + 1) - 1 / n)) := by
      field_simp; ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    have hd : (n:ℝ)/3 ≤ n - α - j + 1 := by linarith
    have hdn : (n:ℝ) - α - j + 1 ≤ n := by linarith
    have hdp : (0:ℝ) < n - α - j + 1 := by linarith
    have k1 : |BB α n j (j-1) / (n - α - j + 1) - 1 / n| ≤ 3 * ((j:ℝ)+1)^2 / (n:ℝ)^2 := by
      rw [abs_le]
      constructor
      · have hc : -(3 * (j:ℝ)^2 / n) ≤ BB α n j (j-1) - 1 := by linarith
        -- use B'/(d) - 1/n = (B' - 1)/d + (1/d - 1/n)
        rcases le_or_gt 0 (BB α n j (j-1)) with hB | hB
        · have h1 : BB α n j (j-1) / n ≤ BB α n j (j-1) / (n - α - j + 1) := div_le_div_of_nonneg_left hB hdp hdn
          have h2 : (BB α n j (j-1) - 1) / n ≥ -(3 * (j:ℝ)^2 / n) / n := div_le_div_of_nonneg_right hc hnp.le
          have h3 : -(3 * (j:ℝ)^2 / n) / n = -(3 * (j:ℝ)^2 / (n:ℝ)^2) := by field_simp
          have h4 : 3 * (j:ℝ)^2 / (n:ℝ)^2 ≤ 3 * ((j:ℝ)+1)^2 / (n:ℝ)^2 := by gcongr; linarith
          rw [sub_div] at h2
          linarith
        · exfalso
          have : 0 ≤ BB α n j (j-1) := by
            apply Finset.prod_nonneg
            intro i hi
            rw [mem_range] at hi
            have : (i:ℝ) + 2 ≤ j := by exact_mod_cast (by omega : i + 2 ≤ j)
            exact div_nonneg (by linarith) (by linarith)
          linarith
      · have h1 : BB α n j (j-1) / (n - α - j + 1) ≤ 1 / (n - α - j + 1) := div_le_div_of_nonneg_right c1 hdp.le
        have h2 : 1 / ((n:ℝ) - α - j + 1) - 1 / n = (α + j - 1) / (n * (n - α - j + 1)) := by field_simp; ring
        have h3 : (α + j - 1) / (n * (n - α - j + 1)) ≤ (j+2) / (n * (n/3)) := by
          apply div_le_div₀ (by linarith) (by linarith) (by positivity)
          gcongr
        have h4 : ((j:ℝ)+2) / (n * (n/3)) = 3 * (j+2) / (n:ℝ)^2 := by field_simp
        have h5 : 3 * ((j:ℝ)+2) / (n:ℝ)^2 ≤ 3 * ((j:ℝ)+1)^2 / (n:ℝ)^2 := by
          gcongr; nlinarith
        linarith
    have k2 : |(BB α n j j - (1 - (j:ℝ) * (j - α) / n)) + 2/7 * (j * (j-1)) * (BB α n j (j-1) / (n - α - j + 1) - 1 / n)| ≤
        12 * ((j:ℝ)+1)^4 / (n:ℝ)^2 + 3 * ((j:ℝ)+1)^4 / (n:ℝ)^2 := by
      refine (abs_add_le _ _).trans (add_le_add b3 ?_)
      rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 2/7 * ((j:ℝ) * (j-1)))]
      calc 2/7 * ((j:ℝ) * (j-1)) * _ ≤ ((j:ℝ)+1)^2 * (3 * ((j:ℝ)+1)^2 / (n:ℝ)^2) := by
            apply mul_le_mul _ k1 (abs_nonneg _) (by positivity)
            nlinarith
        _ = _ := by ring
    calc L^j / (j.factorial : ℝ) * _ ≤ L^j / (j.factorial : ℝ) * (12 * ((j:ℝ)+1)^4 / (n:ℝ)^2 + 3 * ((j:ℝ)+1)^4 / (n:ℝ)^2) := by
          apply mul_le_mul_of_nonneg_left k2 (by positivity)
      _ = _ := by ring

lemma aa_abs (hp : Par L α) (n j : ℕ) (hn : 1 ≤ n) : |aa L α n j| ≤ L^j / (j.factorial : ℝ) * (2 * ((j:ℝ)+1)^2) := by
  have hL := hp.hL1
  have ha1 := hp.ha1
  have ha2 := hp.ha2
  rw [aa, abs_mul, abs_of_nonneg (by positivity : 0 ≤ L^j / (j.factorial : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hj : (0:ℝ) ≤ j := by positivity
  have h1 : |(-(j:ℝ) * (j - α) + 2/7 * (j * (j-1))) / n| ≤ ((j:ℝ)+1)^2 := by
    rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < n)]
    rw [div_le_iff₀ (by linarith)]
    have : |-(j:ℝ) * (j - α) + 2/7 * (j * (j-1))| ≤ ((j:ℝ)+1)^2 := by
      rw [abs_le]; constructor <;> nlinarith
    nlinarith [sq_nonneg ((j:ℝ)+1)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]
  nlinarith

lemma sum_w0 (hp : Par L α) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 12 ≤ n →
    |∑ j ∈ Icc 1 (n/2), w0 L α n j - (7 - 2 * L / n)| ≤ C / (n:ℝ)^2 := by
  have hL : 0 < L := by have := hp.hL1; linarith
  have hS := vv_sum hL
  set S4 := ∑' j, vv L j with hS4
  have hS40 : 0 ≤ S4 := tsum_nonneg (vv_nn hL)
  refine ⟨23 * S4 + 1, by positivity, fun n hn => ?_⟩
  have hn0 : (12:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : |∑ j ∈ Icc 1 (n/2), w0 L α n j - ∑ j ∈ Icc 1 (n/2), aa L α n j| ≤ 15 * S4 / (n:ℝ)^2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j ∈ Icc 1 (n/2), 15 * vv L j / (n:ℝ)^2 := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_Icc] at hj
          exact w0_est hp n j hn hj.1 (by omega)
      _ = 15 * (∑ j ∈ Icc 1 (n/2), vv L j) / (n:ℝ)^2 := by rw [← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ _ := by
          have := hS.sum_le_tsum (Icc 1 (n/2)) (fun j _ => vv_nn hL j)
          gcongr
  have h2 : |(8 - 2 * L / n) - ∑ j ∈ range (n/2+1), aa L α n j| ≤ 8 * S4 / (n:ℝ)^2 := by
    have t := (hasSum_nat_add_iff' (n/2+1)).mpr (hs_aa hp n (by omega))
    have t2 := (hasSum_nat_add_iff' (n/2+1)).mpr ((hS.hasSum.mul_left 8).div_const ((n:ℝ)^2))
    have := t.norm_le_of_bounded t2 (by
      intro j
      rw [Real.norm_eq_abs]
      refine (aa_abs hp n _ (by omega)).trans ?_
      rw [vv]
      have hj : (n:ℝ) ≤ 2 * (((j + (n/2+1) : ℕ):ℝ) + 1) := by
        have : n ≤ 2 * ((j + (n/2+1)) + 1) := by omega
        exact_mod_cast this
      set q := (((j + (n/2+1) : ℕ):ℝ) + 1) with hq
      have hq0 : 0 < q := by positivity
      rw [le_div_iff₀ (by positivity)]
      have h5 : (n:ℝ)^2 ≤ (2*q)^2 := by gcongr
      calc _ ≤ L ^ (j + (n/2+1)) / ((j + (n/2+1)).factorial:ℝ) * (2 * q^2) * (2*q)^2 := by gcongr
        _ = _ := by ring)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    have : 0 ≤ ∑ j ∈ range (n/2+1), 8 * vv L j / (n:ℝ)^2 :=
      Finset.sum_nonneg fun j _ => by have := vv_nn hL j; positivity
    linarith
  have h3 : ∑ j ∈ range (n/2+1), aa L α n j = 1 + ∑ j ∈ Icc 1 (n/2), aa L α n j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    congr 1
    simp [aa]
  rw [h3] at h2
  rw [abs_le] at h1 h2 ⊢
  have e : (23 * S4 + 1) / (n:ℝ)^2 = 15 * S4 / (n:ℝ)^2 + 8 * S4 / (n:ℝ)^2 + 1 / (n:ℝ)^2 := by ring
  have : 0 ≤ 1 / (n:ℝ)^2 := by positivity
  constructor <;> linarith

end OMA.A293456.PSL
end SecE

section SecF
open Finset PowerSeries Filter Topology

namespace OMA.A293456.PSL
variable {φ : ℕ → ℝ} {L α : ℝ}

noncomputable def WW (L α : ℝ) (n j : ℕ) : ℝ :=
  if 1 ≤ j ∧ j ≤ n/2 then (w0 L α n j + if j = 1 then 2 * (sg L α (n-1) / sg L α n) else 0) / 7 else 0

lemma w0_nn (hp : Par L α) (n j : ℕ) : 0 ≤ w0 L α n j :=
  mul_nonneg (AA_nn _ _) (div_nonneg (sg_pos hp _).le (sg_pos hp _).le)

lemma sg_one (hp : Par L α) (n : ℕ) (hn : 12 ≤ n) : sg L α (n-1) / sg L α n = L / (n - α) := by
  rw [sg_quot hp n 1 (by omega)]; simp

lemma WW_sum (hp : Par L α) (n : ℕ) (hn : 12 ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 (n-1), WW L α n j * f (n-j) =
      ((∑ j ∈ Icc 1 (n/2), w0 L α n j * f (n-j)) + 2 * (sg L α (n-1) / sg L α n) * f (n-1)) / 7 := by
  have e1 : ∑ j ∈ Icc 1 (n-1), WW L α n j * f (n-j) = ∑ j ∈ Icc 1 (n/2), WW L α n j * f (n-j) := by
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega))
    intro j _ hj
    rw [Finset.mem_Icc] at hj
    rw [WW, if_neg hj, zero_mul]
  have e2 : ∀ j ∈ Icc 1 (n/2), WW L α n j * f (n-j) =
      w0 L α n j * f (n-j) / 7 + if j = 1 then 2 * (sg L α (n-1) / sg L α n) * f (n-1) / 7 else 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [WW, if_pos hj]
    split_ifs with h1
    · subst h1; ring
    · ring
  rw [e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (by rw [Finset.mem_Icc]; omega), ← Finset.sum_div]
  ring

lemma main_sum (hp : Par L α) (n : ℕ) (hn : 12 ≤ n) :
    ∑ j ∈ Icc 1 (n-1), WW L α n j * (φ (n-j) / sg L α (n-j)) =
      (∑ k ∈ Ico (n - n/2) n, φ k * AA k n + 2 * φ (n-1)) / (7 * sg L α n) := by
  rw [WW_sum hp n hn (fun k => φ k / sg L α k)]
  have s := sg_pos hp
  have e : ∑ j ∈ Icc 1 (n/2), w0 L α n j * (φ (n-j) / sg L α (n-j)) = (∑ k ∈ Ico (n - n/2) n, φ k * AA k n) / sg L α n := by
    rw [Finset.sum_div]
    apply Finset.sum_bij' (fun j _ => n - j) (fun k _ => n - k)
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_Ico]; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; omega
    · intro j hj
      have h1 := s (n-j)
      have h2 := s n
      rw [w0]; field_simp
  rw [e]
  have h1 := s (n-1)
  have h2 := s n
  field_simp

theorem ren (h : Seq φ) (hp : Par L α) : ∃ C K, REN.Ren (fun n => φ n / sg L α n) (WW L α) C K (1/8) 12 := by
  obtain ⟨C1, h1, H1⟩ := sum_w0 hp
  obtain ⟨C2, h2, H2⟩ := upper h hp
  have hL1 := hp.hL1
  have hL2 := hp.hL2
  have ha1 := hp.ha1
  have ha2 := hp.ha2
  have s := sg_pos hp
  have hL : 0 < L := by linarith
  refine ⟨C1 + 20 + C2, 17 * Real.exp (32 * L) + 8, ?_⟩
  refine ⟨by positivity, by positivity, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn; exact div_pos (crude h n hn).1 (s n)
  · intro n j
    rw [WW]; split_ifs
    · have := w0_nn hp n j; have := s (n-1); have := s n; positivity
    · have := w0_nn hp n j; positivity
    · exact le_rfl
  · intro n j hn
    have hn0 : (12:ℝ) ≤ n := by exact_mod_cast hn
    rw [WW]
    split_ifs with hj hj1
    · subst hj1
      have e := w0_one hp n hn
      rw [e, sg_one hp n hn]
      have hd : (0:ℝ) < n - α := by linarith
      have b1 : ((n:ℝ)-1) / (n - α) ≤ 2 := by rw [div_le_iff₀ hd]; linarith
      have b2 : L / (n - α) ≤ 1 := by rw [div_le_iff₀ hd]; linarith
      have b3 : L * (((n:ℝ)-1) / (n - α)) ≤ L * 2 := by gcongr
      have : 0 < Real.exp (32*L) := Real.exp_pos _
      rw [pow_one]; linarith
    · have e := (abs_le.mp (w0_est hp n j hn hj.1 (by omega))).2
      have e2 := (abs_le.mp (aa_abs hp n j (by omega))).2
      have hv := vv_nn hL j
      have e3 : L^j / (j.factorial : ℝ) * (2 * ((j:ℝ)+1)^2) ≤ 2 * vv L j := by
        rw [vv]
        have hj00 : (0:ℝ) ≤ j := by positivity
        have : ((j:ℝ)+1)^2 ≤ (j+1)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have : 0 ≤ L^j / (j.factorial : ℝ) := by positivity
        nlinarith
      have e4 : 15 * vv L j / (n:ℝ)^2 ≤ 15 * vv L j := div_le_self (by positivity) (by nlinarith)
      have e5 := vv_two hL j
      have e6 : (17 * Real.exp (32 * L) + 8) / 2^j = 17 * (Real.exp (32*L) / 2^j) + 8 / 2^j := by ring
      have e7 : (0:ℝ) ≤ 8 / 2^j := by positivity
      rw [e6, add_zero]
      linarith
    · positivity
  · intro n hn
    have hn0 : (12:ℝ) ≤ n := by exact_mod_cast hn
    have e := WW_sum hp n hn (fun _ => 1)
    simp only [mul_one] at e
    rw [e, sg_one hp n hn]
    have b := H1 n hn
    have hd : (0:ℝ) < n - α := by linarith
    have c : |2 * (L / (n - α)) - 2 * L / n| ≤ 20 / (n:ℝ)^2 := by
      have e2 : 2 * (L / (n - α)) - 2 * L / n = 2 * L * α / (n * (n - α)) := by field_simp; ring
      rw [e2, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have : (n:ℝ)^2 ≤ 2 * (n * (n - α)) := by nlinarith
      have : 2 * L * α ≤ 10 := by nlinarith
      have : 0 < (n:ℝ)^2 := by positivity
      nlinarith
    have e3 : (C1 + 20 + C2) / (n:ℝ)^2 = C1 / (n:ℝ)^2 + 20 / (n:ℝ)^2 + C2 / (n:ℝ)^2 := by ring
    have p1 : 0 ≤ C1 / (n:ℝ)^2 := by positivity
    have p2 : 0 ≤ C2 / (n:ℝ)^2 := by positivity
    rw [e3]
    rw [abs_le] at b c ⊢
    constructor <;> linarith
  · intro n hn
    rw [main_sum hp n hn, div_le_div_iff₀ (by have := s n; positivity) (s n)]
    have := lower' h n hn
    have := mul_le_mul_of_nonneg_right this (s n).le
    linarith
  · intro n hn M hM
    rw [main_sum hp n hn]
    have hM' : ∀ k, 1 ≤ k → k < n → φ k ≤ M * sg L α k := by
      intro k hk hkn
      have := hM k hk hkn
      rwa [div_le_iff₀ (s k)] at this
    have hM0 : 0 ≤ M := (div_pos (crude h 1 le_rfl).1 (s 1)).le.trans (hM 1 le_rfl (by omega))
    have u := H2 n hn M hM'
    have sn := s n
    rw [div_le_iff₀ sn]
    have e1 : ((∑ k ∈ Ico (n - n/2) n, φ k * AA k n + 2 * φ (n-1)) / (7 * sg L α n) + (C1 + 20 + C2) / (n:ℝ)^2 * M) * sg L α n =
      (∑ k ∈ Ico (n - n/2) n, φ k * AA k n + 2 * φ (n-1)) / 7 + (C1 + 20 + C2) / (n:ℝ)^2 * (M * sg L α n) := by field_simp
    rw [e1]
    have e2 : (C1 + 20 + C2) / (n:ℝ)^2 * (M * sg L α n) = (C1 + 20) / (n:ℝ)^2 * (M * sg L α n) + C2 / (n:ℝ)^2 * (M * sg L α n) := by ring
    have p1 : 0 ≤ (C1 + 20) / (n:ℝ)^2 * (M * sg L α n) := by positivity
    have p2 : 0 ≤ C2 / (n:ℝ)^2 * (M * sg L α n) := by positivity
    rw [e2]
    linarith
  · intro n hn
    have hn0 : (12:ℝ) ≤ n := by exact_mod_cast hn
    rw [WW, if_pos (by omega), if_pos rfl, w0_one hp n hn, sg_one hp n hn]
    have hd : (0:ℝ) < n - α := by linarith
    have b1 : 1 ≤ ((n:ℝ)-1) / (n - α) := by rw [le_div_iff₀ hd]; linarith
    have b2 : 0 ≤ L / (n - α) := by positivity
    nlinarith

/-- `sg` against `n!` -/
lemma sg_asymp (hp : Par L α) : ∃ κ : ℝ, 0 < κ ∧
    Tendsto (fun n : ℕ => sg L α n * L^n * (n:ℝ)^α / (n.factorial : ℝ)) atTop (𝓝 κ) := by
  have hL := hp.hL1
  have ha := hp.ha2
  have hs : 0 < 3 - α := by linarith
  refine ⟨1 / Real.Gamma (3 - α), by have := Real.Gamma_pos_of_pos hs; positivity, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 3]
  have t1 : Tendsto (fun m : ℕ => 1 / Real.GammaSeq (3 - α) m) atTop (𝓝 (1 / Real.Gamma (3 - α))) :=
    Tendsto.div tendsto_const_nhds (Real.GammaSeq_tendsto_Gamma _) (Real.Gamma_pos_of_pos hs).ne'
  have t0 : Tendsto (fun m : ℕ => 1 / (m:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have t2 : Tendsto (fun m : ℕ => (1 / (1 + 3 * (1 / (m:ℝ)))) ^ (3 - α)) atTop (𝓝 1) := by
    have : Tendsto (fun m : ℕ => 1 / (1 + 3 * (1 / (m:ℝ)))) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1:ℝ))).div ((tendsto_const_nhds (x := (1:ℝ))).add (t0.const_mul 3)) (by norm_num)
      rw [mul_zero, add_zero, div_one] at this
      exact this
    have := this.rpow_const (p := 3 - α) (Or.inl one_ne_zero)
    simpa using this
  have t3 : Tendsto (fun m : ℕ => (1 + 3 * (1 / (m:ℝ)))^2 / ((1 + 2 * (1 / (m:ℝ))) * (1 + 1 / (m:ℝ)))) atTop (𝓝 1) := by
    have a := ((tendsto_const_nhds (x := (1:ℝ))).add (t0.const_mul 3)).pow 2
    have b := ((tendsto_const_nhds (x := (1:ℝ))).add (t0.const_mul 2)).mul ((tendsto_const_nhds (x := (1:ℝ))).add t0)
    have := a.div b (by norm_num)
    simp only [mul_zero, add_zero, one_pow, mul_one, div_one] at this
    exact this
  have t := (t1.mul t2).mul t3
  rw [mul_one, mul_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hP : ∏ i ∈ Ico 3 (m + 3 + 1), ((i:ℝ) - α) = ∏ j ∈ range (m+1), (3 - α + j) := by
    rw [Finset.prod_Ico_eq_prod_range]
    apply Finset.prod_congr (by congr 1)
    intro i _; push_cast; ring
  have hPp : 0 < ∏ j ∈ range (m+1), (3 - α + (j:ℝ)) := Finset.prod_pos fun j _ => by positivity
  rw [sg, hP, Real.GammaSeq]
  have f : ((m+3).factorial : ℝ) = (m+3) * (m+2) * (m+1) * m.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [f]
  have e1 : 1 / (1 + 3 * (1 / (m:ℝ))) = m / (m+3) := by field_simp
  rw [e1, Real.div_rpow hm0.le (by positivity)]
  have e2 : ((m:ℝ)+3) ^ (3 - α) = (m+3)^3 / (m+3)^α := by
    rw [Real.rpow_sub (by positivity)]; norm_cast
  rw [e2]
  have r1 : (0:ℝ) < (m:ℝ)^(3-α) := Real.rpow_pos_of_pos hm0 _
  have r2 : (0:ℝ) < ((m:ℝ)+3)^α := Real.rpow_pos_of_pos (by positivity) _
  have hLn : 0 < L^(m+3) := by positivity
  have hF : (0:ℝ) < m.factorial := by positivity
  push_cast
  set P := ∏ j ∈ range (m+1), (3 - α + (j:ℝ))
  set y := ((m:ℝ)+3)^α
  set z := (m:ℝ)^(3-α)
  have e3 : (1 + 3 * (1 / (m:ℝ)))^2 / ((1 + 2 * (1 / (m:ℝ))) * (1 + 1 / (m:ℝ))) = (m+3)^2 / ((m+2) * (m+1)) := by
    field_simp
  rw [e3]
  field_simp

theorem phi_asymp (h : Seq φ) (hp : Par L α) : ∃ κ : ℝ, 0 < κ ∧
    Tendsto (fun n : ℕ => φ n * L^n * (n:ℝ)^α / (n.factorial : ℝ)) atTop (𝓝 κ) := by
  obtain ⟨C, K, hr⟩ := ren h hp
  obtain ⟨l, hl, hT⟩ := REN.conv hr
  obtain ⟨κ, hκ, hS⟩ := sg_asymp hp
  refine ⟨l * κ, by positivity, (hT.mul hS).congr fun n => ?_⟩
  have := sg_pos hp n
  field_simp

lemma par8 : Par (Real.log 8) (3/4 + 5/7 * Real.log 8) := by
  have h0 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  refine ⟨?_, ?_, ?_, ?_, Real.exp_log (by norm_num), rfl⟩ <;> rw [h0] <;> linarith

end OMA.A293456.PSL

namespace OMA.A293456.SOL
open OMA.A293456.PSL

def IsSol (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 0 ∧ PowerSeries.coeff 1 A = 1 ∧
    PowerSeries.subst (9 * PowerSeries.X - 8 * A) A = PowerSeries.X - 49 * PowerSeries.X ^ 2

noncomputable def ph (A : PowerSeries ℚ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then 1 else 448 * ((coeff n A : ℚ) : ℝ) / (-56)^n

noncomputable def ff (A : PowerSeries ℚ) : PowerSeries ℚ := 9 * PowerSeries.X - 8 * A

lemma six (n : ℕ) (f : ℚ⟦X⟧) (k : ℕ) [k.AtLeastTwo] : coeff n ((OfNat.ofNat k : ℚ⟦X⟧) * f) = (OfNat.ofNat k : ℚ) * coeff n f := by
  have : (OfNat.ofNat k : ℚ⟦X⟧) = C (OfNat.ofNat k : ℚ) := (map_ofNat C k).symm
  rw [this, coeff_C_mul]

variable {A : PowerSeries ℚ}

lemma ff_coeff (A : PowerSeries ℚ) (n : ℕ) : coeff n (ff A) = 9 * (if n = 1 then 1 else 0) - 8 * coeff n A := by
  rw [ff, map_sub, six, six, coeff_X]

lemma ff_low (h : IsSol A) : coeff 0 (ff A) = 0 := by
  rw [ff_coeff]; have := h.1; simp at this ⊢; exact this

lemma ff_pow_low (h : IsSol A) (k n : ℕ) (hn : n < k) : coeff n ((ff A)^k) = 0 := by
  have : (X : ℚ⟦X⟧)^k ∣ (ff A)^k := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simpa using ff_low h)) k
  exact X_pow_dvd_iff.mp this n hn

lemma ff_diag (h : IsSol A) (n : ℕ) : coeff n ((ff A)^n) = 1 := by
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr (show constantCoeff (ff A) = 0 by simpa using ff_low h)
  have h1 : coeff 1 (ff A) = 1 := by rw [ff_coeff, h.2.1]; norm_num
  rw [hu] at h1 ⊢
  have hu0 : constantCoeff u = 1 := by
    have : coeff (0+1) (X * u) = coeff 0 u := coeff_succ_X_mul 0 u
    rw [zero_add, h1] at this
    simpa using this.symm
  rw [mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_pow, hu0, one_pow]

lemma eqn (h : IsSol A) (n : ℕ) : ∑ k ∈ range (n+1), coeff k A * coeff n ((ff A)^k) = coeff n (X - 49 * X^2 : ℚ⟦X⟧) := by
  rw [← h.2.2]
  have hs : HasSubst (ff A) := HasSubst.of_constantCoeff_zero' (by simpa using ff_low h)
  change _ = coeff n (subst (ff A) A)
  rw [coeff_subst' hs]
  simp only [smul_eq_mul]
  symm
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hcon
  exact hk (by rw [ff_pow_low h k n (by omega), mul_zero])

lemma rhs_coeff (n : ℕ) : coeff n (X - 49 * X^2 : ℚ⟦X⟧) = (if n = 1 then 1 else 0) - 49 * (if n = 2 then 1 else 0) := by
  rw [map_sub, six, coeff_X, coeff_X_pow]

lemma rec_q (h : IsSol A) (n : ℕ) (hn : 2 ≤ n) :
    -7 * coeff n A + ∑ k ∈ Ico 2 n, coeff k A * coeff n ((ff A)^k) = - 49 * (if n = 2 then 1 else 0) := by
  have e := eqn h n
  rw [rhs_coeff, if_neg (by omega), Finset.sum_range_succ, ff_diag h, mul_one, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega)] at e
  have h0 : coeff 0 A = 0 := by simpa using h.1
  rw [h0, h.2.1, pow_one, ff_coeff, if_neg (by omega)] at e
  simp only [zero_add, one_mul, zero_mul, Nat.reduceAdd] at e
  linarith

lemma ph_map (h : IsSol A) : PowerSeries.map (algebraMap ℚ ℝ) (ff A) = C (-1/56 : ℝ) * rescale (-56 : ℝ) (mk (ph A)) := by
  ext n
  rw [coeff_map, ff_coeff, coeff_C_mul, coeff_rescale, coeff_mk, ph]
  have h0 : coeff 0 A = 0 := by simpa using h.1
  rcases n with _ | _ | n
  · simp [h0]
  · simp [h.2.1]; norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have : ((-56:ℝ))^(n+1+1) ≠ 0 := by positivity
    simp only [map_sub, map_mul, eq_ratCast]
    push_cast
    field_simp
    ring

lemma pow_map (h : IsSol A) (k n : ℕ) : ((coeff n ((ff A)^k) : ℚ) : ℝ) = (-1/56)^k * (-56)^n * coeff n ((mk (ph A))^k) := by
  have e : ((coeff n ((ff A)^k) : ℚ) : ℝ) = coeff n ((PowerSeries.map (algebraMap ℚ ℝ) (ff A))^k) := by
    rw [← map_pow, coeff_map]; simp
  rw [e, ph_map h, mul_pow, ← map_pow, ← map_pow, coeff_C_mul, coeff_rescale]
  ring

lemma ph_ge (A : PowerSeries ℚ) (k : ℕ) (hk : 2 ≤ k) : ((coeff k A : ℚ) : ℝ) * (-1/56)^k = ph A k / 448 := by
  rw [ph, if_neg (by omega), if_neg (by omega)]
  have : (-1/56 : ℝ)^k = 1 / (-56)^k := by rw [← one_div_pow]; congr 1; norm_num
  rw [this]; ring

lemma seq (h : IsSol A) : Seq (ph A) := by
  refine ⟨by simp [ph], by simp [ph], ?_, ?_⟩
  · have e := rec_q h 2 le_rfl
    simp at e
    have : coeff 2 A = 7 := by linarith
    rw [ph, if_neg (by norm_num), if_neg (by norm_num), this]; norm_num
  · intro n hn
    have e := rec_q h n (by omega)
    rw [if_neg (by omega), mul_zero] at e
    have e2 := congrArg (fun q : ℚ => (q : ℝ)) e
    push_cast at e2
    have e3 : ∑ k ∈ Ico 2 n, ((coeff k A : ℚ) : ℝ) * ((coeff n ((ff A)^k) : ℚ) : ℝ) = (-56)^n / 448 * ∑ k ∈ Ico 2 n, ph A k * coeff n ((mk (ph A))^k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [pow_map h]
      have := ph_ge A k hk.1
      calc _ = (((coeff k A : ℚ) : ℝ) * (-1/56)^k) * ((-56)^n * coeff n ((mk (ph A))^k)) := by ring
        _ = _ := by rw [this]; ring
    rw [e3] at e2
    have hne : ((-56:ℝ))^n ≠ 0 := by positivity
    have e4 : ((coeff n A : ℚ) : ℝ) = (-56)^n / 448 * ph A n := by
      rw [ph, if_neg (by omega), if_neg (by omega)]; field_simp
    rw [e4] at e2
    have : (-56:ℝ)^n / 448 * (7 * ph A n - ∑ k ∈ Ico 2 n, ph A k * coeff n ((mk (ph A))^k)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (by positivity)
    · linarith

theorem asymp : ∀ A : PowerSeries ℚ, IsSol A →
      ∃ c : ℝ,
        Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ((PowerSeries.coeff n A : ℚ) : ℝ))
          (fun n : ℕ => (-1) ^ n * c * (56 / Real.log 8) ^ n * (n.factorial : ℝ) /
            (n : ℝ) ^ ((6 : ℝ) / 8 + 5 * Real.log 8 / 7)) := by
  intro A hA
  obtain ⟨κ, hκ, hT⟩ := phi_asymp (seq hA) par8
  refine ⟨κ / 448, ?_⟩
  have hL : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hα : (6 : ℝ) / 8 + 5 * Real.log 8 / 7 = 3/4 + 5/7 * Real.log 8 := by ring
  rw [hα]
  apply (Asymptotics.isEquivalent_iff_tendsto_one _).mpr
  · have := hT.div_const κ
    rw [div_self hκ.ne'] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have r : 0 < (n:ℝ) ^ ((3:ℝ)/4 + 5/7 * Real.log 8) := Real.rpow_pos_of_pos hn0 _
    have hne : ((-56:ℝ))^n ≠ 0 := by positivity
    have e4 : ((coeff n A : ℚ) : ℝ) = (-56)^n / 448 * ph A n := by
      rw [ph, if_neg (by omega), if_neg (by omega)]; field_simp
    simp only [Pi.div_apply]
    rw [e4, div_pow, show (-56:ℝ)^n = (-1)^n * 56^n by rw [← mul_pow]; norm_num]
    have h1 : ((-1:ℝ))^n ≠ 0 := by positivity
    have hF : (0:ℝ) < n.factorial := by positivity
    field_simp
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have r : 0 < (n:ℝ) ^ ((3:ℝ)/4 + 5/7 * Real.log 8) := Real.rpow_pos_of_pos hn0 _
    have h1 : ((-1:ℝ))^n ≠ 0 := by positivity
    positivity

end OMA.A293456.SOL
end SecF

theorem OMA.solution : type_of% @OMA.S_oeis_a293456.main := by
  intro A hA
  exact OMA.A293456.SOL.asymp A hA
