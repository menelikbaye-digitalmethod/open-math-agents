import OMAStatements.S_oeis_a266891

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Polynomial Filter Asymptotics Finset Real
open scoped Topology

namespace OMA.S_oeis_a266891.Proof

/-! ### Part 1: Elementary Polynomial and Summation Lemmas -/

private lemma coeff_mul_ge (p q : ℕ[X]) (i j : ℕ) :
    p.coeff i * q.coeff j ≤ (p * q).coeff (i + j) := by
  rw [Polynomial.coeff_mul]
  exact single_le_sum (f := fun x : ℕ × ℕ => p.coeff x.1 * q.coeff x.2) (a := (i, j))
    (fun _ _ => Nat.zero_le _) (by simp)

private lemma coeff_zero_one_add_C_mul_X_pow (d : ℕ) (hd : 1 ≤ d) :
    (1 + C d * X ^ d : ℕ[X]).coeff 0 = 1 := by
  simp [Polynomial.coeff_one, Nat.ne_of_lt hd]

private lemma coeff_d_one_add_C_mul_X_pow (d : ℕ) (hd : 1 ≤ d) :
    (1 + C d * X ^ d : ℕ[X]).coeff d = d := by
  simp [Polynomial.coeff_one, Nat.ne_of_gt hd]

private lemma coeff_pow_one_add_C_mul_X_pow_ge_one (d : ℕ) (hd : 1 ≤ d) :
    ∀ m j : ℕ, j ≤ m → 1 ≤ ((1 + C d * X ^ d : ℕ[X]) ^ m).coeff (j * d)
  | 0, j, hj => by
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; simp
  | m + 1, 0, _ => by
      have h0 := coeff_pow_one_add_C_mul_X_pow_ge_one d hd m 0 (Nat.zero_le m)
      rw [pow_succ, zero_mul]
      have hmul := coeff_mul_ge ((1 + C d * X ^ d : ℕ[X]) ^ m) (1 + C d * X ^ d) 0 0
      rw [coeff_zero_one_add_C_mul_X_pow d hd, mul_one, zero_add] at hmul
      exact le_trans (by simpa using h0) hmul
  | m + 1, j + 1, hj => by
      have hj' : j ≤ m := Nat.le_of_succ_le_succ hj
      have ih := coeff_pow_one_add_C_mul_X_pow_ge_one d hd m j hj'
      rw [pow_succ, add_mul, one_mul]
      have hmul := coeff_mul_ge ((1 + C d * X ^ d : ℕ[X]) ^ m) (1 + C d * X ^ d) (j * d) d
      rw [coeff_d_one_add_C_mul_X_pow d hd] at hmul
      calc
        1 = 1 * 1 := by ring
        _ ≤ ((1 + C d * X ^ d : ℕ[X]) ^ m).coeff (j * d) * d := Nat.mul_le_mul ih hd
        _ ≤ _ := hmul

private lemma coeff_pow_one_add_C_mul_X_pow_top (d : ℕ) (hd : 1 ≤ d) :
    ∀ m : ℕ, d ^ m ≤ ((1 + C d * X ^ d : ℕ[X]) ^ m).coeff (m * d)
  | 0 => by simp
  | m + 1 => by
      have ih := coeff_pow_one_add_C_mul_X_pow_top d hd m
      rw [pow_succ, pow_succ, add_mul, one_mul]
      have hmul := coeff_mul_ge ((1 + C d * X ^ d : ℕ[X]) ^ m) (1 + C d * X ^ d) (m * d) d
      rw [coeff_d_one_add_C_mul_X_pow d hd] at hmul
      exact le_trans (Nat.mul_le_mul_right d ih) hmul

private lemma coeff_prod_ge {s : Finset ℕ} (f : ℕ → ℕ[X]) (g : ℕ → ℕ) :
    (∏ k ∈ s, (f k).coeff (g k)) ≤ (∏ k ∈ s, f k).coeff (∑ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha, sum_insert ha]
      exact le_trans (Nat.mul_le_mul_left _ ih) (coeff_mul_ge _ _ _ _)

private noncomputable def Q (K : ℕ) : ℕ[X] :=
  ∏ k ∈ Icc 1 K, (1 + C k * X ^ k : ℕ[X]) ^ k

private def S (K : ℕ) : ℕ :=
  ∑ k ∈ Icc 1 K, k ^ 2

private lemma S_zero : S 0 = 0 := by simp [S]

private lemma S_succ (K : ℕ) : S (K + 1) = S K + (K + 1) ^ 2 := by
  unfold S
  rw [sum_Icc_succ_top (by omega)]

private lemma Q_succ (K : ℕ) :
    Q (K + 1) = Q K * (1 + C (K + 1) * X ^ (K + 1) : ℕ[X]) ^ (K + 1) := by
  unfold Q
  rw [prod_Icc_succ_top (by omega)]

private lemma le_S (K : ℕ) : K ≤ S K := by
  induction K with
  | zero => simp [S]
  | succ k ih =>
      rw [S_succ]
      nlinarith

private lemma six_mul_S (K : ℕ) : 6 * S K = K * (K + 1) * (2 * K + 1) := by
  induction K with
  | zero => simp [S]
  | succ k ih =>
      rw [S_succ]
      linarith [ih]

private lemma two_mul_sum_Icc (K : ℕ) :
    2 * (∑ k ∈ Icc 1 K, k) = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
      rw [sum_Icc_succ_top (by omega)]
      linarith [ih]

/-- Greedy subset-sum lemma: every degree `r ≤ S K` has positive coefficient in `Q K`. -/
private lemma Q_coeff_pos (K : ℕ) (hK : 1 ≤ K) : ∀ r ≤ S K, 1 ≤ (Q K).coeff r := by
  induction K, hK using Nat.le_induction with
  | base =>
      intro r hr
      have hS1 : S 1 = 1 := by simp [S]
      rw [hS1] at hr
      have hQ1 : Q 1 = 1 + C 1 * X ^ 1 := by simp [Q]
      rw [hQ1]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
      · simp
      · simp
  | succ K hK ih =>
      intro r hr
      rw [Q_succ]
      rw [S_succ] at hr
      let d := K + 1
      let j := min d (r / d)
      let u := r - j * d
      have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le K)
      have hj_le : j ≤ d := min_le_left _ _
      have hj_mul : j * d ≤ r := by
        calc
          j * d ≤ (r / d) * d := Nat.mul_le_mul_right d (min_le_right _ _)
          _ ≤ r := Nat.div_mul_le_self r d
      have hu_add : u + j * d = r := Nat.sub_add_cancel hj_mul
      have hu_le : u ≤ S K := by
        by_cases hdiv : r / d ≤ d
        · have hj_eq : j = r / d := min_eq_right hdiv
          have hu_eq : u = r % d := by
            dsimp [u]
            rw [hj_eq]
            have hmod := Nat.div_add_mod r d
            rw [mul_comm] at hmod
            omega
          have hrem : r % d < d := Nat.mod_lt r (by omega)
          have : r % d ≤ K := by omega
          exact le_trans (by rw [hu_eq]; exact this) (le_S K)
        · have hj_eq : j = d := min_eq_left (Nat.le_of_not_ge hdiv)
          dsimp [u]
          rw [hj_eq]
          have hd2 : d * d = (K + 1) ^ 2 := by dsimp [d]; ring
          rw [hd2]
          omega
      have h1 := ih u hu_le
      have h2 := coeff_pow_one_add_C_mul_X_pow_ge_one d hd d j hj_le
      have hmul := coeff_mul_ge (Q K) ((1 + C d * X ^ d : ℕ[X]) ^ d) u (j * d)
      rw [hu_add] at hmul
      calc
        1 = 1 * 1 := by ring
        _ ≤ (Q K).coeff u * ((1 + C d * X ^ d : ℕ[X]) ^ d).coeff (j * d) := Nat.mul_le_mul h1 h2
        _ ≤ _ := hmul

/-- Main combinatorial lower bound: if `1 ≤ K ≤ M ≤ n` and `S M - S K ≤ n ≤ S M`,
    then `∏_{k=K+1}^M k^k ≤ a n`. -/
private lemma a_ge_prod_pow {n K M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) (hMn : M ≤ n)
    (hlow : S M - S K ≤ n) (hhigh : n ≤ S M) :
    (∏ k ∈ Icc (K + 1) M, k ^ k) ≤ a n := by
  unfold a
  have hsplit1 : Icc 1 n = Icc 1 M ∪ Icc (M + 1) n := by
    ext x; simp only [mem_union, mem_Icc]; omega
  have hdisj1 : Disjoint (Icc 1 M) (Icc (M + 1) n) := by
    rw [disjoint_left]; intro x hx1 hx2
    simp only [mem_Icc] at hx1 hx2; omega
  have hsplit2 : Icc 1 M = Icc 1 K ∪ Icc (K + 1) M := by
    ext x; simp only [mem_union, mem_Icc]; omega
  have hdisj2 : Disjoint (Icc 1 K) (Icc (K + 1) M) := by
    rw [disjoint_left]; intro x hx1 hx2
    simp only [mem_Icc] at hx1 hx2; omega
  rw [hsplit1, prod_union hdisj1, hsplit2, prod_union hdisj2]
  set R : ℕ[X] := ∏ k ∈ Icc (K + 1) M, (1 + C k * X ^ k : ℕ[X]) ^ k
  set T : ℕ[X] := ∏ k ∈ Icc (M + 1) n, (1 + C k * X ^ k : ℕ[X]) ^ k
  have hS_split : S M = S K + ∑ k ∈ Icc (K + 1) M, k ^ 2 := by
    unfold S
    rw [hsplit2, sum_union hdisj2]
  set D : ℕ := ∑ k ∈ Icc (K + 1) M, k ^ 2
  have hD_le : D ≤ n := by omega
  set r : ℕ := n - D
  have hr_le : r ≤ S K := by omega
  have hr_add : r + D = n := Nat.sub_add_cancel hD_le
  have hQ_pos : 1 ≤ (Q K).coeff r := Q_coeff_pos K hK r hr_le
  have hR_ge : (∏ k ∈ Icc (K + 1) M, k ^ k) ≤ R.coeff D := by
    have h1 := coeff_prod_ge (s := Icc (K + 1) M)
      (fun k => (1 + C k * X ^ k : ℕ[X]) ^ k) (fun k => k * k)
    have hD_eq : ∑ k ∈ Icc (K + 1) M, k * k = D := by
      refine sum_congr rfl ?_
      intro k _; ring
    rw [hD_eq] at h1
    refine le_trans ?_ h1
    refine prod_le_prod' ?_
    intro k hk
    have hk1 : 1 ≤ k := by simp only [mem_Icc] at hk; omega
    exact coeff_pow_one_add_C_mul_X_pow_top k hk1 k
  have hT_pos : 1 ≤ T.coeff 0 := by
    have h1 := coeff_prod_ge (s := Icc (M + 1) n)
      (fun k => (1 + C k * X ^ k : ℕ[X]) ^ k) (fun _ => 0)
    simp only [sum_const_zero] at h1
    refine le_trans ?_ h1
    refine one_le_prod' fun k hk => ?_
    have hk1 : 1 ≤ k := by
      have := (mem_Icc.mp hk).1
      omega
    have h0 := coeff_pow_one_add_C_mul_X_pow_ge_one k hk1 k 0 (Nat.zero_le k)
    rwa [zero_mul] at h0
  have hmul1 := coeff_mul_ge (Q K * R) T n 0
  rw [add_zero] at hmul1
  have hmul2 := coeff_mul_ge (Q K) R r D
  rw [hr_add] at hmul2
  calc
    ∏ k ∈ Icc (K + 1) M, k ^ k
      = 1 * (∏ k ∈ Icc (K + 1) M, k ^ k) * 1 := by ring
    _ ≤ (Q K).coeff r * R.coeff D * T.coeff 0 :=
        Nat.mul_le_mul (Nat.mul_le_mul hQ_pos hR_ge) hT_pos
    _ ≤ (Q K * R).coeff n * T.coeff 0 := Nat.mul_le_mul_right _ hmul2
    _ ≤ (Q K * R * T).coeff n := hmul1

/-! ### Part 2: Polynomial Evaluation Upper Bound -/

private lemma coeff_mul_pow_le_eval₂ (p : ℕ[X]) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (p.coeff n : ℝ) * x ^ n ≤ p.eval₂ (Nat.castRingHom ℝ) x := by
  rw [Polynomial.eval₂_eq_sum]
  by_cases hn : n ∈ p.support
  · exact single_le_sum (f := fun i => (p.coeff i : ℝ) * x ^ i)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)) hn
  · rw [Polynomial.notMem_support_iff.mp hn]
    simp only [Nat.cast_zero, zero_mul]
    exact sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _))

private lemma log_a_le_tilted (n : ℕ) (ha : 0 < a n) {t : ℝ} :
    log (a n : ℝ) ≤
      (n : ℝ) * t +
        ∑ k ∈ Icc 1 n, (k : ℝ) * log (1 + (k : ℝ) * exp (-(k : ℝ) * t)) := by
  set x : ℝ := exp (-t)
  have hx_pos : 0 < x := exp_pos _
  set P : ℕ[X] := ∏ k ∈ Icc 1 n, (1 + C k * X ^ k : ℕ[X]) ^ k
  have hle : (a n : ℝ) * x ^ n ≤ P.eval₂ (Nat.castRingHom ℝ) x :=
    coeff_mul_pow_le_eval₂ P n (le_of_lt hx_pos)
  have heval : P.eval₂ (Nat.castRingHom ℝ) x =
      ∏ k ∈ Icc 1 n, (1 + (k : ℝ) * exp (-(k : ℝ) * t)) ^ k := by
    simp only [P, Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, Polynomial.eval₂_add,
      Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    refine prod_congr rfl ?_
    intro k _
    have hxk : x ^ k = exp (-(k : ℝ) * t) := by
      dsimp [x]
      rw [← exp_nat_mul]
      congr 1; ring
    rw [hxk]
    simp
  rw [heval] at hle
  have hpos_lhs : 0 < (a n : ℝ) * x ^ n := mul_pos (Nat.cast_pos.mpr ha) (pow_pos hx_pos n)
  have hlog := log_le_log hpos_lhs hle
  rw [log_mul (ne_of_gt (Nat.cast_pos.mpr ha)) (ne_of_gt (pow_pos hx_pos n)),
    log_pow, log_exp] at hlog
  have hlog_prod :
      log (∏ k ∈ Icc 1 n, (1 + (k : ℝ) * exp (-(k : ℝ) * t)) ^ k) =
        ∑ k ∈ Icc 1 n, (k : ℝ) * log (1 + (k : ℝ) * exp (-(k : ℝ) * t)) := by
    rw [log_prod]
    · refine sum_congr rfl ?_
      intro k _
      rw [log_pow]
    · intro k _
      exact ne_of_gt (pow_pos (by positivity) k)
  rw [hlog_prod] at hlog
  linarith

/-! ### Part 3: Analytic Tail and Region Bounds for `F_n(t)` -/

private lemma sum_exp_neg_le (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∑ j ∈ Icc 1 N, exp (-(j : ℝ) * a) ≤ 1 / a := by
  set r : ℝ := exp (-a)
  have hr_pos : 0 < r := exp_pos _
  have hr_lt : r < 1 := by
    dsimp [r]; rw [exp_lt_one_iff]; linarith
  have hsum : ∑ j ∈ Icc 1 N, exp (-(j : ℝ) * a) = r * ∑ j ∈ range N, r ^ j := by
    rw [mul_sum]
    refine sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Icc] at hj; simp only [mem_range]; omega
    · intro j1 hj1 j2 hj2 h
      simp only [mem_Icc] at hj1 hj2; omega
    · intro j hj
      simp only [mem_range] at hj
      refine ⟨j + 1, ?_, by omega⟩
      simp only [mem_Icc]; omega
    · intro j hj
      simp only [mem_Icc] at hj
      have hj_eq : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hj_eq]
      rw [← pow_succ', show r ^ ((j - 1) + 1) = exp (-(((j - 1 + 1 : ℕ) : ℝ) * a)) by
        dsimp [r]; rw [← exp_nat_mul]; ring_nf]
      congr 1; ring
  rw [hsum, geom_sum_eq (ne_of_lt hr_lt)]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  have hnum : r * (r ^ N - 1) / (r - 1) = r * (1 - r ^ N) / (1 - r) := by
    have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hr_lt)
    have h1r : 1 - r ≠ 0 := ne_of_gt h1mr
    field_simp
    ring
  rw [mul_div_assoc', hnum]
  have hle1 : r * (1 - r ^ N) / (1 - r) ≤ r / (1 - r) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt h1mr)
    have : 0 ≤ r ^ N := pow_nonneg (le_of_lt hr_pos) N
    nlinarith
  refine le_trans hle1 ?_
  have hexp : a ≤ exp a - 1 := by linarith [add_one_le_exp a]
  have hinv : r / (1 - r) = 1 / (exp a - 1) := by
    dsimp [r]
    rw [exp_neg]
    have hexp_pos : 0 < exp a := exp_pos a
    have hexp_gt : 1 < exp a := one_lt_exp_iff.mpr ha
    have hne : exp a - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hexp_gt)
    field_simp
  rw [hinv]
  exact one_div_le_one_div_of_le ha hexp

private lemma sum_sq_exp_neg_le (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ j ∈ Icc 1 N, (j : ℝ) ^ 2 * exp (-(j : ℝ) * t) ≤ 32 / t ^ 3 := by
  have hterm : ∀ j ∈ Icc 1 N,
      (j : ℝ) ^ 2 * exp (-(j : ℝ) * t) ≤ (16 / t ^ 2) * exp (-(j : ℝ) * (t / 2)) := by
    intro j _
    set u : ℝ := (j : ℝ) * t / 4
    have hu_nn : 0 ≤ u := by positivity
    have hu_le : u ≤ exp u := by linarith [add_one_le_exp u]
    have hu2 : u ^ 2 ≤ exp (2 * u) := by
      have := sq_le_sq' (by linarith [exp_pos u]) hu_le
      rwa [← exp_nat_mul, show ((2 : ℕ) : ℝ) * u = 2 * u by norm_num] at this
    have hsplit : exp (-(j : ℝ) * t) =
        exp (-(2 * u)) * exp (-(j : ℝ) * (t / 2)) := by
      rw [← exp_add]; congr 1; dsimp [u]; ring
    rw [hsplit]
    have hbound : (j : ℝ) ^ 2 * exp (-(2 * u)) ≤ 16 / t ^ 2 := by
      rw [exp_neg, mul_inv_le_iff₀ (exp_pos _)]
      have hju : (j : ℝ) ^ 2 = (16 / t ^ 2) * u ^ 2 := by
        dsimp [u]; field_simp; ring
      rw [hju]
      exact mul_le_mul_of_nonneg_left hu2 (by positivity)
    calc
      (j : ℝ) ^ 2 * (exp (-(2 * u)) * exp (-(j : ℝ) * (t / 2)))
        = ((j : ℝ) ^ 2 * exp (-(2 * u))) * exp (-(j : ℝ) * (t / 2)) := by ring
      _ ≤ (16 / t ^ 2) * exp (-(j : ℝ) * (t / 2)) :=
          mul_le_mul_of_nonneg_right hbound (le_of_lt (exp_pos _))
  calc
    ∑ j ∈ Icc 1 N, (j : ℝ) ^ 2 * exp (-(j : ℝ) * t)
      ≤ ∑ j ∈ Icc 1 N, (16 / t ^ 2) * exp (-(j : ℝ) * (t / 2)) :=
        sum_le_sum hterm
    _ = (16 / t ^ 2) * ∑ j ∈ Icc 1 N, exp (-(j : ℝ) * (t / 2)) := by
        rw [← mul_sum]
    _ ≤ (16 / t ^ 2) * (1 / (t / 2)) :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_le N (half_pos ht)) (by positivity)
    _ = 32 / t ^ 3 := by field_simp; ring

private lemma F_sum_upper_bound (n : ℕ) {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1 / 10) :
    let m : ℕ := Nat.ceil ((1 / t) * log (1 / t))
    ∑ k ∈ Icc 1 n, (k : ℝ) * log (1 + (k : ℝ) * exp (-(k : ℝ) * t)) ≤
      log (2 * (m : ℝ)) * ((m : ℝ) * ((m : ℝ) + 1) / 2) -
        t * (m : ℝ) ^ 3 / 3 + 2 * (m : ℝ) ^ 2 + 64 / t ^ 2 := by
  intro m
  have h1t_ge : 10 ≤ 1 / t := by rw [le_div_iff₀ ht_pos]; linarith
  have hexp2 : exp 2 < 10 := by
    have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    have h2 : exp 2 = exp 1 * exp 1 := by
      rw [← exp_add]; norm_num
    rw [h2]; nlinarith [exp_pos 1]
  have hlog_gt2 : 2 < log (1 / t) := by
    rw [lt_log_iff_exp_lt (by positivity)]
    linarith
  have hm_ge : (1 / t) * log (1 / t) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < (1 / t) * log (1 / t) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_pos : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
  have hmt_ge : log (1 / t) ≤ (m : ℝ) * t := by
    have h1 := mul_le_mul_of_nonneg_right hm_ge (le_of_lt ht_pos)
    have h2 : (1 / t) * log (1 / t) * t = log (1 / t) := by field_simp
    linarith
  have hmt_lt : (m : ℝ) * t < log (1 / t) + t := by
    have := mul_lt_mul_of_pos_right hm_lt ht_pos
    have hsimp : ((1 / t) * log (1 / t) + 1) * t = log (1 / t) + t := by
      field_simp
    rwa [hsimp] at this
  have hexp_t_le2 : exp t ≤ 2 := by
    have h1 : 1 - t ≤ exp (-t) := by linarith [add_one_le_exp (-t)]
    have h2 : (1 / 2 : ℝ) ≤ exp (-t) := by linarith
    rw [exp_neg] at h2
    have := mul_le_mul_of_nonneg_right h2 (le_of_lt (exp_pos t))
    rw [inv_mul_cancel₀ (ne_of_gt (exp_pos t))] at this
    linarith
  have hmt_le_logm : (m : ℝ) * t ≤ log (m : ℝ) := by
    have ht_lt_loglog : t < log (log (1 / t)) := by
      rw [lt_log_iff_exp_lt (by linarith)]
      linarith
    have hlogm_ge : log (1 / t) + log (log (1 / t)) ≤ log (m : ℝ) := by
      rw [← log_mul (by positivity) (by linarith)]
      exact log_le_log (by positivity) hm_ge
    linarith
  -- Split the sum into `k ≤ m` and `m < k`
  have hsplit := (sum_filter_add_sum_filter_not (Icc 1 n) (fun k => k ≤ m)
    (fun k => (k : ℝ) * log (1 + (k : ℝ) * exp (-(k : ℝ) * t)))).symm
  rw [hsplit]
  -- Region 1: `k ≤ m`
  have hpart1 :
      ∑ k ∈ (Icc 1 n).filter (fun k => k ≤ m),
          (k : ℝ) * log (1 + (k : ℝ) * exp (-(k : ℝ) * t)) ≤
        log (2 * (m : ℝ)) * ((m : ℝ) * ((m : ℝ) + 1) / 2) - t * (m : ℝ) ^ 3 / 3 := by
    have hsub : (Icc 1 n).filter (fun k => k ≤ m) ⊆ Icc 1 m := by
      intro k hk
      simp only [mem_filter, mem_Icc] at hk ⊢
      exact ⟨hk.1.1, hk.2⟩
    have hle_full :
        ∑ k ∈ (Icc 1 n).filter (fun k => k ≤ m),
            (k : ℝ) * log (1 + (k : ℝ) * exp (-(k : ℝ) * t)) ≤
          ∑ k ∈ Icc 1 m,
            (k : ℝ) * log (1 + (k : ℝ) * exp (-(k : ℝ) * t)) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg k) (le_of_lt (exp_pos (-(k : ℝ) * t)))])))
    refine le_trans hle_full ?_
    have hterm : ∀ k ∈ Icc 1 m,
        (k : ℝ) * log (1 + (k : ℝ) * exp (-(k : ℝ) * t)) ≤
          (k : ℝ) * (log (2 * (m : ℝ)) - (k : ℝ) * t) := by
      intro k hk
      simp only [mem_Icc] at hk
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hkm : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk.2
      have hkt : (k : ℝ) * t ≤ log (m : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hkm (le_of_lt ht_pos)) hmt_le_logm
      have h1le : 1 ≤ (m : ℝ) * exp (-(k : ℝ) * t) := by
        rw [neg_mul, exp_neg, le_mul_inv_iff₀ (exp_pos _), one_mul]
        exact (le_log_iff_exp_le hm_pos).mp hkt
      have h2le : (k : ℝ) * exp (-(k : ℝ) * t) ≤ (m : ℝ) * exp (-(k : ℝ) * t) :=
        mul_le_mul_of_nonneg_right hkm (le_of_lt (exp_pos _))
      have hadd : 1 + (k : ℝ) * exp (-(k : ℝ) * t) ≤
          2 * (m : ℝ) * exp (-(k : ℝ) * t) := by linarith
      have hlog := log_le_log (by positivity) hadd
      rw [log_mul (by positivity) (ne_of_gt (exp_pos _)), log_exp] at hlog
      linarith
    refine le_trans (sum_le_sum hterm) ?_
    have hexpand :
        ∑ k ∈ Icc 1 m, (k : ℝ) * (log (2 * (m : ℝ)) - (k : ℝ) * t) =
          log (2 * (m : ℝ)) * (∑ k ∈ Icc 1 m, (k : ℝ)) -
            t * (∑ k ∈ Icc 1 m, (k : ℝ) ^ 2) := by
      simp_rw [mul_sub, sum_sub_distrib]
      congr 1
      · rw [mul_sum]; refine sum_congr rfl (fun k _ => by ring)
      · rw [mul_sum]; refine sum_congr rfl (fun k _ => by ring)
    rw [hexpand]
    have hsum1 : ∑ k ∈ Icc 1 m, (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      have hreal : ((2 * ∑ k ∈ Icc 1 m, k : ℕ) : ℝ) = ((m * (m + 1) : ℕ) : ℝ) :=
        congrArg Nat.cast (two_mul_sum_Icc m)
      push_cast at hreal
      linarith
    have hsum2 : (m : ℝ) ^ 3 / 3 ≤ ∑ k ∈ Icc 1 m, (k : ℝ) ^ 2 := by
      have hreal : ((6 * S m : ℕ) : ℝ) = ((m * (m + 1) * (2 * m + 1) : ℕ) : ℝ) :=
        congrArg Nat.cast (six_mul_S m)
      unfold S at hreal
      push_cast at hreal
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    rw [hsum1]
    nlinarith
  -- Region 2: `m < k`
  have hpart2 :
      ∑ k ∈ (Icc 1 n).filter (fun k => ¬ k ≤ m),
          (k : ℝ) * log (1 + (k : ℝ) * exp (-(k : ℝ) * t)) ≤
        2 * (m : ℝ) ^ 2 + 64 / t ^ 2 := by
    have hexp_mt : exp (-(m : ℝ) * t) ≤ t := by
      rw [neg_mul, exp_neg]
      have h1 : 1 / t ≤ exp ((m : ℝ) * t) := (log_le_iff_le_exp (by positivity)).mp hmt_ge
      rw [one_div] at h1
      exact (inv_le_comm₀ (exp_pos _) ht_pos).mpr h1
    have hterm : ∀ k ∈ (Icc 1 n).filter (fun k => ¬ k ≤ m),
        (k : ℝ) * log (1 + (k : ℝ) * exp (-(k : ℝ) * t)) ≤
          (k : ℝ) ^ 2 * exp (-(k : ℝ) * t) := by
      intro k _
      have hlog : log (1 + (k : ℝ) * exp (-(k : ℝ) * t)) ≤
          (k : ℝ) * exp (-(k : ℝ) * t) := by
        linarith [log_le_sub_one_of_pos (show 0 < 1 + (k : ℝ) * exp (-(k : ℝ) * t) by positivity)]
      calc
        (k : ℝ) * log (1 + (k : ℝ) * exp (-(k : ℝ) * t))
          ≤ (k : ℝ) * ((k : ℝ) * exp (-(k : ℝ) * t)) :=
            mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
        _ = (k : ℝ) ^ 2 * exp (-(k : ℝ) * t) := by ring
    refine le_trans (sum_le_sum hterm) ?_
    have hshift :
        ∑ k ∈ (Icc 1 n).filter (fun k => ¬ k ≤ m), (k : ℝ) ^ 2 * exp (-(k : ℝ) * t) ≤
          ∑ j ∈ Icc 1 n, ((m : ℝ) + (j : ℝ)) ^ 2 * exp (-((m : ℝ) + (j : ℝ)) * t) := by
      have hbij :
          ∑ k ∈ (Icc 1 n).filter (fun k => ¬ k ≤ m), (k : ℝ) ^ 2 * exp (-(k : ℝ) * t) =
            ∑ j ∈ ((Icc 1 n).filter (fun k => ¬ k ≤ m)).image (fun k => k - m),
              ((m : ℝ) + (j : ℝ)) ^ 2 * exp (-((m : ℝ) + (j : ℝ)) * t) := by
        rw [sum_image]
        · refine sum_congr rfl ?_
          intro k hk
          simp only [mem_filter, mem_Icc, not_le] at hk
          have hkm : (m : ℝ) + ((k - m : ℕ) : ℝ) = (k : ℝ) := by
            exact_mod_cast (show m + (k - m) = k by omega)
          rw [hkm]
        · intro k1 hk1 k2 hk2 h
          simp only [mem_coe, mem_filter, mem_Icc, not_le] at hk1 hk2
          dsimp only at h
          omega
      rw [hbij]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro j hj
      simp only [mem_image, mem_filter, mem_Icc, not_le] at hj
      rcases hj with ⟨k, ⟨⟨_, hkn⟩, hmk⟩, rfl⟩
      simp only [mem_Icc]
      omega
    refine le_trans hshift ?_
    have hstep : ∀ j ∈ Icc 1 n,
        ((m : ℝ) + (j : ℝ)) ^ 2 * exp (-((m : ℝ) + (j : ℝ)) * t) ≤
          t * (2 * (m : ℝ) ^ 2 * exp (-(j : ℝ) * t) +
            2 * ((j : ℝ) ^ 2 * exp (-(j : ℝ) * t))) := by
      intro j _
      have hexp_split : exp (-((m : ℝ) + (j : ℝ)) * t) =
          exp (-(m : ℝ) * t) * exp (-(j : ℝ) * t) := by
        rw [← exp_add]; congr 1; ring
      rw [hexp_split]
      have hsq : ((m : ℝ) + (j : ℝ)) ^ 2 ≤ 2 * (m : ℝ) ^ 2 + 2 * (j : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((m : ℝ) - (j : ℝ))]
      have h1 := mul_le_mul hsq hexp_mt (le_of_lt (exp_pos _)) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (exp_pos (-(j : ℝ) * t)))
      linarith
    refine le_trans (sum_le_sum hstep) ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hs1 := sum_exp_neg_le n ht_pos
    have hs2 := sum_sq_exp_neg_le n ht_pos
    have hbound :
        t * (2 * (m : ℝ) ^ 2 * (∑ j ∈ Icc 1 n, exp (-(j : ℝ) * t)) +
            2 * (∑ j ∈ Icc 1 n, (j : ℝ) ^ 2 * exp (-(j : ℝ) * t))) ≤
          t * (2 * (m : ℝ) ^ 2 * (1 / t) + 2 * (32 / t ^ 3)) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt ht_pos)
      exact add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity))
        (mul_le_mul_of_nonneg_left hs2 (by positivity))
    refine le_trans hbound ?_
    have heq : t * (2 * (m : ℝ) ^ 2 * (1 / t) + 2 * (32 / t ^ 3)) = 2 * (m : ℝ) ^ 2 + 64 / t ^ 2 := by
      field_simp; ring
    linarith
  linarith

/-! ### Part 4: Asymptotic Limits and Final Proof -/

private noncomputable def L (n : ℕ) : ℝ :=
  (3 * (n : ℝ)) ^ (2 / 3 : ℝ) * log (n : ℝ) / 6

private lemma tendsto_log_div_rpow_nat {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => log (n : ℝ) / (n : ℝ) ^ r) atTop (nhds 0) :=
  ((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_div_log_nat :
    Tendsto (fun n : ℕ => log (log (n : ℝ)) / log (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
    simpa [rpow_one] using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  exact h1.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_log_nat : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_three_mul_rpow (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (3 * (n : ℝ)) ^ r) atTop atTop :=
  (tendsto_rpow_atTop hr).comp
    ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).mpr tendsto_natCast_atTop_atTop)

private lemma rpow_three_mul_cube (x : ℝ) (hx : 0 ≤ x) :
    ((3 * x) ^ (1 / 3 : ℝ)) ^ 3 = 3 * x := by
  rw [← rpow_natCast, ← rpow_mul (by positivity)]
  norm_num

private lemma rpow_three_mul_sq (x : ℝ) (hx : 0 ≤ x) :
    ((3 * x) ^ (1 / 3 : ℝ)) ^ 2 = (3 * x) ^ (2 / 3 : ℝ) := by
  rw [← rpow_natCast, ← rpow_mul (by positivity)]
  norm_num

private lemma L_eq_target_leading (n : ℕ) :
    L n = (n : ℝ) ^ (2 / 3 : ℝ) * log (n : ℝ) / (2 * (3 : ℝ) ^ (1 / 3 : ℝ)) := by
  unfold L
  rw [mul_rpow (by norm_num) (Nat.cast_nonneg n)]
  have h3 : (3 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
    rw [← rpow_add (by norm_num)]; norm_num
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  field_simp
  linear_combination 2 * (n : ℝ) ^ (2 / 3 : ℝ) * log (n : ℝ) * h3

private lemma target_isEquivalent_L :
    (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) * (2 * log (3 * (n : ℝ)) - 3) /
        (4 * (3 : ℝ) ^ (1 / 3 : ℝ))) ~[atTop] L := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Tendsto (fun n : ℕ => 1 + (2 * log 3 - 3) / (2 * log (n : ℝ)))
        atTop (nhds 1) := by
      have h0 : Tendsto (fun n : ℕ => (2 * log 3 - 3) / (2 * log (n : ℝ)))
          atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_log_nat)
      simpa using tendsto_const_nhds.add h0
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    simp only [Pi.div_apply]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [L_eq_target_leading n, log_mul (by norm_num) (ne_of_gt hn_pos)]
    have hnr_pos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (1 / 3 : ℝ) := by positivity
    field_simp
    ring
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [L_eq_target_leading n]
    have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    positivity

/-- Lower bound asymptotic: eventually `lb n ≤ log (a n) / L n` with `lb → 1`. -/
private lemma eventually_lower_bound :
    ∃ lb : ℕ → ℝ, Tendsto lb atTop (nhds 1) ∧
      ∀ᶠ n in atTop, lb n ≤ log (a n : ℝ) / L n := by
  let M : ℕ → ℕ := fun n => Nat.ceil ((3 * (n : ℝ)) ^ (1 / 3 : ℝ))
  let K : ℕ → ℕ := fun n => Nat.ceil ((6 * (M n : ℝ) ^ 2) ^ (1 / 3 : ℝ))
  let A : ℕ → ℕ := fun n => Nat.ceil ((M n : ℝ) / log (n : ℝ))
  let lb : ℕ → ℝ := fun n =>
    3 * (log (A n : ℝ) / log (n : ℝ)) *
      (((M n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) ^ 2 -
        ((A n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) ^ 2)
  have hM_ratio : Tendsto (fun n : ℕ => (M n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => 1 + 1 / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) atTop (nhds 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_three_mul_rpow (1 / 3) (by norm_num)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hpos : 0 < (3 * (n : ℝ)) ^ (1 / 3 : ℝ) := by positivity
      rw [le_div_iff₀ hpos, one_mul]
      exact Nat.le_ceil _
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hpos : 0 < (3 * (n : ℝ)) ^ (1 / 3 : ℝ) := by positivity
      have hlt : (M n : ℝ) < (3 * (n : ℝ)) ^ (1 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (le_of_lt hpos)
      rw [div_le_iff₀ hpos]
      have : (1 + 1 / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) * (3 * (n : ℝ)) ^ (1 / 3 : ℝ) =
          (3 * (n : ℝ)) ^ (1 / 3 : ℝ) + 1 := by field_simp
      linarith
  have hA_ratio : Tendsto (fun n : ℕ => (A n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) atTop (nhds 0) := by
    have hup : Tendsto (fun n : ℕ =>
        ((M n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) / log (n : ℝ) +
          1 / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => ((M n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) / log (n : ℝ))
          atTop (nhds 0) := hM_ratio.div_atTop tendsto_log_nat
      have h2 : Tendsto (fun n : ℕ => 1 / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) atTop (nhds 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_three_mul_rpow (1 / 3) (by norm_num))
      simpa only [add_zero] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hpos : 0 < (3 * (n : ℝ)) ^ (1 / 3 : ℝ) := by positivity
      have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
      have hlt : (A n : ℝ) < (M n : ℝ) / log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      calc
        (A n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)
          ≤ ((M n : ℝ) / log (n : ℝ) + 1) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ) :=
            div_le_div_of_nonneg_right (le_of_lt hlt) (le_of_lt hpos)
        _ = ((M n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) / log (n : ℝ) +
              1 / (3 * (n : ℝ)) ^ (1 / 3 : ℝ) := by field_simp
  have hlogA_ratio : Tendsto (fun n : ℕ => log (A n : ℝ) / log (n : ℝ)) atTop (nhds (1 / 3)) := by
    have hlow : Tendsto (fun n : ℕ =>
        (1 / 3 : ℝ) + log 3 / (3 * log (n : ℝ)) -
          log (log (n : ℝ)) / log (n : ℝ)) atTop (nhds (1 / 3)) := by
      have h1 : Tendsto (fun n : ℕ => log 3 / (3 * log (n : ℝ))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).mpr tendsto_log_nat)
      simpa using (tendsto_const_nhds.add h1).sub tendsto_log_log_div_log_nat
    have hhigh : Tendsto (fun n : ℕ =>
        (1 / 3 : ℝ) + (log 3 / 3 + log 2) / log (n : ℝ)) atTop (nhds (1 / 3)) := by
      have h1 : Tendsto (fun n : ℕ => (log 3 / 3 + log 2) / log (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_log_nat
      simpa using tendsto_const_nhds.add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
      have hM_ge : (3 * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (M n : ℝ) := Nat.le_ceil _
      have hA_ge : (3 * (n : ℝ)) ^ (1 / 3 : ℝ) / log (n : ℝ) ≤ (A n : ℝ) :=
        le_trans (div_le_div_of_nonneg_right hM_ge (le_of_lt hlog)) (Nat.le_ceil _)
      have hlogA : log ((3 * (n : ℝ)) ^ (1 / 3 : ℝ) / log (n : ℝ)) ≤ log (A n : ℝ) :=
        log_le_log (by positivity) hA_ge
      rw [log_div (by positivity) (ne_of_gt hlog), log_rpow (by positivity),
        log_mul (by norm_num) (ne_of_gt hn_pos)] at hlogA
      rw [le_div_iff₀ hlog]
      have hsimp : ((1 / 3 : ℝ) + log 3 / (3 * log (n : ℝ)) -
          log (log (n : ℝ)) / log (n : ℝ)) * log (n : ℝ) =
          (1 / 3 : ℝ) * (log 3 + log (n : ℝ)) - log (log (n : ℝ)) := by
        field_simp; ring
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 10,
        (tendsto_three_mul_rpow (1 / 3) (by norm_num)).eventually_ge_atTop 2] with n hn h3n
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog : 1 ≤ log (n : ℝ) := by
        rw [le_log_iff_exp_le hn_pos]
        have he : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
        have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hM_le : (M n : ℝ) ≤ (3 * (n : ℝ)) ^ (1 / 3 : ℝ) + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      have hA_le : (A n : ℝ) ≤ (M n : ℝ) / log (n : ℝ) + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      have hA_le2 : (A n : ℝ) ≤ 2 * (3 * (n : ℝ)) ^ (1 / 3 : ℝ) := by
        have hdiv : (M n : ℝ) / log (n : ℝ) ≤ (M n : ℝ) :=
          div_le_self (Nat.cast_nonneg _) hlog
        linarith
      have hA_pos : 0 < (A n : ℝ) := by
        have : 0 < (M n : ℝ) / log (n : ℝ) := by
          have : 0 < (M n : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
          positivity
        exact lt_of_lt_of_le this (Nat.le_ceil _)
      have hlogA : log (A n : ℝ) ≤ log (2 * (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) :=
        log_le_log hA_pos hA_le2
      rw [log_mul (by norm_num) (by positivity), log_rpow (by positivity),
        log_mul (by norm_num) (ne_of_gt hn_pos)] at hlogA
      rw [div_le_iff₀ (by linarith)]
      have hsimp : ((1 / 3 : ℝ) + (log 3 / 3 + log 2) / log (n : ℝ)) * log (n : ℝ) =
          log 2 + (1 / 3 : ℝ) * (log 3 + log (n : ℝ)) := by
        field_simp; ring
      linarith
  have hlb_tendsto : Tendsto lb atTop (nhds 1) := by
    have h := ((tendsto_const_nhds (x := (3 : ℝ))).mul hlogA_ratio).mul
      ((hM_ratio.pow 2).sub (hA_ratio.pow 2))
    simpa [lb] using h
  refine ⟨lb, hlb_tendsto, ?_⟩
  -- Check `K n < A n` and `A n ≤ M n ≤ n` eventually
  have hK_lt_A : ∀ᶠ n in atTop, K n < A n := by
    have hratio : Tendsto (fun n : ℕ =>
        ((6 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (-1 / 9 : ℝ) + 1) *
          (log (n : ℝ) / (n : ℝ) ^ (1 / 9 : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_log_div_rpow_nat (show (0 : ℝ) < 1 / 9 by norm_num))
    filter_upwards [Filter.eventually_ge_atTop 10,
      hratio.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      (tendsto_three_mul_rpow (1 / 3) (by norm_num)).eventually_ge_atTop 2] with n hn hsmall h3n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    have hM_ge : (3 * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (M n : ℝ) := Nat.le_ceil _
    have hM_pos : 0 < (M n : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
    have hK_lt : (K n : ℝ) < (6 * (M n : ℝ) ^ 2) ^ (1 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hA_ge : (M n : ℝ) / log (n : ℝ) ≤ (A n : ℝ) := Nat.le_ceil _
    suffices hreal : (K n : ℝ) < (A n : ℝ) by exact_mod_cast hreal
    have hKM_div : (K n : ℝ) / (M n : ℝ) <
        ((6 : ℝ) ^ (1 / 3 : ℝ) + 1) / (M n : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : (6 * (M n : ℝ) ^ 2) ^ (1 / 3 : ℝ) / (M n : ℝ) =
          (6 : ℝ) ^ (1 / 3 : ℝ) / (M n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [mul_rpow (by norm_num) (by positivity), ← rpow_natCast (M n : ℝ) 2,
          ← rpow_mul (le_of_lt hM_pos), show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = 2 / 3 by norm_num]
        have hM_pow : (M n : ℝ) = (M n : ℝ) ^ (2 / 3 : ℝ) * (M n : ℝ) ^ (1 / 3 : ℝ) := by
          rw [← rpow_add hM_pos]; norm_num
        have hp1 : (0 : ℝ) < (M n : ℝ) ^ (1 / 3 : ℝ) := by positivity
        rw [div_eq_div_iff (ne_of_gt hM_pos) (ne_of_gt hp1)]
        calc
          (6 : ℝ) ^ (1 / 3 : ℝ) * (M n : ℝ) ^ (2 / 3 : ℝ) * (M n : ℝ) ^ (1 / 3 : ℝ)
            = (6 : ℝ) ^ (1 / 3 : ℝ) * ((M n : ℝ) ^ (2 / 3 : ℝ) * (M n : ℝ) ^ (1 / 3 : ℝ)) := by ring
          _ = (6 : ℝ) ^ (1 / 3 : ℝ) * (M n : ℝ) := by rw [← hM_pow]
      have h2 : 1 / (M n : ℝ) ≤ 1 / (M n : ℝ) ^ (1 / 3 : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hM1 : (1 : ℝ) ≤ (M n : ℝ) := by linarith
        simpa using rpow_le_rpow_of_exponent_le hM1 (show (1 / 3 : ℝ) ≤ 1 by norm_num)
      have hdiv := div_lt_div_of_pos_right hK_lt hM_pos
      rw [add_div, h1] at hdiv
      rw [add_div]
      linarith
    have hM_rpow : (3 * (n : ℝ)) ^ (1 / 9 : ℝ) ≤ (M n : ℝ) ^ (1 / 3 : ℝ) := by
      have h := rpow_le_rpow (by positivity) hM_ge (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      rwa [← rpow_mul (by positivity), show (1 / 3 : ℝ) * (1 / 3 : ℝ) = 1 / 9 by norm_num] at h
    have hKM_bound : (K n : ℝ) / (M n : ℝ) * log (n : ℝ) < 1 := by
      have h1 : ((6 : ℝ) ^ (1 / 3 : ℝ) + 1) / (M n : ℝ) ^ (1 / 3 : ℝ) ≤
          ((6 : ℝ) ^ (1 / 3 : ℝ) + 1) / (3 * (n : ℝ)) ^ (1 / 9 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hM_rpow
      have h39 : (1 : ℝ) ≤ (3 : ℝ) ^ (1 / 9 : ℝ) :=
        one_le_rpow (by norm_num) (by norm_num)
      have h3neg : (3 : ℝ) ^ (-1 / 9 : ℝ) = ((3 : ℝ) ^ (1 / 9 : ℝ))⁻¹ := by
        rw [show (-1 / 9 : ℝ) = -(1 / 9 : ℝ) by norm_num, rpow_neg (by norm_num)]
      have h2 : ((6 : ℝ) ^ (1 / 3 : ℝ) + 1) / (3 * (n : ℝ)) ^ (1 / 9 : ℝ) * log (n : ℝ) ≤
          ((6 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (-1 / 9 : ℝ) + 1) *
            (log (n : ℝ) / (n : ℝ) ^ (1 / 9 : ℝ)) := by
        rw [mul_rpow (by norm_num) (le_of_lt hn_pos), h3neg]
        have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (1 / 9 : ℝ) := by positivity
        have hposn : (0 : ℝ) < (n : ℝ) ^ (1 / 9 : ℝ) := by positivity
        have hle1 : ((3 : ℝ) ^ (1 / 9 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h39
        have : ((6 : ℝ) ^ (1 / 3 : ℝ) + 1) / ((3 : ℝ) ^ (1 / 9 : ℝ) * (n : ℝ) ^ (1 / 9 : ℝ)) *
            log (n : ℝ) =
            ((6 : ℝ) ^ (1 / 3 : ℝ) * ((3 : ℝ) ^ (1 / 9 : ℝ))⁻¹ + ((3 : ℝ) ^ (1 / 9 : ℝ))⁻¹) *
              (log (n : ℝ) / (n : ℝ) ^ (1 / 9 : ℝ)) := by
          field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 := mul_lt_mul_of_pos_right hKM_div hlog_pos
      have h4 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog_pos)
      linarith
    have hK_lt_Mlog : (K n : ℝ) < (M n : ℝ) / log (n : ℝ) := by
      rw [lt_div_iff₀ hlog_pos]
      have := mul_lt_mul_of_pos_right hKM_bound hM_pos
      have hsimp : (K n : ℝ) / (M n : ℝ) * log (n : ℝ) * (M n : ℝ) = (K n : ℝ) * log (n : ℝ) := by
        field_simp
      linarith
    linarith
  filter_upwards [Filter.eventually_ge_atTop 100, hK_lt_A,
    hA_ratio.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn hKA hAsmall
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have h3n_pos : 0 < (3 * (n : ℝ)) ^ (1 / 3 : ℝ) := by positivity
  have hM_ge : (3 * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (M n : ℝ) := Nat.le_ceil _
  have hM_lt : (M n : ℝ) < (3 * (n : ℝ)) ^ (1 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (le_of_lt h3n_pos)
  have hM_ge2 : 2 ≤ M n := by
    have : (2 : ℝ) < (3 * (n : ℝ)) ^ (1 / 3 : ℝ) := by
      have h8 : (8 : ℝ) < 3 * (n : ℝ) := by
        have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have := rpow_lt_rpow (by norm_num) h8 (show (0 : ℝ) < 1 / 3 by norm_num)
      rwa [show (8 : ℝ) ^ (1 / 3 : ℝ) = 2 by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, ← rpow_natCast, ← rpow_mul (by norm_num)]
        norm_num] at this
    exact_mod_cast le_of_lt (lt_of_lt_of_le this hM_ge)
  have hM_le_n : M n ≤ n := by
    suffices h : (M n : ℝ) ≤ (n : ℝ) by exact_mod_cast h
    have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcube : (3 * (n : ℝ)) ^ (1 / 3 : ℝ) ≤ (n : ℝ) - 1 := by
      have hle : 3 * (n : ℝ) ≤ ((n : ℝ) - 1) ^ (3 : ℕ) := by
        have hsq : (100 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
        have h3 : ((n : ℝ) - 1) ^ (3 : ℕ) = ((n : ℝ) - 1) * ((n : ℝ) - 1) ^ 2 := by ring
        nlinarith
      have h := rpow_le_rpow (by positivity) hle (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      rwa [← rpow_natCast ((n : ℝ) - 1) 3, ← rpow_mul (by linarith),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, rpow_one] at h
    linarith
  have hA_le_M : A n ≤ M n := by
    have hlt : (A n : ℝ) < (3 * (n : ℝ)) ^ (1 / 3 : ℝ) := by
      have := mul_lt_mul_of_pos_right hAsmall h3n_pos
      rw [div_mul_cancel₀ _ (ne_of_gt h3n_pos)] at this
      linarith
    exact_mod_cast le_of_lt (lt_of_lt_of_le hlt hM_ge)
  have hK_ge1 : 1 ≤ K n := by
    have hpos : 0 < (6 * (M n : ℝ) ^ 2) ^ (1 / 3 : ℝ) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hpos))
  have hK_le_M : K n ≤ M n := le_trans (le_of_lt hKA) hA_le_M
  -- Show `n ≤ S (M n)` and `S (M n) - S (K n) ≤ n`
  have hSM_ge : n ≤ S (M n) := by
    have hcube : 3 * (n : ℝ) ≤ (M n : ℝ) ^ 3 := by
      rw [← rpow_three_mul_cube (n : ℝ) (le_of_lt hn_pos)]
      exact pow_le_pow_left₀ (le_of_lt h3n_pos) hM_ge 3
    have hnat_cube : 3 * n ≤ (M n) ^ 3 := by exact_mod_cast hcube
    have h6 := six_mul_S (M n)
    nlinarith
  have hSM_sub : S (M n) - S (K n) ≤ n := by
    have hM1_cube : ((M n - 1 : ℕ) : ℝ) ^ 3 ≤ 3 * (n : ℝ) := by
      have hM1_lt : ((M n - 1 : ℕ) : ℝ) < (3 * (n : ℝ)) ^ (1 / 3 : ℝ) := by
        have hcast : ((M n - 1 : ℕ) : ℝ) = (M n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        linarith
      rw [← rpow_three_mul_cube (n : ℝ) (le_of_lt hn_pos)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_of_lt hM1_lt) 3
    have hM1_nat : (M n - 1) ^ 3 ≤ 3 * n := by exact_mod_cast hM1_cube
    have hSM_le : S (M n) ≤ n + 2 * (M n) ^ 2 := by
      have h6M := six_mul_S (M n)
      have hM_eq : M n = (M n - 1) + 1 := by omega
      have h1 : 2 * (M n - 1) ^ 3 ≤ 6 * n := by omega
      have h2 : (M n) * (M n + 1) * (2 * M n + 1) ≤ 2 * (M n - 1) ^ 3 + 12 * (M n) ^ 2 := by
        zify [show 1 ≤ M n by omega]
        nlinarith
      omega
    have hSK_ge : 2 * (M n) ^ 2 ≤ S (K n) := by
      have hK_ge_r : (6 * (M n : ℝ) ^ 2) ^ (1 / 3 : ℝ) ≤ (K n : ℝ) := Nat.le_ceil _
      have hK_cube : 6 * (M n : ℝ) ^ 2 ≤ (K n : ℝ) ^ 3 := by
        have h := pow_le_pow_left₀ (by positivity) hK_ge_r 3
        rwa [← rpow_natCast _ 3, ← rpow_mul (by positivity),
          show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, rpow_one] at h
      have hK_nat : 6 * (M n) ^ 2 ≤ (K n) ^ 3 := by exact_mod_cast hK_cube
      have h6K := six_mul_S (K n)
      nlinarith
    omega
  -- Apply combinatorial lower bound
  have ha_ge : (∏ k ∈ Icc (K n + 1) (M n), k ^ k) ≤ a n :=
    a_ge_prod_pow hK_ge1 hK_le_M hM_le_n hSM_sub hSM_ge
  have hsub : Icc (A n) (M n) ⊆ Icc (K n + 1) (M n) := by
    intro k hk; simp only [mem_Icc] at hk ⊢; omega
  have ha_ge_A : (∏ k ∈ Icc (A n) (M n), k ^ k) ≤ a n := by
    refine le_trans ?_ ha_ge
    exact prod_le_prod_of_subset_of_one_le' hsub (fun k hk _ => by
      simp only [mem_Icc] at hk
      exact Nat.one_le_pow k k (by omega))
  have hprod_pos : 0 < ((∏ k ∈ Icc (A n) (M n), k ^ k : ℕ) : ℝ) := by
    refine Nat.cast_pos.mpr (prod_pos ?_)
    intro k hk; simp only [mem_Icc] at hk
    exact pow_pos (by omega) k
  have hlog_ge : log ((∏ k ∈ Icc (A n) (M n), k ^ k : ℕ) : ℝ) ≤ log (a n : ℝ) :=
    log_le_log hprod_pos (by exact_mod_cast ha_ge_A)
  have hlog_prod :
      log ((∏ k ∈ Icc (A n) (M n), k ^ k : ℕ) : ℝ) =
        ∑ k ∈ Icc (A n) (M n), (k : ℝ) * log (k : ℝ) := by
    rw [Nat.cast_prod, log_prod]
    · refine sum_congr rfl ?_
      intro k _
      rw [Nat.cast_pow, log_pow]
    · intro k hk
      simp only [mem_Icc] at hk
      have hk0 : 0 < k := by omega
      exact ne_of_gt (by positivity : (0 : ℝ) < ((k ^ k : ℕ) : ℝ))
  rw [hlog_prod] at hlog_ge
  have hA_ge1 : 1 ≤ A n := by omega
  have hsum_ge :
      log (A n : ℝ) * (((M n : ℝ) ^ 2 - (A n : ℝ) ^ 2) / 2) ≤
        ∑ k ∈ Icc (A n) (M n), (k : ℝ) * log (k : ℝ) := by
    have h1 : ∑ k ∈ Icc (A n) (M n), (k : ℝ) * log (A n : ℝ) ≤
        ∑ k ∈ Icc (A n) (M n), (k : ℝ) * log (k : ℝ) := by
      refine sum_le_sum ?_
      intro k hk
      simp only [mem_Icc] at hk
      exact mul_le_mul_of_nonneg_left
        (log_le_log (by exact_mod_cast hA_ge1) (by exact_mod_cast hk.1)) (Nat.cast_nonneg _)
    rw [← sum_mul] at h1
    refine le_trans ?_ h1
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (log_nonneg (by exact_mod_cast hA_ge1))
    have hsplit : Icc 1 (M n) = Icc 1 (A n - 1) ∪ Icc (A n) (M n) := by
      ext k; simp only [mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 (A n - 1)) (Icc (A n) (M n)) := by
      rw [disjoint_left]; intro k hk1 hk2
      simp only [mem_Icc] at hk1 hk2; omega
    have hsumM : (2 : ℝ) * (∑ k ∈ Icc 1 (M n), (k : ℝ)) = (M n : ℝ) * ((M n : ℝ) + 1) := by
      have hreal : ((2 * ∑ k ∈ Icc 1 (M n), k : ℕ) : ℝ) = ((M n * (M n + 1) : ℕ) : ℝ) :=
        congrArg Nat.cast (two_mul_sum_Icc (M n))
      push_cast at hreal
      exact hreal
    have hsumA : (2 : ℝ) * (∑ k ∈ Icc 1 (A n - 1), (k : ℝ)) =
        ((A n - 1 : ℕ) : ℝ) * (((A n - 1 : ℕ) : ℝ) + 1) := by
      have hreal : ((2 * ∑ k ∈ Icc 1 (A n - 1), k : ℕ) : ℝ) =
          (((A n - 1) * ((A n - 1) + 1) : ℕ) : ℝ) :=
        congrArg Nat.cast (two_mul_sum_Icc (A n - 1))
      push_cast at hreal
      exact hreal
    have hsum_split : ∑ k ∈ Icc 1 (M n), (k : ℝ) =
        ∑ k ∈ Icc 1 (A n - 1), (k : ℝ) + ∑ k ∈ Icc (A n) (M n), (k : ℝ) := by
      rw [hsplit, sum_union hdisj]
    have hAcast : ((A n - 1 : ℕ) : ℝ) = (A n : ℝ) - 1 := by
      rw [Nat.cast_sub hA_ge1]; norm_num
    rw [hAcast] at hsumA
    nlinarith [Nat.cast_nonneg (α := ℝ) (M n), Nat.cast_nonneg (α := ℝ) (A n)]
  have hL_pos : 0 < L n := by unfold L; positivity
  rw [le_div_iff₀ hL_pos]
  have hlb_eq : lb n * L n = log (A n : ℝ) * (((M n : ℝ) ^ 2 - (A n : ℝ) ^ 2) / 2) := by
    dsimp [lb, L]
    rw [← rpow_three_mul_sq (n : ℝ) (le_of_lt hn_pos)]
    field_simp
    ring
  linarith

/-- Upper bound asymptotic: eventually `log (a n) / L n ≤ ub n` with `ub → 1`. -/
private lemma eventually_upper_bound :
    ∃ ub : ℕ → ℝ, Tendsto ub atTop (nhds 1) ∧
      ∀ᶠ n in atTop, log (a n : ℝ) / L n ≤ ub n := by
  let t : ℕ → ℝ := fun n => log (n : ℝ) / (3 * (3 * (n : ℝ)) ^ (1 / 3 : ℝ))
  let m : ℕ → ℕ := fun n => Nat.ceil ((1 / t n) * log (1 / t n))
  let ub : ℕ → ℝ := fun n =>
    (2 / 3 : ℝ) +
      3 * (log (2 * (m n : ℝ)) / log (n : ℝ)) *
        ((m n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) *
        (((m n : ℝ) + 1) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) -
      (2 / 3 : ℝ) * ((m n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) ^ 3 +
      12 * ((m n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) ^ 2 / log (n : ℝ) +
      3456 / (log (n : ℝ)) ^ 3
  have ht_tendsto : Tendsto t atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ =>
        (1 / (3 * (3 : ℝ) ^ (1 / 3 : ℝ))) * (log (n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ)))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_log_div_rpow_nat (show (0 : ℝ) < 1 / 3 by norm_num))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    dsimp [t]
    rw [mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    ring
  have hlog_inv_t : Tendsto (fun n : ℕ => log (1 / t n) / log (n : ℝ)) atTop (nhds (1 / 3)) := by
    have hlim : Tendsto (fun n : ℕ =>
        (1 / 3 : ℝ) + (log 3 + log 3 / 3) / log (n : ℝ) -
          log (log (n : ℝ)) / log (n : ℝ)) atTop (nhds (1 / 3)) := by
      have h1 : Tendsto (fun n : ℕ => (log 3 + log 3 / 3) / log (n : ℝ))
          atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_nat
      simpa only [add_zero, sub_zero] using
        ((tendsto_const_nhds (x := (1 / 3 : ℝ))).add h1).sub tendsto_log_log_div_log_nat
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    have hinv : 1 / t n = 3 * (3 * (n : ℝ)) ^ (1 / 3 : ℝ) / log (n : ℝ) := by
      dsimp [t]; field_simp
    rw [hinv, log_div (by positivity) (ne_of_gt hlog_pos),
      log_mul (by norm_num) (by positivity), log_rpow (by positivity),
      log_mul (by norm_num) (ne_of_gt hn_pos)]
    field_simp
    ring
  have hm_ratio : Tendsto (fun n : ℕ => (m n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) atTop (nhds 1) := by
    have hlow : Tendsto (fun n : ℕ => 3 * (log (1 / t n) / log (n : ℝ))) atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (3 : ℝ))).mul hlog_inv_t
      rw [show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num] at h
      exact h
    have hhigh : Tendsto (fun n : ℕ =>
        3 * (log (1 / t n) / log (n : ℝ)) + 1 / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) atTop (nhds 1) := by
      simpa only [add_zero] using hlow.add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_three_mul_rpow (1 / 3) (by norm_num)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2,
        ht_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))] with n hn ht_le
      have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
      have h3n_pos : 0 < (3 * (n : ℝ)) ^ (1 / 3 : ℝ) := by positivity
      have hm_ge : (1 / t n) * log (1 / t n) ≤ (m n : ℝ) := Nat.le_ceil _
      have heq : (1 / t n) * log (1 / t n) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ) =
          3 * (log (1 / t n) / log (n : ℝ)) := by
        dsimp [t]; field_simp
      rw [← heq]
      exact div_le_div_of_nonneg_right hm_ge (le_of_lt h3n_pos)
    · filter_upwards [Filter.eventually_ge_atTop 2,
        ht_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))] with n hn ht_le
      have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
      have h3n_pos : 0 < (3 * (n : ℝ)) ^ (1 / 3 : ℝ) := by positivity
      have ht_pos : 0 < t n := by dsimp [t]; positivity
      have h1t_gt1 : 1 < 1 / t n := by rw [lt_div_iff₀ ht_pos]; linarith
      have hm_lt : (m n : ℝ) < (1 / t n) * log (1 / t n) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by positivity) (log_nonneg (le_of_lt h1t_gt1)))
      have heq : ((1 / t n) * log (1 / t n) + 1) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ) =
          3 * (log (1 / t n) / log (n : ℝ)) + 1 / (3 * (n : ℝ)) ^ (1 / 3 : ℝ) := by
        dsimp [t]; field_simp
      rw [← heq]
      exact div_le_div_of_nonneg_right (le_of_lt hm_lt) (le_of_lt h3n_pos)
  have hm1_ratio : Tendsto (fun n : ℕ => ((m n : ℝ) + 1) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) atTop (nhds 1) := by
    have h := hm_ratio.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_three_mul_rpow (1 / 3) (by norm_num)))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    rw [add_div]
  have hlog2m : Tendsto (fun n : ℕ => log (2 * (m n : ℝ)) / log (n : ℝ)) atTop (nhds (1 / 3)) := by
    have hlog_ratio : Tendsto (fun n : ℕ => log ((m n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)))
        atTop (nhds 0) := by
      have h := (continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hm_ratio
      rw [log_one] at h
      exact h
    have hlim : Tendsto (fun n : ℕ =>
        (1 / 3 : ℝ) + (log 2 + log 3 / 3 +
          log ((m n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ))) / log (n : ℝ))
        atTop (nhds (1 / 3)) := by
      have hnum : Tendsto (fun n : ℕ => log 2 + log 3 / 3 +
          log ((m n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ))) atTop (nhds (log 2 + log 3 / 3)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := log 2 + log 3 / 3)).add hlog_ratio
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 3 : ℝ))).add (hnum.div_atTop tendsto_log_nat)
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2,
      hm_ratio.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn hm_pos_r
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h3n_pos : 0 < (3 * (n : ℝ)) ^ (1 / 3 : ℝ) := by positivity
    have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    have h2m : 2 * (m n : ℝ) = 2 * (3 * (n : ℝ)) ^ (1 / 3 : ℝ) * ((m n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) := by
      field_simp
    rw [h2m, log_mul (by positivity) (ne_of_gt hm_pos_r),
      log_mul (by norm_num) (ne_of_gt h3n_pos), log_rpow (by positivity),
      log_mul (by norm_num) (ne_of_gt hn_pos)]
    field_simp
    ring
  have hub_tendsto : Tendsto ub atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ =>
        3 * (log (2 * (m n : ℝ)) / log (n : ℝ)) *
          ((m n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) *
          (((m n : ℝ) + 1) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ))) atTop (nhds 1) := by
      have := (((tendsto_const_nhds (x := (3 : ℝ))).mul hlog2m).mul hm_ratio).mul hm1_ratio
      norm_num at this
      exact this
    have h2 : Tendsto (fun n : ℕ => (2 / 3 : ℝ) * ((m n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) ^ 3)
        atTop (nhds (2 / 3)) := by
      have := (tendsto_const_nhds (x := (2 / 3 : ℝ))).mul (hm_ratio.pow 3)
      norm_num at this
      exact this
    have h3 : Tendsto (fun n : ℕ =>
        12 * ((m n : ℝ) / (3 * (n : ℝ)) ^ (1 / 3 : ℝ)) ^ 2 / log (n : ℝ)) atTop (nhds 0) :=
      ((tendsto_const_nhds (x := (12 : ℝ))).mul (hm_ratio.pow 2)).div_atTop tendsto_log_nat
    have h4 : Tendsto (fun n : ℕ => 3456 / (log (n : ℝ)) ^ 3) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_log_nat)
    have hsum := (((tendsto_const_nhds (x := (2 / 3 : ℝ))).add h1).sub h2).add h3 |>.add h4
    have hlim_val : (2 / 3 : ℝ) + 1 - 2 / 3 + 0 + 0 = 1 := by norm_num
    rw [hlim_val] at hsum
    exact hsum
  refine ⟨ub, hub_tendsto, ?_⟩
  -- Need `0 < a n` eventually (follows directly from `eventually_lower_bound`!)
  rcases eventually_lower_bound with ⟨lb, hlb_t, hlb_ev⟩
  filter_upwards [Filter.eventually_ge_atTop 10,
    ht_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)),
    hlb_ev, hlb_t.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn ht_lt hlb_le hlb_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hL_pos : 0 < L n := by unfold L; positivity
  have ha_pos : 0 < a n := by
    by_contra h0
    have ha0 : a n = 0 := by omega
    rw [ha0, Nat.cast_zero, log_zero, zero_div] at hlb_le
    linarith
  have ht_pos : 0 < t n := by dsimp [t]; positivity
  have h1 := log_a_le_tilted n ha_pos (t := t n)
  have h2 := F_sum_upper_bound n ht_pos (le_of_lt ht_lt)
  have hcomb : log (a n : ℝ) ≤
      (n : ℝ) * t n +
        (log (2 * (m n : ℝ)) * ((m n : ℝ) * ((m n : ℝ) + 1) / 2) -
          t n * (m n : ℝ) ^ 3 / 3 + 2 * (m n : ℝ) ^ 2 + 64 / (t n) ^ 2) := by
    dsimp [m] at h2 ⊢
    linarith
  rw [div_le_iff₀ hL_pos]
  have hub_eq : ub n * L n =
      (n : ℝ) * t n +
        (log (2 * (m n : ℝ)) * ((m n : ℝ) * ((m n : ℝ) + 1) / 2) -
          t n * (m n : ℝ) ^ 3 / 3 + 2 * (m n : ℝ) ^ 2 + 64 / (t n) ^ 2) := by
    dsimp [ub, L, t]
    set s : ℝ := (3 * (n : ℝ)) ^ (1 / 3 : ℝ)
    have hsq : s ^ 2 = (3 * (n : ℝ)) ^ (2 / 3 : ℝ) := rpow_three_mul_sq (n : ℝ) (le_of_lt hn_pos)
    have hcb : s ^ 3 = 3 * (n : ℝ) := rpow_three_mul_cube (n : ℝ) (le_of_lt hn_pos)
    have hs_ne : s ≠ 0 := by dsimp [s]; positivity
    have hlog_ne : log (n : ℝ) ≠ 0 := ne_of_gt hlog_pos
    have hnt : (n : ℝ) * (log (n : ℝ) / (3 * s)) = s ^ 2 * log (n : ℝ) / 9 := by
      have hn_eq : (n : ℝ) = s ^ 3 / 3 := by linarith [hcb]
      rw [hn_eq]; field_simp; ring
    rw [← hsq, hnt]
    field_simp
    ring
  linarith

private lemma log_a_isEquivalent_L :
    (fun n : ℕ => log (a n : ℝ)) ~[atTop] L := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rcases eventually_lower_bound with ⟨lb, hlb_t, hlb_ev⟩
    rcases eventually_upper_bound with ⟨ub, hub_t, hub_ev⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_t hub_t hlb_ev hub_ev
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    unfold L
    have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    positivity

end OMA.S_oeis_a266891.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a266891.main :=
  OMA.S_oeis_a266891.Proof.log_a_isEquivalent_L.trans
    OMA.S_oeis_a266891.Proof.target_isEquivalent_L.symm
