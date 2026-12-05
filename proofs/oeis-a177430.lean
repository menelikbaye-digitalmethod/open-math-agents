import OMAStatements.S_oeis_a177430

open scoped BigOperators
open Finset

/-- Rolle induction for a sum of exponentials with distinct real exponents. -/
private lemma expCoeffsZero {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (l : Fin n → ℝ) (hl : Function.Injective l) (c : Fin n → ℝ)
    (hc : ∀ i, ∑ j, c j * Real.exp (l j * x i) = 0) : c = 0 := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    let e (j : Fin n) := l j.succ - l 0
    let g (t : ℝ) := c 0 + ∑ j : Fin n, c j.succ * Real.exp (e j * t)
    let d (j : Fin n) := c j.succ * e j
    have hg (i : Fin (n + 1)) : g (x i) = 0 := by
      have h := congrArg (fun z => z * Real.exp (-(l 0 * x i))) (hc i)
      simp only [Fin.sum_univ_succ, add_mul, sum_mul, zero_mul] at h
      convert h using 1
      unfold g
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [e]
      ring
    have hd (t : ℝ) : HasDerivAt g (∑ j : Fin n, d j * Real.exp (e j * t)) t := by
      unfold g
      apply HasDerivAt.const_add
      refine HasDerivAt.fun_sum (u := Finset.univ)
        (A := fun j : Fin n => fun s : ℝ => c j.succ * Real.exp (e j * s))
        (A' := fun j => d j * Real.exp (e j * t)) ?_
      intro j _
      have hb : HasDerivAt (fun s : ℝ => e j * s) (e j) t := by
        simpa using (hasDerivAt_id t).const_mul (e j)
      simpa only [d, mul_assoc, mul_left_comm, mul_comm] using
        hb.exp.const_mul (c j.succ)
    have hy (i : Fin n) : ∃ t ∈ Set.Ioo (x i.castSucc) (x i.succ),
        ∑ j : Fin n, d j * Real.exp (e j * t) = 0 := by
      exact exists_hasDerivAt_eq_zero (hx (by simp [Fin.lt_def]))
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        ((hg _).trans (hg _).symm) (fun t _ => hd t)
    choose y hy hyz using hy
    have hym : StrictMono y := by
      intro i j hij
      have h : i.succ ≤ j.castSucc := by
        exact Nat.succ_le_of_lt hij
      exact (hy i).2.trans_le ((hx.monotone h).trans (hy j).1.le)
    have he : Function.Injective e := by
      intro i j h
      exact Fin.succ_injective _ (hl (sub_left_injective h))
    have hd0 := ih y hym e he d hyz
    have hcs (j : Fin n) : c j.succ = 0 := by
      have h := congrFun hd0 j
      change c j.succ * e j = 0 at h
      refine (mul_eq_zero.mp h).resolve_right ?_
      intro hz
      have hn := hl (sub_eq_zero.mp hz)
      simp at hn
    have hc0 := hg 0
    simp [g, hcs] at hc0
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hc0
    · exact hcs j

private lemma expDetNeZero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) (hx : Function.Injective x) (hy : Function.Injective y) :
    (Matrix.of (fun i j => Real.exp (x i * y j))).det ≠ 0 := by
  classical
  intro hz
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let s := univ.image x
  have hs : s.card = n := by simp [s, n, card_image_of_injective _ hx]
  let a := s.orderEmbOfFin hs
  have hxa (i : Fin n) : ∃ j, x j = a i := by
    have h := s.orderEmbOfFin_mem hs i
    change a i ∈ univ.image x at h
    simpa only [mem_image, mem_univ, true_and] using h
  have hcoef := expCoeffsZero a a.strictMono (y ∘ e.symm) (hy.comp e.symm.injective)
    (v ∘ e.symm) (by
      intro i
      obtain ⟨j, hj⟩ := hxa i
      have h := congrFun hMv j
      change (∑ k, Real.exp (x j * y k) * v k) = 0 at h
      rw [hj] at h
      rw [← e.symm.sum_comp] at h
      simpa [mul_comm] using h)
  apply hv
  funext i
  simpa using congrFun hcoef (e i)

open Filter Topology

private lemma sq_le_sum_injective {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (hf : Function.Injective f) (k : ℕ) (hk : 2 * k ≤ Fintype.card ι) :
    k * k ≤ ∑ i, f i := by
  classical
  let s := univ.filter fun i => f i < k
  have hs : s.card ≤ k := by
    simpa using card_le_card_of_injOn f (s := s) (t := range k)
      (by intro i hi; exact mem_range.mpr (mem_filter.mp hi).2) hf.injOn
  have hc : k ≤ (univ \ s).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  calc
    k * k ≤ (univ \ s).card * k := Nat.mul_le_mul_right _ hc
    _ = ∑ _i ∈ univ \ s, k := by simp
    _ ≤ ∑ i ∈ univ \ s, f i := by
      apply sum_le_sum
      intro i hi
      have h := (mem_sdiff.mp hi).2
      simpa [s] using h
    _ ≤ ∑ i, f i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)

/-- Expand the exponential determinant by Taylor degrees in each row. Repeated degrees
give proportional rows. With at least 2k rows, at least k distinct degrees are at least k,
so the Taylor weights contribute a factor at most 2 raised to the power negative k squared. -/
private lemma expDetBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : ι → ℝ) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 < V)
    (hx : ∀ i, |x i| ≤ U) (hy : ∀ j, |y j| ≤ V)
    (k : ℕ) (hk : 2 * k ≤ Fintype.card ι) :
    |(Matrix.of (fun i j => Real.exp (x i * y j))).det| ≤
      (1 / 2 : ℝ) ^ (k * k) * (Fintype.card ι).factorial *
        Real.exp (2 * (U * V)) ^ Fintype.card ι := by
  classical
  let n := Fintype.card ι
  let T := U * V
  let Q (M : ℕ) : Matrix ι ι ℝ :=
    Matrix.of fun i j => ∑ l ∈ range M, (x i * y j) ^ l / (l.factorial : ℝ)
  let w (l : ℕ) : ℝ := (2 * T) ^ l / (l.factorial : ℝ)
  let C : ℝ := (1 / 2 : ℝ) ^ (k * k) * n.factorial
  have hw (l : ℕ) : 0 ≤ w l := by dsimp [w, T]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (M : ℕ) : |(Q M).det| ≤ C * Real.exp (2 * T) ^ n := by
    let a (i : ι) (l : Fin M) : ℝ := (x i * V) ^ (l : ℕ) / ((l : ℕ).factorial : ℝ)
    let row (l : Fin M) (j : ι) : ℝ := (y j / V) ^ (l : ℕ)
    have hQ : Q M = fun i => ∑ l : Fin M, a i l • row l := by
      ext i j
      simp only [Q, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        a, row]
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro l _
      rw [div_mul_eq_mul_div, ← mul_pow, mul_assoc, mul_div_cancel₀ _ hV.ne']
    let D := Matrix.detRowAlternating (n := ι) (R := ℝ)
    have hexpand : (Q M).det = ∑ p : ι → Fin M, D (fun i => a i (p i) • row (p i)) := by
      change D (Q M) = _
      rw [hQ]
      exact D.toMultilinearMap.map_sum _
    have ha (i : ι) (l : Fin M) : |a i l| ≤ (1 / 2 : ℝ) ^ (l : ℕ) * w l := by
      calc
        |a i l| = (|x i| * V) ^ (l : ℕ) / ((l : ℕ).factorial : ℝ) := by
          simp [a, abs_div, abs_pow, abs_mul, abs_of_pos hV, abs_of_nonneg]
        _ ≤ T ^ (l : ℕ) / ((l : ℕ).factorial : ℝ) := by
          have hm : |x i| * V ≤ T := mul_le_mul_of_nonneg_right (hx i) hV.le
          gcongr
        _ = (1 / 2 : ℝ) ^ (l : ℕ) * w l := by
          dsimp only [w]
          rw [← mul_div_assoc, ← mul_pow]
          ring_nf
    have hterm (p : ι → Fin M) :
        |D (fun i => a i (p i) • row (p i))| ≤ C * ∏ i, w (p i) := by
      by_cases hp : Function.Injective p
      · have hsum : k * k ≤ ∑ i, (p i : ℕ) :=
          sq_le_sum_injective _ (Fin.val_injective.comp hp) k hk
        have hr (i j : ι) : |row (p i) j| ≤ 1 := by
          dsimp only [row]
          rw [abs_pow, abs_div, abs_of_pos hV]
          exact pow_le_one₀ (by positivity) ((div_le_one hV).mpr (hy j))
        have hd : |D (fun i => row (p i))| ≤ (n.factorial : ℝ) := by
          change |(Matrix.of fun i j => row (p i) j).det| ≤ (n.factorial : ℝ)
          simpa using (Matrix.det_le (A := Matrix.of fun i j => row (p i) j)
            (abv := AbsoluteValue.abs) (x := 1) hr)
        rw [AlternatingMap.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod]
        calc
          (∏ i, |a i (p i)|) * |D (fun i => row (p i))| ≤
              (∏ i, ((1 / 2 : ℝ) ^ (p i : ℕ) * w (p i))) * n.factorial := by
            exact mul_le_mul (prod_le_prod (by simp) (fun i _ => ha i _)) hd (abs_nonneg _)
              (prod_nonneg fun i _ => by positivity)
          _ = ((1 / 2 : ℝ) ^ (∑ i, (p i : ℕ)) * ∏ i, w (p i)) * n.factorial := by
            rw [prod_mul_distrib, prod_pow_eq_pow_sum]
          _ ≤ C * ∏ i, w (p i) := by
            dsimp only [C]
            rw [mul_right_comm]
            have hpw : (1 / 2 : ℝ) ^ (∑ i, (p i : ℕ)) ≤ (1 / 2 : ℝ) ^ (k * k) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpw (by positivity)) (prod_nonneg fun i _ => hw _)
      · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hp
        rw [AlternatingMap.map_smul_univ, D.map_eq_zero_of_eq (i := i) (j := j)
          _ (by rw [hij]) hne, smul_zero, abs_zero]
        exact mul_nonneg hC (prod_nonneg fun i _ => hw _)
    have hsum : (∑ l : Fin M, w l) ≤ Real.exp (2 * T) := by
      rw [Fin.sum_univ_eq_sum_range]
      have h := NormedSpace.expSeries_div_hasSum_exp (2 * T)
      simpa [← Real.exp_eq_exp_ℝ, w, h.tsum_eq] using
        h.summable.sum_le_tsum (range M) (fun l _ => hw l)
    rw [hexpand]
    calc
      |∑ p : ι → Fin M, D (fun i => a i (p i) • row (p i))| ≤
          ∑ p : ι → Fin M, |D (fun i => a i (p i) • row (p i))| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : ι → Fin M, C * ∏ i, w (p i) := sum_le_sum fun p _ => hterm p
      _ = C * (∑ l : Fin M, w l) ^ n := by
        rw [← mul_sum, ← Fintype.prod_sum (fun (_ : ι) (l : Fin M) => w l)]
        simp [n]
      _ ≤ C * Real.exp (2 * T) ^ n := by gcongr
  have hlim : Tendsto Q atTop (𝓝 (Matrix.of fun i j => Real.exp (x i * y j))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [Q, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (x i * y j)).tendsto_sum_nat
  have hcont : Continuous (fun M : Matrix ι ι ℝ => |M.det|) := by
    simp only [Matrix.det_apply']
    fun_prop
  have hlim' := hcont.continuousAt.tendsto.comp hlim
  exact le_of_tendsto' hlim' hbound

private lemma logGrid_injective (a b c : ℕ) :
    Function.Injective (fun i : Fin a × Fin b × Fin c =>
      (i.1.val : ℝ) * Real.log 3 + (i.2.1.val : ℝ) * Real.log 4 +
        (i.2.2.val : ℝ) * Real.log 5) := by
  let P (i : Fin a × Fin b × Fin c) : ℕ := 3 ^ i.1.val * 4 ^ i.2.1.val * 5 ^ i.2.2.val
  have hP (i : Fin a × Fin b × Fin c) :
      Real.exp ((i.1.val : ℝ) * Real.log 3 + (i.2.1.val : ℝ) * Real.log 4 +
        (i.2.2.val : ℝ) * Real.log 5) = (P i : ℝ) := by
    simp only [P, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.exp_add, Real.exp_nat_mul]
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_log (by norm_num : (0 : ℝ) < 4),
      Real.exp_log (by norm_num : (0 : ℝ) < 5)]
  have p2 : Nat.Prime 2 := by decide
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have f4 (k : ℕ) : (4 ^ k : ℕ).factorization = Finsupp.single 2 (2 * k) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, p2.factorization_pow]
  have hfac (i : Fin a × Fin b × Fin c) :
      (P i).factorization =
        Finsupp.single 3 i.1.val + Finsupp.single 2 (2 * i.2.1.val) +
          Finsupp.single 5 i.2.2.val := by
    unfold P
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity), p3.factorization_pow, f4,
      p5.factorization_pow]
  intro i j hij
  have heq : P i = P j := by
    exact_mod_cast ((hP i).symm.trans ((congrArg Real.exp hij).trans (hP j)))
  have hf := congrArg Nat.factorization heq
  rw [hfac, hfac] at hf
  have h3 := congrFun (congrArg DFunLike.coe hf) 3
  have h2 := congrFun (congrArg DFunLike.coe hf) 2
  have h5 := congrFun (congrArg DFunLike.coe hf) 5
  simp at h3 h2 h5
  exact Prod.ext (Fin.ext h3) (Prod.ext (Fin.ext (by omega)) (Fin.ext h5))

private lemma expGrid_injective {m : ℝ} (hm : 0 ≤ m)
    (hirr : ¬ ∃ u v : ℕ, 0 < v ∧ m * (v : ℝ) = u) (a b : ℕ) :
    Function.Injective (fun j : Fin a × Fin b => (j.1.val : ℝ) + j.2.val * m) := by
  intro i j hij
  have hlt (i j : Fin a × Fin b)
      (h : (i.1.val : ℝ) + i.2.val * m = (j.1.val : ℝ) + j.2.val * m)
      (hij : j.2.val < i.2.val) : False := by
    have hv : (j.2.val : ℝ) ≤ i.2.val := by exact_mod_cast hij.le
    have hp := mul_nonneg (sub_nonneg.mpr hv) hm
    have hr : i.1.val ≤ j.1.val := by
      exact_mod_cast (show (i.1.val : ℝ) ≤ j.1.val from by nlinarith)
    apply hirr
    refine ⟨j.1.val - i.1.val, i.2.val - j.2.val, by omega, ?_⟩
    push_cast [Nat.cast_sub hr, Nat.cast_sub hij.le]
    nlinarith
  have h2 : i.2.val = j.2.val := by
    rcases lt_trichotomy i.2.val j.2.val with h | h | h
    · exact (hlt j i hij.symm h).elim
    · exact h
    · exact (hlt i j hij h).elim
  change (i.1.val : ℝ) + i.2.val * m = (j.1.val : ℝ) + j.2.val * m at hij
  rw [h2, add_left_inj] at hij
  exact Prod.ext (Fin.ext (by exact_mod_cast hij)) (Fin.ext h2)

private lemma exp_prod_exponents {m p z : ℝ} (hp : 0 < p) (hz : z = p ^ m)
    (i j k : ℕ) :
    Real.exp ((i : ℝ) * Real.log p * ((j : ℝ) + (k : ℝ) * m)) =
      p ^ (i * j) * z ^ (i * k) := by
  rw [show (i : ℝ) * Real.log p * ((j : ℝ) + (k : ℝ) * m) =
    ((i * j : ℕ) : ℝ) * Real.log p + ((i * k : ℕ) : ℝ) * (Real.log p * m) by
      push_cast
      ring,
    Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp,
    ← Real.rpow_def_of_pos hp, hz]

private lemma exp_det_small (L : ℕ) (hL : 4 ≤ L) (T : ℝ)
    (hT : T ≤ (L : ℝ) ^ 6 / 64) :
    (1 / 2 : ℝ) ^ (L ^ 6 * L ^ 6) * (2 * L ^ 6).factorial *
        Real.exp (2 * T) ^ (2 * L ^ 6) < 1 := by
  let K : ℕ := L ^ 6
  let N : ℕ := 2 * K
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hK : 0 < (K : ℝ) := by dsimp [K]; positivity
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hK' : (K : ℝ) = (L : ℝ) ^ 6 := by simp [K]
  have hN' : (N : ℝ) = 2 * (K : ℝ) := by simp [N]
  have hLn : Real.log (N : ℝ) ≤ (K : ℝ) / 16 := by
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hlogL := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L by positivity)
    have hpow : (4 : ℝ) ^ (5 : ℕ) ≤ (L : ℝ) ^ 5 := by gcongr
    have hp := mul_le_mul_of_nonneg_right hpow (show (0 : ℝ) ≤ L by positivity)
    rw [hN', hK', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    rw [show (L : ℝ) ^ 6 = (L : ℝ) ^ 5 * L by ring]
    norm_num at hp hlog2 ⊢
    linarith
  have hfact : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by
    exact_mod_cast Nat.factorial_le_pow N
  have ht : 2 * T ≤ (K : ℝ) / 32 := by
    rw [← hK'] at hT
    linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hexp : ((K * K : ℕ) : ℝ) * Real.log (1 / 2) +
      (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (2 * T) < 0 := by
    rw [Nat.cast_mul, hN', Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    have h1 := mul_le_mul_of_nonneg_left hLn (show 0 ≤ 2 * (K : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * (K : ℝ) by positivity)
    have h3 := mul_lt_mul_of_pos_left hlog2 (show 0 < (K : ℝ) * K by positivity)
    rw [hN'] at h1
    nlinarith
  change (1 / 2 : ℝ) ^ (K * K) * N.factorial * Real.exp (2 * T) ^ N < 1
  calc
    _ ≤ (1 / 2 : ℝ) ^ (K * K) * (N : ℝ) ^ N * Real.exp (2 * T) ^ N := by gcongr
    _ = Real.exp (((K * K : ℕ) : ℝ) * Real.log (1 / 2) +
      (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (2 * T)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), Real.exp_log hN]
    _ < 1 := Real.exp_lt_one_iff.mpr hexp

/-- The integer-valued real case of the six exponentials theorem for bases 3, 4, and 5.
The two grids each have size 2L⁶, while the exponent products grow only as L⁵.
Distinct rows and columns give a nonzero determinant. Taylor bounds make its absolute
value less than 1, contradicting the integrality of every entry. -/
private lemma exponent_has_multiple {m : ℝ} (hm : 0 ≤ m) {z₃ z₄ z₅ : ℕ}
    (h₃ : (z₃ : ℝ) = (3 : ℝ) ^ m) (h₄ : (z₄ : ℝ) = (4 : ℝ) ^ m)
    (h₅ : (z₅ : ℝ) = (5 : ℝ) ^ m) :
    ∃ u v : ℕ, 0 < v ∧ m * (v : ℝ) = u := by
  classical
  by_contra h
  obtain ⟨L, hL⟩ := exists_nat_gt (960 * (2 + m) + 4)
  have hL₄ : 4 ≤ L := by exact_mod_cast (show (4 : ℝ) ≤ L by linarith)
  let I := Fin (2 * L ^ 2) × Fin (L ^ 2) × Fin (L ^ 2)
  let J := Fin (2 * L ^ 3) × Fin (L ^ 3)
  have hI : Fintype.card I = 2 * L ^ 6 := by
    simp only [I, Fintype.card_prod, Fintype.card_fin]
    ring
  have hJ : Fintype.card J = 2 * L ^ 6 := by
    simp only [J, Fintype.card_prod, Fintype.card_fin]
    ring
  let e : I ≃ J := Fintype.equivOfCardEq (hI.trans hJ.symm)
  let x (i : I) : ℝ := (i.1.val : ℝ) * Real.log 3 + (i.2.1.val : ℝ) * Real.log 4 +
    (i.2.2.val : ℝ) * Real.log 5
  let y (j : J) : ℝ := (j.1.val : ℝ) + (j.2.val : ℝ) * m
  let M : Matrix I I ℝ := Matrix.of fun i j => Real.exp (x i * y (e j))
  have hx : Function.Injective x := logGrid_injective _ _ _
  have hy : Function.Injective y := expGrid_injective hm h _ _
  have hne : M.det ≠ 0 := expDetNeZero x (y ∘ e) hx (hy.comp e.injective)
  let U : ℝ := 15 * (L : ℝ) ^ 2
  let V : ℝ := (2 + m) * (L : ℝ) ^ 3
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hl₃ : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl₄ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hl₅ : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hxU (i : I) : |x i| ≤ U := by
    have hx₁ : (i.1.val : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by exact_mod_cast i.1.isLt.le
    have hx₂ : (i.2.1.val : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast i.2.1.isLt.le
    have hx₃ : (i.2.2.val : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast i.2.2.isLt.le
    have h₃' : Real.log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h₄' : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h₅' : Real.log 5 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
    dsimp only [x, U]
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ (2 * (L : ℝ) ^ 2) * 3 + (L : ℝ) ^ 2 * 4 + (L : ℝ) ^ 2 * 5 := by gcongr
      _ = _ := by ring
  have hyV (j : J) : |y j| ≤ V := by
    have hy₁ : (j.1.val : ℝ) ≤ 2 * (L : ℝ) ^ 3 := by exact_mod_cast j.1.isLt.le
    have hy₂ : (j.2.val : ℝ) ≤ (L : ℝ) ^ 3 := by exact_mod_cast j.2.isLt.le
    dsimp only [y, V]
    rw [abs_of_nonneg (by positivity), add_mul]
    rw [mul_comm m ((L : ℝ) ^ 3)]
    exact add_le_add hy₁ (mul_le_mul_of_nonneg_right hy₂ hm)
  have hT : U * V ≤ (L : ℝ) ^ 6 / 64 := by
    have hL' : 960 * (2 + m) ≤ (L : ℝ) := by linarith
    have ht := mul_le_mul_of_nonneg_right hL' (show 0 ≤ (L : ℝ) ^ 5 by positivity)
    dsimp only [U, V]
    nlinarith
  have hsmall : |M.det| < 1 := by
    refine (expDetBound x (y ∘ e) hU hV hxU (fun i => hyV (e i)) (L ^ 6) ?_).trans_lt ?_
    · rw [hI]
    · rw [hI]
      exact exp_det_small L hL₄ _ hT
  have hentries (i j : I) : ∃ z : ℤ, (z : ℝ) = M i j := by
    let v := e j
    refine ⟨((3 : ℤ) ^ (i.1.val * v.1.val) * (z₃ : ℤ) ^ (i.1.val * v.2.val)) *
      ((4 : ℤ) ^ (i.2.1.val * v.1.val) * (z₄ : ℤ) ^ (i.2.1.val * v.2.val)) *
      ((5 : ℤ) ^ (i.2.2.val * v.1.val) * (z₅ : ℤ) ^ (i.2.2.val * v.2.val)), ?_⟩
    change _ = Real.exp (x i * y v)
    dsimp only [x, y]
    rw [add_mul, add_mul, Real.exp_add, Real.exp_add,
      exp_prod_exponents (by norm_num) h₃, exp_prod_exponents (by norm_num) h₄,
      exp_prod_exponents (by norm_num) h₅]
    push_cast
    rfl
  choose Z hZ using hentries
  have hmap : (Matrix.of Z).map (Int.castRingHom ℝ) = M := by
    ext i j
    exact hZ i j
  have hdet : ((Matrix.of Z).det : ℝ) = M.det := by
    change (Int.castRingHom ℝ) _ = _
    rw [RingHom.map_det]
    change ((Matrix.of Z).map (Int.castRingHom ℝ)).det = _
    rw [hmap]
  rw [← hdet] at hne hsmall
  have hsmall' : |(Matrix.of Z).det| < (1 : ℤ) := by exact_mod_cast hsmall
  have hz : (Matrix.of Z).det = 0 := by
    have hr := abs_lt.mp hsmall'
    omega
  exact hne (by simp [hz])

private lemma dIntegral {d : ℕ → ℝ} {b : ℕ → ℤ} (hb0 : b 0 = 1)
    (hb : ∀ n : ℕ, ((n : ℝ) + 1) * (b (n + 1) : ℝ) =
      ∑ i ∈ range (n + 1), d (i + 1) * (b (n - i) : ℝ)) (n : ℕ) :
    ∃ z : ℤ, (z : ℝ) = d (n + 1) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let z (i : ℕ) : ℤ := if h : i < n then (ih i h).choose else 0
    have hz (i : ℕ) (hi : i ∈ range n) : (z i : ℝ) = d (i + 1) := by
      have h := mem_range.mp hi
      simpa only [z, dif_pos h] using (ih i h).choose_spec
    refine ⟨((n : ℤ) + 1) * b (n + 1) - ∑ i ∈ range n, z i * b (n - i), ?_⟩
    have hn := hb n
    rw [sum_range_succ] at hn
    simp only [Nat.sub_self, hb0, Int.cast_one, mul_one] at hn
    push_cast
    rw [sum_congr rfl (fun i hi => by rw [hz i hi])]
    linarith

private lemma toNat_of_posRpow {p m : ℝ} (hp : 0 < p)
    (h : ∃ z : ℤ, (z : ℝ) = p ^ m) : ∃ z : ℕ, (z : ℝ) = p ^ m := by
  obtain ⟨z, hz⟩ := h
  have hpz : 0 < (z : ℝ) := hz ▸ Real.rpow_pos_of_pos hp _
  have hz₀ : 0 ≤ z := by exact_mod_cast hpz.le
  refine ⟨z.toNat, ?_⟩
  calc
    (z.toNat : ℝ) = ((z.toNat : ℤ) : ℝ) := by norm_cast
    _ = (z : ℝ) := by rw [Int.toNat_of_nonneg hz₀]
    _ = p ^ m := hz

private lemma rpow_square {x : ℝ} (hx : 0 ≤ x) (m : ℝ) :
    (x ^ (2 : ℕ)) ^ (m / 2) = x ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

private lemma natExponent_of_multiple {m : ℝ} {z u v : ℕ} (hz : (z : ℝ) = (3 : ℝ) ^ m)
    (hv : 0 < v) (hq : m * (v : ℝ) = u) : ∃ t : ℕ, m = (t : ℝ) := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have heq : z ^ v = 3 ^ u := by
    exact_mod_cast (calc
      (z : ℝ) ^ v = ((3 : ℝ) ^ m) ^ v := by rw [hz]
      _ = (3 : ℝ) ^ u := by rw [← Real.rpow_natCast, ← Real.rpow_mul h3, hq, Real.rpow_natCast])
  have hf := congrArg (fun t : ℕ => t.factorization 3) heq
  have hprime : Nat.Prime 3 := by decide
  have hfac : v * z.factorization 3 = u := by
    simpa [Nat.factorization_pow, hprime] using hf
  refine ⟨z.factorization 3, ?_⟩
  have hl : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  apply (mul_left_inj' hl).mp
  rw [hq, mul_comm]
  exact_mod_cast hfac.symm

private lemma oddImpossible (t : ℕ) (b : ℕ → ℤ)
    (h2 : 2 * b 2 = 1 + (3 : ℤ) ^ t)
    (h3 : 3 * b 3 = b 2 + (3 : ℤ) ^ t + (4 : ℤ) ^ t)
    (h4 : 4 * b 4 = b 3 + (3 : ℤ) ^ t * b 2 + (4 : ℤ) ^ t + (5 : ℤ) ^ t)
    (ht : t % 2 = 1) : False := by
  have hdecomp : t = 2 * (t / 2) + 1 := by omega
  have hp3 : (3 : ℤ) ^ t ≡ 3 [ZMOD 8] := by
    nth_rw 1 [hdecomp]
    rw [pow_add, pow_mul, pow_one]
    have h : (3 : ℤ) ^ 2 ≡ 1 [ZMOD 8] := by decide
    simpa using (h.pow (t / 2)).mul (Int.ModEq.refl (3 : ℤ))
  have hp34 : (3 : ℤ) ^ t ≡ 3 [ZMOD 4] := hp3.of_dvd (by decide)
  have hp4 : (4 : ℤ) ^ t ≡ 0 [ZMOD 4] := by
    have h : (4 : ℤ) ≡ 0 [ZMOD 4] := by decide
    simpa [zero_pow (show t ≠ 0 by omega)] using h.pow t
  have hp5 : (5 : ℤ) ^ t ≡ 1 [ZMOD 4] := by
    have h : (5 : ℤ) ≡ 1 [ZMOD 4] := by decide
    simpa using h.pow t
  have hb2 : b 2 ≡ 2 [ZMOD 4] := by
    unfold Int.ModEq at *
    omega
  have hb3 : b 3 ≡ 3 [ZMOD 4] := by
    unfold Int.ModEq at *
    omega
  have hp := hp34.mul hb2
  unfold Int.ModEq at *
  omega

open OMA.S_oeis_a177430

private lemma a_one : a 1 = 1 := by decide
private lemma a_two : a 2 = 9 := by with_unfolding_all rfl
private lemma a_three : a 3 = 16 := by with_unfolding_all rfl
private lemma a_four : a 4 = 25 := by with_unfolding_all rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a177430.main := by
  intro m hm
  obtain ⟨b, hb0, hb⟩ := hm
  have hd₃ : (a 2 : ℝ) ^ (m / 2) = (3 : ℝ) ^ m := by
    rw [a_two, show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num]
    exact rpow_square (x := 3) (by norm_num) m
  have hd₄ : (a 3 : ℝ) ^ (m / 2) = (4 : ℝ) ^ m := by
    rw [a_three, show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num]
    exact rpow_square (x := 4) (by norm_num) m
  have hd₅ : (a 4 : ℝ) ^ (m / 2) = (5 : ℝ) ^ m := by
    rw [a_four, show ((25 : ℕ) : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num]
    exact rpow_square (x := 5) (by norm_num) m
  have hd (n : ℕ) : ∃ z : ℤ, (z : ℝ) = (a (n + 1) : ℝ) ^ (m / 2) :=
    dIntegral (d := fun n => (a n : ℝ) ^ (m / 2)) hb0 hb n
  obtain ⟨z₃, hz₃⟩ := toNat_of_posRpow (by norm_num : 0 < (3 : ℝ))
    (by simpa only [hd₃] using hd 1)
  obtain ⟨z₄, hz₄⟩ := toNat_of_posRpow (by norm_num : 0 < (4 : ℝ))
    (by simpa only [hd₄] using hd 2)
  obtain ⟨z₅, hz₅⟩ := toNat_of_posRpow (by norm_num : 0 < (5 : ℝ))
    (by simpa only [hd₅] using hd 3)
  have hm₀ : 0 ≤ m := by
    by_contra hn
    have hzpos : 0 < (z₃ : ℝ) := hz₃ ▸ Real.rpow_pos_of_pos (by norm_num) _
    have hzlt := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 3) (lt_of_not_ge hn)
    rw [← hz₃] at hzlt
    exact (not_lt_of_ge (show (1 : ℝ) ≤ z₃ from by exact_mod_cast
      (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hzpos.ne')))) hzlt
  obtain ⟨u, v, hv, hq⟩ := exponent_has_multiple hm₀ hz₃ hz₄ hz₅
  obtain ⟨t, rfl⟩ := natExponent_of_multiple hz₃ hv hq
  have h₁ : b 1 = 1 := by
    have h := hb 0
    norm_num [sum_range_succ, a_one, hb0] at h
    exact_mod_cast h
  have h₂ : 2 * b 2 = 1 + (3 : ℤ) ^ t := by
    have h := hb 1
    norm_num [sum_range_succ, a_one, hd₃, Real.rpow_natCast, hb0, h₁] at h
    exact_mod_cast h
  have h₃ : 3 * b 3 = b 2 + (3 : ℤ) ^ t + (4 : ℤ) ^ t := by
    have h := hb 2
    norm_num [sum_range_succ, a_one, hd₃, hd₄, Real.rpow_natCast, hb0, h₁] at h
    exact_mod_cast h
  have h₄ : 4 * b 4 = b 3 + (3 : ℤ) ^ t * b 2 + (4 : ℤ) ^ t + (5 : ℤ) ^ t := by
    have h := hb 3
    norm_num [sum_range_succ, a_one, hd₃, hd₄, hd₅, Real.rpow_natCast, hb0, h₁] at h
    exact_mod_cast h
  have ht : t % 2 = 0 := by
    by_contra h
    exact oddImpossible t b h₂ h₃ h₄ (by omega)
  refine ⟨t / 2, ?_⟩
  exact_mod_cast (show t = 2 * (t / 2) by omega)
