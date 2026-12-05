import OMAStatements.S_mo_326975
import Mathlib

/-
Positive 2-summing and disjoint 2-summing operators do not coincide: an operator `T` on the
Banach lattice `X` of bounded real functions on `ℕ × ℕ` (with values in `X`) that is disjoint
2-summing but not positive 2-summing.

The index set is split into blocks `{b} × ℕ`. Block `b` has a size `n b = (m b)^2`, chosen so
that the harmonic sum `H b = ∑_{k < n b} 1/(k+1)` is at least `(b+1) 4^b`, and a constant
`c b = 2^(-b) / m b`, so that `(c b)^2 * n b = 4^(-b)`. With the weights `v k = 1/√(k+1)`,

  `(T x)(b, l) = c b * ∑_{k < n b} x(b, k + l) * v k`  for `l < n b`,  and `0` for `l ≥ n b`.

Two facts about the weights: `∑_{k ∈ B} v k ≤ 2 √|B|` for every finite set `B` (`sum_v_le`), and
`∑_{k < n} (v k)^2` is the harmonic sum.

`T` is disjoint 2-summing (`disjointSumming_T`, constant 4). If `|x| ≤ M` everywhere, then by the
first fact `(T x)(b, l)^2 ≤ 4 M^2 (c b)^2 cnt x b`, where `cnt x b` is the number of non-zero
entries of `x` among the first `2 n b` positions of block `b` (`sq_Tfun_le`). Hence
`‖T x‖^2 ≤ ∑_b 4 M^2 (c b)^2 cnt x b`. For pairwise disjoint `x_1, …, x_k` the supports are
disjoint, so `∑_i cnt x_i b ≤ 2 n b` (`sum_cnt_le`), and summing over `i` gives
`∑_i ‖T x_i‖^2 ≤ ∑_b 8 M^2 4^(-b) ≤ 16 M^2` (`sum_norm_sq_le`). Finally one may take for `M` the
supremum on the right-hand side of the definition, because the evaluations at points are
functionals of norm at most one.

`T` is not positive 2-summing (`not_positiveSumming_T`). In block `b` take the `n b` positive
vectors `xb b l`, `l < n b`: the weights `v` shifted by `l`. Then `(T (xb b l))(b, l) = c b * H b`
(`T_xb`), so `∑_l ‖T (xb b l)‖^2 ≥ n b (c b)^2 (H b)^2 = 4^(-b) (H b)^2`. At every point the squares
of the `xb b l` add up to at most `H b` (`sum_sq_xb_le`), so by the Cauchy-Schwarz inequality
`∑_l φ(xb b l)^2 ≤ H b` for every functional `φ` of norm at most one (`weak_sq_le`). A constant
`C` in the definition would therefore give `4^(-b) H b ≤ C^2` for all `b`, while
`4^(-b) H b ≥ b + 1`.
-/

open scoped BoundedContinuousFunction

namespace MO326975

open Finset OMA.S_mo_326975

/-- The index set: pairs (block, position). -/
abbrev I : Type := ℕ × ℕ

/-- The Banach lattice of bounded real functions on `I`. -/
abbrev X : Type := I →ᵇ ℝ

instance : IsOrderedModule ℝ X where
  smul_le_smul_of_nonneg_left := fun _ ha _ _ hfg t => mul_le_mul_of_nonneg_left (hfg t) ha
  smul_le_smul_of_nonneg_right := fun _ hf _ _ hab t => mul_le_mul_of_nonneg_right hab (hf t)

/-- The weights `1 / √(k+1)`. -/
noncomputable def v (k : ℕ) : ℝ := (Real.sqrt ((k : ℝ) + 1))⁻¹

lemma v_pos (k : ℕ) : 0 < v k := by
  unfold v; positivity

lemma v_sq (k : ℕ) : v k * v k = 1 / ((k : ℝ) + 1) := by
  unfold v
  rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]

lemma v_anti {a b : ℕ} (h : a ≤ b) : v b ≤ v a := by
  unfold v
  have ha : (0 : ℝ) < Real.sqrt ((a : ℝ) + 1) := by positivity
  have hab : Real.sqrt ((a : ℝ) + 1) ≤ Real.sqrt ((b : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    linarith
  exact inv_anti₀ ha hab

/-- The sum of the weights over any set of `a` indices is at most `2 √a`. -/
lemma sum_v_le (B : Finset ℕ) : ∑ k ∈ B, v k ≤ 2 * Real.sqrt (B.card) := by
  induction B using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have hnot : a ∉ s := fun h => lt_irrefl a (hs a h)
    rw [Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot]
    have hcard : s.card ≤ a := by
      have hsub : s ⊆ Finset.range a := fun x hx => Finset.mem_range.2 (hs x hx)
      simpa using Finset.card_le_card hsub
    have h1 : v a ≤ v s.card := v_anti hcard
    have h2 : v s.card + 2 * Real.sqrt (s.card) ≤ 2 * Real.sqrt ((s.card + 1 : ℕ)) := by
      unfold v
      push_cast
      set t : ℝ := (s.card : ℝ)
      have ht : 0 ≤ t := Nat.cast_nonneg _
      have hs1 : 0 < Real.sqrt (t + 1) := by positivity
      have hsq1 : Real.sqrt (t + 1) ^ 2 = t + 1 := Real.sq_sqrt (by linarith)
      have hsq0 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
      have hs0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
      have hle : Real.sqrt t ≤ Real.sqrt (t + 1) := Real.sqrt_le_sqrt (by linarith)
      rw [inv_eq_one_div, div_add' _ _ _ hs1.ne', div_le_iff₀ hs1]
      nlinarith
    linarith

/-- Block sizes: `m b` with a long enough harmonic sum. -/
lemma exists_m (b : ℕ) : ∃ m : ℕ, 1 ≤ m ∧
    ((b : ℝ) + 1) * 4 ^ b ≤ ∑ k ∈ range (m ^ 2), 1 / ((k : ℝ) + 1) := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop
    (((b : ℝ) + 1) * 4 ^ b)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨N + 1, by omega, hN _ ?_⟩
  nlinarith

noncomputable def m (b : ℕ) : ℕ := Classical.choose (exists_m b)

lemma m_pos (b : ℕ) : 1 ≤ m b := (Classical.choose_spec (exists_m b)).1

lemma m_spec (b : ℕ) : ((b : ℝ) + 1) * 4 ^ b ≤ ∑ k ∈ range (m b ^ 2), 1 / ((k : ℝ) + 1) :=
  (Classical.choose_spec (exists_m b)).2

/-- The size of block `b`. -/
noncomputable def n (b : ℕ) : ℕ := m b ^ 2

/-- The normalising constant of block `b`: `2^(-b) / m b`, so that `c b ^ 2 * n b = 4^(-b)`. -/
noncomputable def c (b : ℕ) : ℝ := (1 / 2) ^ b / (m b : ℝ)

lemma m_pos' (b : ℕ) : (0 : ℝ) < m b := by exact_mod_cast m_pos b

lemma c_pos (b : ℕ) : 0 < c b := by
  unfold c; have := m_pos' b; positivity

lemma c_sq_mul_n (b : ℕ) : c b ^ 2 * (n b : ℝ) = (1 / 4) ^ b := by
  unfold c n
  have := m_pos' b
  push_cast
  field_simp
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma sqrt_n (b : ℕ) : Real.sqrt (n b) = m b := by
  unfold n; push_cast
  exact Real.sqrt_sq (m_pos' b).le

/-- The values of the operator. -/
noncomputable def Tfun (x : X) (q : I) : ℝ :=
  if q.2 < n q.1 then c q.1 * ∑ k ∈ range (n q.1), x (q.1, k + q.2) * v k else 0

/-- The basic estimate: the value at `(b, l)` is controlled by the number of non-zero entries
of `x` in the window `l, …, l + n b - 1` of block `b`. -/
lemma abs_Tfun_le (x : X) (M : ℝ) (hM : ∀ q, |x q| ≤ M) (q : I) :
    |Tfun x q| ≤ c q.1 * M * (2 * Real.sqrt
      ((range (n q.1)).filter (fun k => x (q.1, k + q.2) ≠ 0)).card) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM q)
  unfold Tfun
  split_ifs with hq
  · rw [abs_mul, abs_of_pos (c_pos _), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (c_pos _).le
    calc |∑ k ∈ range (n q.1), x (q.1, k + q.2) * v k|
        ≤ ∑ k ∈ range (n q.1), |x (q.1, k + q.2) * v k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ (range (n q.1)).filter (fun k => x (q.1, k + q.2) ≠ 0),
            |x (q.1, k + q.2) * v k| := by
          symm
          apply Finset.sum_filter_of_ne
          intro k _ hk h0
          apply hk
          rw [h0, zero_mul, abs_zero]
      _ ≤ ∑ k ∈ (range (n q.1)).filter (fun k => x (q.1, k + q.2) ≠ 0), M * v k := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul, abs_of_pos (v_pos k)]
          exact mul_le_mul_of_nonneg_right (hM _) (v_pos k).le
      _ = M * ∑ k ∈ (range (n q.1)).filter (fun k => x (q.1, k + q.2) ≠ 0), v k := by
          rw [Finset.mul_sum]
      _ ≤ M * (2 * Real.sqrt
            ((range (n q.1)).filter (fun k => x (q.1, k + q.2) ≠ 0)).card) :=
          mul_le_mul_of_nonneg_left (sum_v_le _) hM0
  · rw [abs_zero]
    have := c_pos q.1
    positivity

lemma abs_Tfun_le_norm (x : X) (q : I) : |Tfun x q| ≤ 2 * ‖x‖ := by
  have h := abs_Tfun_le x ‖x‖ (fun q => by simpa using x.norm_coe_le_norm q) q
  refine h.trans ?_
  have hcard : (((range (n q.1)).filter (fun k => x (q.1, k + q.2) ≠ 0)).card : ℝ) ≤ n q.1 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hsqrt : Real.sqrt
      ((range (n q.1)).filter (fun k => x (q.1, k + q.2) ≠ 0)).card ≤ m q.1 := by
    rw [← sqrt_n]; exact Real.sqrt_le_sqrt hcard
  have hc : c q.1 * (m q.1 : ℝ) ≤ 1 := by
    unfold c
    rw [div_mul_cancel₀ _ (m_pos' q.1).ne']
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hx := norm_nonneg x
  have hc0 := (c_pos q.1).le
  calc c q.1 * ‖x‖ * (2 * Real.sqrt
        ((range (n q.1)).filter (fun k => x (q.1, k + q.2) ≠ 0)).card)
      ≤ c q.1 * ‖x‖ * (2 * (m q.1 : ℝ)) := by gcongr
    _ = 2 * ‖x‖ * (c q.1 * (m q.1 : ℝ)) := by ring
    _ ≤ 2 * ‖x‖ * 1 := by gcongr
    _ = 2 * ‖x‖ := by ring

lemma Tfun_add (x y : X) (q : I) : Tfun (x + y) q = Tfun x q + Tfun y q := by
  unfold Tfun
  split_ifs
  · simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      mul_add]
  · simp

lemma Tfun_smul (a : ℝ) (x : X) (q : I) : Tfun (a • x) q = a * Tfun x q := by
  unfold Tfun
  split_ifs
  · simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _; ring
  · simp

/-- The operator `T`. -/
noncomputable def T : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (Tfun x) (2 * ‖x‖)
        (fun q => by simpa using abs_Tfun_le_norm x q)
      map_add' := fun x y => by
        ext q
        simp [Tfun_add]
      map_smul' := fun a x => by
        ext q
        simp [Tfun_smul] }
    2
    (fun x => by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro q
      simpa using abs_Tfun_le_norm x q)

lemma T_apply (x : X) (q : I) : T x q = Tfun x q := rfl

/-! ### `T` is disjoint 2-summing -/

/-- The number of non-zero entries of `x` among the first `2 * n b` positions of block `b`. -/
noncomputable def cnt (x : X) (b : ℕ) : ℕ :=
  ((range (2 * n b)).filter (fun pos => x (b, pos) ≠ 0)).card

lemma cnt_le (x : X) (b : ℕ) : cnt x b ≤ 2 * n b :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

lemma sq_Tfun_le (x : X) (M : ℝ) (hM : ∀ q, |x q| ≤ M) (q : I) :
    Tfun x q ^ 2 ≤ 4 * M ^ 2 * c q.1 ^ 2 * (cnt x q.1 : ℝ) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM q)
  by_cases hq : q.2 < n q.1
  · have h := abs_Tfun_le x M hM q
    have hcard : ((range (n q.1)).filter (fun k => x (q.1, k + q.2) ≠ 0)).card ≤ cnt x q.1 := by
      apply Finset.card_le_card_of_injOn (fun k => k + q.2)
      · intro k hk
        have hk' := Finset.mem_filter.1 (Finset.mem_coe.1 hk)
        have hk1 : k < n q.1 := Finset.mem_range.1 hk'.1
        have hk2 : k + q.2 < 2 * n q.1 := by omega
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk2, hk'.2⟩)
      · intro k₁ _ k₂ _ h12
        simpa using h12
    have hcard' : (((range (n q.1)).filter (fun k => x (q.1, k + q.2) ≠ 0)).card : ℝ)
        ≤ (cnt x q.1 : ℝ) := by exact_mod_cast hcard
    set K : ℝ := (((range (n q.1)).filter (fun k => x (q.1, k + q.2) ≠ 0)).card : ℝ)
    have hK : 0 ≤ K := Nat.cast_nonneg _
    have hc := (c_pos q.1).le
    have h2 : Tfun x q ^ 2 ≤ (c q.1 * M * (2 * Real.sqrt K)) ^ 2 := by
      rw [← sq_abs (Tfun x q)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have h3 : (c q.1 * M * (2 * Real.sqrt K)) ^ 2 = 4 * M ^ 2 * c q.1 ^ 2 * K := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK]; ring
    rw [h3] at h2
    refine h2.trans ?_
    have : 0 ≤ 4 * M ^ 2 * c q.1 ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left hcard' this
  · have h0 : Tfun x q = 0 := by unfold Tfun; rw [if_neg hq]
    rw [h0, zero_pow two_ne_zero]
    have : (0 : ℝ) ≤ (cnt x q.1 : ℝ) := Nat.cast_nonneg _
    positivity

lemma disjoint_apply {k : ℕ} (x : Fin k → X) (hd : ∀ i j, i ≠ j → |x i| ⊓ |x j| = 0)
    (i j : Fin k) (hij : i ≠ j) (q : I) : x i q = 0 ∨ x j q = 0 := by
  have h := congrArg (fun f : X => f q) (hd i j hij)
  simp only [BoundedContinuousFunction.coe_inf, BoundedContinuousFunction.coe_abs,
    Pi.inf_apply, Pi.abs_apply, BoundedContinuousFunction.coe_zero, Pi.zero_apply] at h
  rcases le_total |x i q| |x j q| with hle | hle
  · left
    rw [inf_eq_left.2 hle] at h
    exact abs_eq_zero.1 h
  · right
    rw [inf_eq_right.2 hle] at h
    exact abs_eq_zero.1 h

lemma sum_cnt_le {k : ℕ} (x : Fin k → X) (hd : ∀ i j, i ≠ j → |x i| ⊓ |x j| = 0) (b : ℕ) :
    ∑ i, cnt (x i) b ≤ 2 * n b := by
  unfold cnt
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ pos ∈ range (2 * n b), ∑ i : Fin k, (if x i (b, pos) ≠ 0 then 1 else 0)
      ≤ ∑ pos ∈ range (2 * n b), 1 := by
        apply Finset.sum_le_sum
        intro pos _
        rw [← Finset.card_filter]
        apply Finset.card_le_one.2
        intro i hi j hj
        by_contra hij
        rcases disjoint_apply x hd i j hij (b, pos) with h | h
        · exact (Finset.mem_filter.1 hi).2 h
        · exact (Finset.mem_filter.1 hj).2 h
    _ = 2 * n b := by simp

lemma sum_norm_sq_le {k : ℕ} (x : Fin k → X) (hd : ∀ i j, i ≠ j → |x i| ⊓ |x j| = 0)
    (M : ℝ) (hM : ∀ i q, |x i q| ≤ M) :
    ∑ i, ‖T (x i)‖ ^ 2 ≤ 16 * M ^ 2 := by
  set g : Fin k → ℕ → ℝ := fun i b => 4 * M ^ 2 * c b ^ 2 * (cnt (x i) b : ℝ) with hg
  have hg0 : ∀ i b, 0 ≤ g i b := fun i b => by
    have : (0 : ℝ) ≤ (cnt (x i) b : ℝ) := Nat.cast_nonneg _
    simp only [hg]; positivity
  have hgeo : Summable (fun b : ℕ => 8 * M ^ 2 * (1 / 4 : ℝ) ^ b) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hgle : ∀ i b, g i b ≤ 8 * M ^ 2 * (1 / 4 : ℝ) ^ b := fun i b => by
    have h1 : (cnt (x i) b : ℝ) ≤ 2 * (n b : ℝ) := by exact_mod_cast cnt_le (x i) b
    have h2 : 0 ≤ 4 * M ^ 2 * c b ^ 2 := by positivity
    calc g i b ≤ 4 * M ^ 2 * c b ^ 2 * (2 * (n b : ℝ)) := mul_le_mul_of_nonneg_left h1 h2
      _ = 8 * M ^ 2 * (c b ^ 2 * (n b : ℝ)) := by ring
      _ = 8 * M ^ 2 * (1 / 4 : ℝ) ^ b := by rw [c_sq_mul_n]
  have hsum : ∀ i, Summable (g i) := fun i =>
    Summable.of_nonneg_of_le (hg0 i) (hgle i) hgeo
  have hnorm : ∀ i, ‖T (x i)‖ ^ 2 ≤ ∑' b, g i b := fun i => by
    have ht0 : 0 ≤ ∑' b, g i b := tsum_nonneg (hg0 i)
    have h1 : ‖T (x i)‖ ≤ Real.sqrt (∑' b, g i b) := by
      rw [BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _)]
      intro q
      rw [Real.norm_eq_abs, T_apply]
      apply Real.abs_le_sqrt
      exact (sq_Tfun_le (x i) M (hM i) q).trans ((hsum i).le_tsum q.1 (fun j _ => hg0 i j))
    calc ‖T (x i)‖ ^ 2 ≤ Real.sqrt (∑' b, g i b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ∑' b, g i b := Real.sq_sqrt ht0
  have hcol : ∀ b, ∑ i, g i b ≤ 8 * M ^ 2 * (1 / 4 : ℝ) ^ b := fun b => by
    have h1 : ((∑ i, cnt (x i) b : ℕ) : ℝ) ≤ 2 * (n b : ℝ) := by
      exact_mod_cast sum_cnt_le x hd b
    have h2 : 0 ≤ 4 * M ^ 2 * c b ^ 2 := by positivity
    calc ∑ i, g i b = 4 * M ^ 2 * c b ^ 2 * ((∑ i, cnt (x i) b : ℕ) : ℝ) := by
          simp only [hg]; rw [← Finset.mul_sum]; push_cast; rfl
      _ ≤ 4 * M ^ 2 * c b ^ 2 * (2 * (n b : ℝ)) := mul_le_mul_of_nonneg_left h1 h2
      _ = 8 * M ^ 2 * (c b ^ 2 * (n b : ℝ)) := by ring
      _ = 8 * M ^ 2 * (1 / 4 : ℝ) ^ b := by rw [c_sq_mul_n]
  calc ∑ i, ‖T (x i)‖ ^ 2 ≤ ∑ i, ∑' b, g i b := Finset.sum_le_sum (fun i _ => hnorm i)
    _ = ∑' b, ∑ i, g i b := (Summable.tsum_finsetSum (fun i _ => hsum i)).symm
    _ ≤ ∑' b : ℕ, 8 * M ^ 2 * (1 / 4 : ℝ) ^ b :=
        Summable.tsum_le_tsum hcol (summable_sum (fun i _ => hsum i)) hgeo
    _ = 8 * M ^ 2 * (1 - 1 / 4 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ ≤ 16 * M ^ 2 := by
        have : 0 ≤ M ^ 2 := sq_nonneg M
        norm_num
        nlinarith

/-- Evaluation at a point is a functional of norm at most one. -/
lemma norm_eval_le (q : I) : ‖BoundedContinuousFunction.evalCLM ℝ q (β := ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun f => by simpa using f.norm_coe_le_norm q)

lemma bddAbove_weak {k : ℕ} (x : Fin k → X) :
    BddAbove (Set.range fun φ : {φ : X →L[ℝ] ℝ // ‖φ‖ ≤ 1} =>
      Real.sqrt (∑ i, |φ.1 (x i)| ^ 2)) := by
  refine ⟨Real.sqrt (∑ i, ‖x i‖ ^ 2), ?_⟩
  rintro _ ⟨φ, rfl⟩
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have h1 : |φ.1 (x i)| ≤ ‖x i‖ := by
    have := φ.1.le_opNorm (x i)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    calc ‖φ.1‖ * ‖x i‖ ≤ 1 * ‖x i‖ := mul_le_mul_of_nonneg_right φ.2 (norm_nonneg _)
      _ = ‖x i‖ := one_mul _
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

theorem disjointSumming_T : DisjointSumming 2 T := by
  refine ⟨4, fun k x hd => ?_⟩
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
  set S : ℝ := ⨆ φ : {φ : X →L[ℝ] ℝ // ‖φ‖ ≤ 1}, Real.sqrt (∑ i, |φ.1 (x i)| ^ 2) with hS
  have hS0 : 0 ≤ S := Real.iSup_nonneg (fun φ => Real.sqrt_nonneg _)
  have hM : ∀ i q, |x i q| ≤ S := fun i q => by
    have h1 := le_ciSup (bddAbove_weak x) ⟨BoundedContinuousFunction.evalCLM ℝ q, norm_eval_le q⟩
    refine le_trans ?_ h1
    apply Real.le_sqrt_of_sq_le
    simp only [BoundedContinuousFunction.evalCLM_apply]
    exact Finset.single_le_sum (f := fun j => |x j q| ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  have h := sum_norm_sq_le x hd S hM
  calc Real.sqrt (∑ i, ‖T (x i)‖ ^ 2) ≤ Real.sqrt (16 * S ^ 2) := Real.sqrt_le_sqrt h
    _ = 4 * S := by
        rw [show 16 * S ^ 2 = (4 * S) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-! ### `T` is not positive 2-summing -/

/-- The harmonic sum of block `b`. -/
noncomputable def H (b : ℕ) : ℝ := ∑ k ∈ range (n b), 1 / ((k : ℝ) + 1)

lemma H_ge (b : ℕ) : ((b : ℝ) + 1) * 4 ^ b ≤ H b := m_spec b

lemma H_pos (b : ℕ) : 0 < H b := lt_of_lt_of_le (by positivity) (H_ge b)

lemma v_le_one (k : ℕ) : v k ≤ 1 := by
  have h := v_anti (Nat.zero_le k)
  have h0 : v 0 = 1 := by unfold v; simp
  rwa [h0] at h

/-- The test vectors: the weights `v`, shifted by `l`, in block `b`. -/
noncomputable def xfun (b l : ℕ) (q : I) : ℝ :=
  if q.1 = b ∧ l ≤ q.2 ∧ q.2 < l + n b then v (q.2 - l) else 0

lemma xfun_nonneg (b l : ℕ) (q : I) : 0 ≤ xfun b l q := by
  unfold xfun
  split_ifs
  · exact (v_pos _).le
  · exact le_rfl

lemma xfun_le_one (b l : ℕ) (q : I) : xfun b l q ≤ 1 := by
  unfold xfun
  split_ifs
  · exact v_le_one _
  · exact zero_le_one

noncomputable def xb (b l : ℕ) : X :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (xfun b l) 1 (fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (xfun_nonneg b l q)]
    exact xfun_le_one b l q)

lemma xb_apply (b l : ℕ) (q : I) : xb b l q = xfun b l q := rfl

lemma xb_nonneg (b l : ℕ) : 0 ≤ xb b l := fun q => xfun_nonneg b l q

/-- The value of `T (xb b l)` at `(b, l)` is `c b * H b`. -/
lemma T_xb (b l : ℕ) (hl : l < n b) : T (xb b l) (b, l) = c b * H b := by
  rw [T_apply]
  unfold Tfun H
  rw [if_pos hl]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k < n b := Finset.mem_range.1 hk
  rw [xb_apply]
  unfold xfun
  rw [if_pos ⟨rfl, by omega, by omega⟩]
  simp only [Nat.add_sub_cancel]
  exact v_sq k

lemma norm_T_xb (b l : ℕ) (hl : l < n b) : c b * H b ≤ ‖T (xb b l)‖ := by
  have h := (T (xb b l)).norm_coe_le_norm (b, l)
  rw [T_xb b l hl, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (c_pos b).le (H_pos b).le)] at h
  exact h

/-- At every point, the squares of the test vectors add up to at most `H b`. -/
lemma sum_sq_xb_le (b : ℕ) (q : I) : ∑ l ∈ range (n b), xb b l q ^ 2 ≤ H b := by
  unfold H
  have hstep : ∀ l ∈ range (n b), xb b l q ^ 2 =
      if q.1 = b ∧ l ≤ q.2 ∧ q.2 < l + n b then 1 / (((q.2 - l : ℕ) : ℝ) + 1) else 0 := by
    intro l _
    rw [xb_apply]
    unfold xfun
    split_ifs
    · rw [sq, v_sq]
    · simp
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
  have hinj : Set.InjOn (fun l : ℕ => q.2 - l)
      ((range (n b)).filter (fun l => q.1 = b ∧ l ≤ q.2 ∧ q.2 < l + n b) : Set ℕ) := by
    intro l₁ h₁ l₂ h₂ h12
    have h₁' := (Finset.mem_filter.1 (Finset.mem_coe.1 h₁)).2
    have h₂' := (Finset.mem_filter.1 (Finset.mem_coe.1 h₂)).2
    have h12' : q.2 - l₁ = q.2 - l₂ := h12
    omega
  rw [← Finset.sum_image (f := fun k : ℕ => 1 / ((k : ℝ) + 1)) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hk
    have hl' := (Finset.mem_filter.1 hl).2
    exact Finset.mem_range.2 (by omega)
  · intro k _ _
    positivity

/-- For a functional of norm at most one, the squares of its values on the test vectors add up
to at most `H b`. -/
lemma weak_sq_le (b : ℕ) (φ : X →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) :
    ∑ l ∈ range (n b), φ (xb b l) ^ 2 ≤ H b := by
  set S : ℝ := ∑ l ∈ range (n b), φ (xb b l) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have hH0 : 0 ≤ H b := (H_pos b).le
  have h1 : S = φ (∑ l ∈ range (n b), φ (xb b l) • xb b l) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul, smul_eq_mul, sq]
  have h2 : ‖∑ l ∈ range (n b), φ (xb b l) • xb b l‖ ≤ Real.sqrt S * Real.sqrt (H b) := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro q
    rw [Real.norm_eq_abs, ← Real.sqrt_mul hS0]
    apply Real.abs_le_sqrt
    have hval : (∑ l ∈ range (n b), φ (xb b l) • xb b l) q =
        ∑ l ∈ range (n b), φ (xb b l) * xb b l q := by
      simp
    rw [hval]
    calc (∑ l ∈ range (n b), φ (xb b l) * xb b l q) ^ 2
        ≤ (∑ l ∈ range (n b), φ (xb b l) ^ 2) * ∑ l ∈ range (n b), xb b l q ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ S * H b := mul_le_mul_of_nonneg_left (sum_sq_xb_le b q) hS0
  have h3 : S ≤ Real.sqrt S * Real.sqrt (H b) := by
    calc S = φ (∑ l ∈ range (n b), φ (xb b l) • xb b l) := h1
      _ ≤ |φ (∑ l ∈ range (n b), φ (xb b l) • xb b l)| := le_abs_self _
      _ ≤ ‖φ‖ * ‖∑ l ∈ range (n b), φ (xb b l) • xb b l‖ := by
          rw [← Real.norm_eq_abs]; exact φ.le_opNorm _
      _ ≤ 1 * ‖∑ l ∈ range (n b), φ (xb b l) • xb b l‖ :=
          mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
      _ ≤ Real.sqrt S * Real.sqrt (H b) := by rw [one_mul]; exact h2
  by_cases hz : S = 0
  · rw [hz]; exact hH0
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hz)
    have hsq : 0 < Real.sqrt S := Real.sqrt_pos.2 hSpos
    have h4 : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * Real.sqrt (H b) := by
      rw [Real.mul_self_sqrt hS0]; exact h3
    have h5 : Real.sqrt S ≤ Real.sqrt (H b) := le_of_mul_le_mul_left h4 hsq
    exact (Real.sqrt_le_sqrt_iff hH0).1 h5

theorem not_positiveSumming_T : ¬ PositiveSumming 2 T := by
  rintro ⟨C, hC⟩
  obtain ⟨b, hb⟩ := exists_nat_gt (C ^ 2)
  have h := hC (n b) (fun l => xb b l) (fun l => xb_nonneg b l)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  set S : ℝ := ⨆ φ : {φ : X →L[ℝ] ℝ // ‖φ‖ ≤ 1},
    Real.sqrt (∑ i : Fin (n b), |φ.1 (xb b i)| ^ 2) with hS
  have hS0 : 0 ≤ S := Real.iSup_nonneg (fun φ => Real.sqrt_nonneg _)
  have hSle : S ≤ Real.sqrt (H b) := by
    have hne : Nonempty {φ : X →L[ℝ] ℝ // ‖φ‖ ≤ 1} :=
      ⟨⟨(0 : X →L[ℝ] ℝ), (norm_zero (E := X →L[ℝ] ℝ)).le.trans zero_le_one⟩⟩
    apply ciSup_le
    intro φ
    apply Real.sqrt_le_sqrt
    have h1 := weak_sq_le b φ.1 φ.2
    rw [← Fin.sum_univ_eq_sum_range (fun l => φ.1 (xb b l) ^ 2)] at h1
    simpa only [sq_abs] using h1
  have hH0 := (H_pos b).le
  -- lower bound for the left-hand side
  have hlow : (1 / 4 : ℝ) ^ b * H b ^ 2 ≤ ∑ i : Fin (n b), ‖T (xb b i)‖ ^ 2 := by
    have h1 : ∀ i : Fin (n b), (c b * H b) ^ 2 ≤ ‖T (xb b i)‖ ^ 2 := fun i =>
      pow_le_pow_left₀ (mul_nonneg (c_pos b).le hH0) (norm_T_xb b i i.2) 2
    calc (1 / 4 : ℝ) ^ b * H b ^ 2 = ∑ _i : Fin (n b), (c b * H b) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
            ← c_sq_mul_n]
          ring
      _ ≤ ∑ i : Fin (n b), ‖T (xb b i)‖ ^ 2 := Finset.sum_le_sum (fun i _ => h1 i)
  -- upper bound from the assumed inequality
  have hup : Real.sqrt (∑ i : Fin (n b), ‖T (xb b i)‖ ^ 2) ≤ |C| * Real.sqrt (H b) := by
    calc Real.sqrt (∑ i : Fin (n b), ‖T (xb b i)‖ ^ 2) ≤ C * S := h
      _ ≤ |C| * S := mul_le_mul_of_nonneg_right (le_abs_self C) hS0
      _ ≤ |C| * Real.sqrt (H b) := mul_le_mul_of_nonneg_left hSle (abs_nonneg C)
  have hup2 : ∑ i : Fin (n b), ‖T (xb b i)‖ ^ 2 ≤ C ^ 2 * H b := by
    have hnn : 0 ≤ ∑ i : Fin (n b), ‖T (xb b i)‖ ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hup 2
    rwa [Real.sq_sqrt hnn, mul_pow, sq_abs, Real.sq_sqrt hH0] at this
  have hfin : (1 / 4 : ℝ) ^ b * H b ≤ C ^ 2 := by
    have h1 : (1 / 4 : ℝ) ^ b * H b ^ 2 ≤ C ^ 2 * H b := hlow.trans hup2
    have h2 : ((1 / 4 : ℝ) ^ b * H b) * H b ≤ C ^ 2 * H b := by
      calc ((1 / 4 : ℝ) ^ b * H b) * H b = (1 / 4 : ℝ) ^ b * H b ^ 2 := by ring
        _ ≤ C ^ 2 * H b := h1
    exact le_of_mul_le_mul_right h2 (H_pos b)
  have hbig : (b : ℝ) + 1 ≤ (1 / 4 : ℝ) ^ b * H b := by
    have h1 := H_ge b
    have h2 : (1 / 4 : ℝ) ^ b * (((b : ℝ) + 1) * 4 ^ b) = (b : ℝ) + 1 := by
      rw [mul_comm ((b : ℝ) + 1), ← mul_assoc, ← mul_pow]
      norm_num
    calc (b : ℝ) + 1 = (1 / 4 : ℝ) ^ b * (((b : ℝ) + 1) * 4 ^ b) := h2.symm
      _ ≤ (1 / 4 : ℝ) ^ b * H b := mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

end MO326975

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326975.main) := by
  intro h
  exact MO326975.not_positiveSumming_T
    ((h 2 (by norm_num) MO326975.X MO326975.X MO326975.T).2 MO326975.disjointSumming_T)
