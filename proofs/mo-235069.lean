import OMAStatements.S_mo_235069

namespace OMA.P_mo_235069

private noncomputable def m (k : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ (k + 1) * Real.exp ((2 : ℝ) ^ (k + 1))⌉₊

private lemma two_pow_exp_ge_one (k : ℕ) :
    (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * Real.exp ((2 : ℝ) ^ (k + 1)) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ Real.exp ((2 : ℝ) ^ (k + 1)) := Real.one_le_exp (by positivity)
  nlinarith

private lemma m_pos (k : ℕ) : 0 < m k := by
  unfold m
  exact Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one (two_pow_exp_ge_one k))

private lemma le_m (k : ℕ) :
    (2 : ℝ) ^ (k + 1) * Real.exp ((2 : ℝ) ^ (k + 1)) ≤ (m k : ℝ) :=
  Nat.le_ceil _

private lemma m_le (k : ℕ) :
    (m k : ℝ) ≤ 2 * ((2 : ℝ) ^ (k + 1) * Real.exp ((2 : ℝ) ^ (k + 1))) := by
  have h1 := two_pow_exp_ge_one k
  have h2 : (m k : ℝ) < (2 : ℝ) ^ (k + 1) * Real.exp ((2 : ℝ) ^ (k + 1)) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  linarith

private noncomputable def S : ℕ → ℕ
  | 0 => 0
  | k + 1 => S k + m k

private lemma S_strictMono : StrictMono S :=
  strictMono_nat_of_lt_succ fun k => Nat.lt_add_of_pos_right (m_pos k)

private lemma exists_lt_S_succ (n : ℕ) : ∃ k, n < S (k + 1) :=
  ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (S_strictMono.id_le (n + 1))⟩

private noncomputable def blk (n : ℕ) : ℕ :=
  Nat.find (exists_lt_S_succ n)

private lemma lt_S_blk_succ (n : ℕ) : n < S (blk n + 1) :=
  Nat.find_spec (exists_lt_S_succ n)

private lemma S_blk_le (n : ℕ) : S (blk n) ≤ n := by
  cases h : blk n with
  | zero => simp [S]
  | succ j =>
    have hlt : j < blk n := by omega
    have hmin := Nat.find_min (exists_lt_S_succ n) hlt
    omega

private lemma blk_eq_of_mem {n k : ℕ} (h1 : S k ≤ n) (h2 : n < S (k + 1)) : blk n = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : S (blk n + 1) ≤ S k := S_strictMono.monotone (Nat.succ_le_of_lt hlt)
    have := lt_S_blk_succ n
    omega
  · have : S (k + 1) ≤ S (blk n) := S_strictMono.monotone (Nat.succ_le_of_lt hgt)
    have := S_blk_le n
    omega

private noncomputable def h (n : ℕ) : ℝ :=
  Real.exp (-((2 : ℝ) ^ (blk n + 1)))

private lemma h_pos (n : ℕ) : 0 < h n :=
  Real.exp_pos _

private lemma h_le_one (n : ℕ) : h n ≤ 1 := by
  unfold h
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private noncomputable def g (p : ℝ) (n : ℕ) : ℝ :=
  (h n) ^ (1 / p)

private lemma g_nonneg (p : ℝ) (n : ℕ) : 0 ≤ g p n :=
  Real.rpow_nonneg (h_pos n).le _

private lemma g_le_one {p : ℝ} (hp : 1 ≤ p) (n : ℕ) : g p n ≤ 1 :=
  Real.rpow_le_one (h_pos n).le (h_le_one n) (by positivity)

private noncomputable def T (p : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun f n := f 0 * g p n
  map_add' f₁ f₂ := by ext n; simp [add_mul]
  map_smul' c f := by ext n; simp [mul_assoc]

private lemma sum_range_S (r : ℝ) (K : ℕ) :
    ∑ n ∈ Finset.range (S K), (h n) ^ r =
      ∑ k ∈ Finset.range K, (m k : ℝ) * Real.exp (-r * (2 : ℝ) ^ (k + 1)) := by
  induction K with
  | zero => simp [S]
  | succ K ih =>
    rw [S, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    have hcongr : ∀ j ∈ Finset.range (m K),
        (h (S K + j)) ^ r = Real.exp (-r * (2 : ℝ) ^ (K + 1)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hb : blk (S K + j) = K := blk_eq_of_mem (Nat.le_add_right _ _) (by rw [S]; omega)
      unfold h
      rw [hb, ← Real.exp_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum_two_pow_succ (K : ℕ) :
    ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ K - 2 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_half_pow_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h_eq : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h_eq]
  have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma exp_neg_le_two_div_sq {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 2 / u ^ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg hu.le 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hq : u ^ 2 / 2 ≤ Real.exp u := by linarith
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hu 2)]
  have hpos : 0 < Real.exp u := Real.exp_pos u
  rw [inv_mul_eq_div, div_le_iff₀ hpos]
  linarith

private lemma exists_two_pow_gt (x : ℝ) : ∃ k : ℕ, x < (2 : ℝ) ^ (k + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt x
  refine ⟨k, lt_trans hk ?_⟩
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast h1
  have h3 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
  linarith

private lemma sum_weighted_exp_le {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 1) * Real.exp (-ε * (2 : ℝ) ^ (k + 1)) ≤ 6 / ε := by
  classical
  let K := Nat.find (exists_two_pow_gt (1 / ε))
  have hK_gt : 1 / ε < (2 : ℝ) ^ (K + 1) := Nat.find_spec (exists_two_pow_gt (1 / ε))
  have h_enlarge :
      ∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 1) * Real.exp (-ε * (2 : ℝ) ^ (k + 1)) ≤
        ∑ k ∈ Finset.range (K + N), (2 : ℝ) ^ (k + 1) * Real.exp (-ε * (2 : ℝ) ^ (k + 1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.range_mono (Nat.le_add_left N K)
    · intro k _ _; positivity
  have h_part1 :
      ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * Real.exp (-ε * (2 : ℝ) ^ (k + 1)) ≤ 2 / ε := by
    have hle :
        ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * Real.exp (-ε * (2 : ℝ) ^ (k + 1)) ≤
          ∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) := by
      apply Finset.sum_le_sum
      intro k _
      have hexp : Real.exp (-ε * (2 : ℝ) ^ (k + 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) by positivity])
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) by positivity]
    rw [sum_two_pow_succ] at hle
    cases hK : K with
    | zero =>
      rw [hK] at hle
      have : (0 : ℝ) ≤ 2 / ε := by positivity
      linarith
    | succ K' =>
      have hmin : ¬ (1 / ε < (2 : ℝ) ^ (K' + 1)) :=
        Nat.find_min (exists_two_pow_gt (1 / ε)) (by omega : K' < K)
      have hK_le : (2 : ℝ) ^ (K' + 1) ≤ 1 / ε := not_lt.mp hmin
      rw [hK] at hle
      linarith [show 2 * (1 / ε) = 2 / ε by ring]
  have h_part2 :
      ∑ j ∈ Finset.range N,
          (2 : ℝ) ^ (K + j + 1) * Real.exp (-ε * (2 : ℝ) ^ (K + j + 1)) ≤ 4 / ε := by
    have hterm : ∀ j : ℕ,
        (2 : ℝ) ^ (K + j + 1) * Real.exp (-ε * (2 : ℝ) ^ (K + j + 1)) ≤
          (2 / (ε ^ 2 * (2 : ℝ) ^ (K + 1))) * (1 / 2 : ℝ) ^ j := by
      intro j
      have hu : 0 < ε * (2 : ℝ) ^ (K + j + 1) := by positivity
      have hexp := exp_neg_le_two_div_sq hu
      have h1 : (2 : ℝ) ^ (K + j + 1) * Real.exp (-ε * (2 : ℝ) ^ (K + j + 1)) ≤
          (2 : ℝ) ^ (K + j + 1) * (2 / (ε * (2 : ℝ) ^ (K + j + 1)) ^ 2) := by
        rw [show -ε * (2 : ℝ) ^ (K + j + 1) = -(ε * (2 : ℝ) ^ (K + j + 1)) by ring]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      refine le_trans h1 (le_of_eq ?_)
      have hpow : (2 : ℝ) ^ (K + j + 1) = (2 : ℝ) ^ (K + 1) * (2 : ℝ) ^ j := by
        rw [show K + j + 1 = (K + 1) + j by omega, pow_add]
      rw [hpow, one_div_pow]
      field_simp
    calc ∑ j ∈ Finset.range N,
            (2 : ℝ) ^ (K + j + 1) * Real.exp (-ε * (2 : ℝ) ^ (K + j + 1))
        ≤ ∑ j ∈ Finset.range N, (2 / (ε ^ 2 * (2 : ℝ) ^ (K + 1))) * (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (2 / (ε ^ 2 * (2 : ℝ) ^ (K + 1))) * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
          rw [← Finset.mul_sum]
      _ ≤ (2 / (ε ^ 2 * (2 : ℝ) ^ (K + 1))) * 2 :=
          mul_le_mul_of_nonneg_left (sum_half_pow_le N) (by positivity)
      _ = 4 / (ε ^ 2 * (2 : ℝ) ^ (K + 1)) := by ring
      _ ≤ 4 / ε := by
          have hden : ε < ε ^ 2 * (2 : ℝ) ^ (K + 1) := by
            have := mul_lt_mul_of_pos_left hK_gt (pow_pos hε 2)
            rwa [show ε ^ 2 * (1 / ε) = ε by field_simp] at this
          exact div_le_div_of_nonneg_left (by norm_num) hε hden.le
  calc ∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 1) * Real.exp (-ε * (2 : ℝ) ^ (k + 1))
      ≤ ∑ k ∈ Finset.range (K + N), (2 : ℝ) ^ (k + 1) * Real.exp (-ε * (2 : ℝ) ^ (k + 1)) :=
        h_enlarge
    _ = (∑ k ∈ Finset.range K, (2 : ℝ) ^ (k + 1) * Real.exp (-ε * (2 : ℝ) ^ (k + 1))) +
        (∑ j ∈ Finset.range N, (2 : ℝ) ^ (K + j + 1) * Real.exp (-ε * (2 : ℝ) ^ (K + j + 1))) := by
        rw [Finset.sum_range_add]
    _ ≤ 2 / ε + 4 / ε := add_le_add h_part1 h_part2
    _ = 6 / ε := by ring

private lemma h_rpow_summable_and_le {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n => (h n) ^ (1 + ε)) ∧ ∑' n, (h n) ^ (1 + ε) ≤ 12 / ε := by
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, (h n) ^ (1 + ε) ≤ 12 / ε := by
    intro N
    have hsub : ∑ n ∈ Finset.range N, (h n) ^ (1 + ε) ≤
        ∑ n ∈ Finset.range (S N), (h n) ^ (1 + ε) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.range_mono (S_strictMono.id_le N)
      · intro n _ _; exact Real.rpow_nonneg (h_pos n).le _
    rw [sum_range_S] at hsub
    have hblock : ∑ k ∈ Finset.range N, (m k : ℝ) * Real.exp (-(1 + ε) * (2 : ℝ) ^ (k + 1)) ≤
        2 * ∑ k ∈ Finset.range N, (2 : ℝ) ^ (k + 1) * Real.exp (-ε * (2 : ℝ) ^ (k + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have hm := m_le k
      have hmul : (m k : ℝ) * Real.exp (-(1 + ε) * (2 : ℝ) ^ (k + 1)) ≤
          2 * ((2 : ℝ) ^ (k + 1) * Real.exp ((2 : ℝ) ^ (k + 1))) *
            Real.exp (-(1 + ε) * (2 : ℝ) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
      refine le_trans hmul (le_of_eq ?_)
      rw [mul_assoc, mul_assoc, ← Real.exp_add,
          show (2 : ℝ) ^ (k + 1) + -(1 + ε) * (2 : ℝ) ^ (k + 1) = -ε * (2 : ℝ) ^ (k + 1) by ring]
    have hw := sum_weighted_exp_le hε N
    linarith [show 2 * (6 / ε) = 12 / ε by ring]
  have hnonneg : ∀ n, 0 ≤ (h n) ^ (1 + ε) := fun n => Real.rpow_nonneg (h_pos n).le _
  exact ⟨summable_of_sum_range_le hnonneg hbound, Real.tsum_le_of_sum_range_le hnonneg hbound⟩

private lemma rpow_inv_le_one_add {x q : ℝ} (hx : 0 ≤ x) (hq : 1 ≤ q) :
    x ^ (1 / q) ≤ 1 + x := by
  have hq_pos : 0 < q := by linarith
  have hinv_nonneg : 0 ≤ 1 / q := by positivity
  have hinv_le : 1 / q ≤ 1 := (div_le_one hq_pos).mpr hq
  rcases le_or_gt x 1 with hx1 | hx1
  · linarith [Real.rpow_le_one hx hx1 hinv_nonneg]
  · have := Real.rpow_le_rpow_of_exponent_le hx1.le hinv_le
    rw [Real.rpow_one] at this
    linarith

end OMA.P_mo_235069

open OMA.P_mo_235069 in
theorem OMA.solution : type_of% @OMA.S_mo_235069.main := by
  intro p hp
  have hp_pos : 0 < p := by linarith
  refine ⟨T p, 12 * p, by positivity, ?_, ?_, ?_⟩
  · intro f M hM hf n
    show |f 0 * g p n| ≤ M
    rw [abs_mul, abs_of_nonneg (g_nonneg p n)]
    calc |f 0| * g p n ≤ M * 1 := mul_le_mul (hf 0) (g_le_one hp n) (g_nonneg p n) hM
      _ = M := mul_one M
  · intro q hq f hf
    have hq_pos : 0 < q := by linarith
    have hqp_pos : 0 < q - p := by linarith
    let ε : ℝ := (q - p) / p
    have hε : 0 < ε := by positivity
    have h1ε : 1 + ε = q / p := by simp [ε]; field_simp; ring
    obtain ⟨hsumm, htsum⟩ := h_rpow_summable_and_le hε
    have hterm : ∀ n, |T p f n| ^ q = |f 0| ^ q * (h n) ^ (1 + ε) := by
      intro n
      show |f 0 * g p n| ^ q = |f 0| ^ q * (h n) ^ (1 + ε)
      rw [abs_mul, abs_of_nonneg (g_nonneg p n), Real.mul_rpow (abs_nonneg _) (g_nonneg p n)]
      unfold g
      rw [← Real.rpow_mul (h_pos n).le, show 1 / p * q = 1 + ε by rw [h1ε]; ring]
    have hsumT : Summable (fun n => |T p f n| ^ q) := by
      simpa only [hterm] using hsumm.mul_left (|f 0| ^ q)
    refine ⟨hsumT, ?_⟩
    have hf0 : |f 0| ^ q ≤ ∑' n, |f n| ^ q :=
      hf.le_tsum 0 fun k _ => Real.rpow_nonneg (abs_nonneg _) _
    have hsum_nonneg : 0 ≤ ∑' n, |f n| ^ q :=
      tsum_nonneg fun k => Real.rpow_nonneg (abs_nonneg _) _
    have htsum_eq : ∑' n, |T p f n| ^ q = |f 0| ^ q * ∑' n, (h n) ^ (1 + ε) := by
      simp only [hterm, tsum_mul_left]
    have h12 : 12 / ε = 12 * p / (q - p) := by simp [ε]; field_simp
    have hprod : ∑' n, |T p f n| ^ q ≤ (12 * p / (q - p)) * ∑' n, |f n| ^ q := by
      rw [htsum_eq, mul_comm]
      exact mul_le_mul (h12 ▸ htsum) hf0 (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
    have hrpow :
        (∑' n, |T p f n| ^ q) ^ (1 / q) ≤
          (12 * p / (q - p)) ^ (1 / q) * (∑' n, |f n| ^ q) ^ (1 / q) := by
      rw [← Real.mul_rpow (by positivity) hsum_nonneg]
      exact Real.rpow_le_rpow (tsum_nonneg fun k => Real.rpow_nonneg (abs_nonneg _) _)
        hprod (by positivity)
    have hC : (12 * p / (q - p)) ^ (1 / q) ≤ (12 * p) * (1 + 1 / (q - p)) := by
      have hle := rpow_inv_le_one_add (x := 12 * p / (q - p)) (q := q) (by positivity) (by linarith)
      have h12p : 1 ≤ 12 * p := by linarith
      have : 1 + 12 * p / (q - p) ≤ 12 * p * (1 + 1 / (q - p)) := by
        have heq : 12 * p * (1 + 1 / (q - p)) = 12 * p + 12 * p / (q - p) := by ring
        linarith
      exact le_trans hle this
    exact le_trans hrpow (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hsum_nonneg _))
  · intro K
    let E : Finset ℕ := {0}
    let M : ℝ := max K 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    obtain ⟨k, hk⟩ := exists_nat_gt (M ^ p)
    have hk_pow : M ^ p < (2 : ℝ) ^ k := by
      have h1 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      linarith
    have hK_lt : K < ((2 : ℝ) ^ k) ^ (1 / p) := by
      have h1 : (M ^ p) ^ (1 / p) < ((2 : ℝ) ^ k) ^ (1 / p) :=
        Real.rpow_lt_rpow (by positivity) hk_pow (by positivity)
      rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
      exact lt_of_le_of_lt (le_max_left K 1) h1
    let t : ℝ := ((1 / 2 : ℝ) * Real.exp (-((2 : ℝ) ^ (k + 1)))) ^ (1 / p)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
    have hTeval : ∀ n, |T p (Set.indicator (E : Set ℕ) 1) n| = g p n := by
      intro n
      show |Set.indicator (({0} : Finset ℕ) : Set ℕ) 1 0 * g p n| = g p n
      simp [abs_of_nonneg (g_nonneg p n)]
    let A : Set ℕ := {n : ℕ | t < |T p (Set.indicator (E : Set ℕ) 1) n|}
    have hA_sub : A ⊆ Set.Iio (S (k + 1)) := by
      intro n hn
      simp only [A, Set.mem_ofPred_eq, hTeval] at hn
      by_contra hge
      simp only [Set.mem_Iio, not_lt] at hge
      have hblk_ge : k + 1 ≤ blk n := by
        by_contra hlt
        have : S (blk n + 1) ≤ S (k + 1) := S_strictMono.monotone (by omega)
        have := lt_S_blk_succ n
        omega
      have hpow_ge : (2 : ℝ) ^ (k + 1) + 2 ≤ (2 : ℝ) ^ (blk n + 1) := by
        have h1 : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (blk n + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ (Nat.zero_le k))
        have h3 : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) := by ring
        linarith
      have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by
        linarith [Real.add_one_le_exp (2 : ℝ)]
      have hexp_ge : 2 * Real.exp ((2 : ℝ) ^ (k + 1)) ≤ Real.exp ((2 : ℝ) ^ (blk n + 1)) := by
        calc 2 * Real.exp ((2 : ℝ) ^ (k + 1))
            ≤ Real.exp 2 * Real.exp ((2 : ℝ) ^ (k + 1)) :=
              mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos _).le
          _ = Real.exp ((2 : ℝ) ^ (k + 1) + 2) := by rw [← Real.exp_add, add_comm]
          _ ≤ Real.exp ((2 : ℝ) ^ (blk n + 1)) := Real.exp_le_exp.mpr hpow_ge
      have hh_le : h n ≤ (1 / 2 : ℝ) * Real.exp (-((2 : ℝ) ^ (k + 1))) := by
        unfold h
        rw [Real.exp_neg, Real.exp_neg]
        have hpos2 : 0 < 2 * Real.exp ((2 : ℝ) ^ (k + 1)) := by positivity
        calc (Real.exp ((2 : ℝ) ^ (blk n + 1)))⁻¹
            ≤ (2 * Real.exp ((2 : ℝ) ^ (k + 1)))⁻¹ := inv_anti₀ hpos2 hexp_ge
          _ = (1 / 2 : ℝ) * (Real.exp ((2 : ℝ) ^ (k + 1)))⁻¹ := by ring
      have hg_le : g p n ≤ t :=
        Real.rpow_le_rpow (h_pos n).le hh_le (by positivity)
      linarith
    have hA_fin : A.Finite := (Set.finite_lt_nat (S (k + 1))).subset hA_sub
    have hIco_sub : ((Finset.Ico (S k) (S (k + 1)) : Finset ℕ) : Set ℕ) ⊆ A := by
      intro n hn
      simp only [Finset.coe_Ico, Set.mem_Ico] at hn
      simp only [A, Set.mem_ofPred_eq, hTeval]
      have hb : blk n = k := blk_eq_of_mem hn.1 hn.2
      have hlt : (1 / 2 : ℝ) * Real.exp (-((2 : ℝ) ^ (k + 1))) < h n := by
        unfold h
        rw [hb]
        linarith [Real.exp_pos (-((2 : ℝ) ^ (k + 1)))]
      exact Real.rpow_lt_rpow (by positivity) hlt (by positivity)
    have hm_le_ncard : m k ≤ A.ncard := by
      have hcard : (Finset.Ico (S k) (S (k + 1))).card = m k := by
        rw [Nat.card_Ico, S, Nat.add_sub_cancel_left]
      rw [← hcard, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hIco_sub hA_fin
    have hprod_le :
        (2 : ℝ) ^ k ≤
          ((1 / 2 : ℝ) * Real.exp (-((2 : ℝ) ^ (k + 1)))) * (A.ncard : ℝ) := by
      have h1 : (2 : ℝ) ^ (k + 1) * Real.exp ((2 : ℝ) ^ (k + 1)) ≤ (A.ncard : ℝ) :=
        le_trans (le_m k) (by exact_mod_cast hm_le_ncard)
      have h2 := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (-((2 : ℝ) ^ (k + 1))) by positivity)
      refine le_trans (le_of_eq ?_) h2
      rw [mul_assoc, ← mul_assoc (Real.exp (-((2 : ℝ) ^ (k + 1)))),
          mul_comm (Real.exp (-((2 : ℝ) ^ (k + 1)))), mul_assoc, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, mul_one, pow_succ]
      ring
    refine ⟨E, t, Finset.singleton_nonempty 0, ht_pos, hA_fin, ?_⟩
    have hEcard : (E.card : ℝ) ^ (1 / p) = 1 := by simp [E]
    rw [hEcard, mul_one]
    calc K < ((2 : ℝ) ^ k) ^ (1 / p) := hK_lt
      _ ≤ (((1 / 2 : ℝ) * Real.exp (-((2 : ℝ) ^ (k + 1)))) * (A.ncard : ℝ)) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) hprod_le (by positivity)
      _ = t * (A.ncard : ℝ) ^ (1 / p) :=
        Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
