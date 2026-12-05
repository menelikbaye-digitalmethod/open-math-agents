import OMAStatements.S_mo_408823

open OMA.S_mo_408823

namespace MO408823Proof

/-- Recursive Walsh-Hadamard sign function on indices `< 2 ^ j`. -/
private def walsh : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | j + 1, s, t =>
      let h := walsh j (s / 2) (t / 2)
      if s % 2 = 1 ∧ t % 2 = 1 then -h else h

private lemma abs_walsh (j s t : ℕ) : |walsh j s t| = 1 := by
  induction j generalizing s t with
  | zero => simp [walsh]
  | succ j ih =>
      simp only [walsh]
      split_ifs <;> simp [ih]

private lemma sum_range_two_mul (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 * n), f i =
      ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

private lemma walsh_parseval (j : ℕ) (u : ℕ → ℝ) :
    ∑ s ∈ Finset.range (2 ^ j), (∑ t ∈ Finset.range (2 ^ j), walsh j s t * u t) ^ 2 =
      (2 ^ j : ℝ) * ∑ t ∈ Finset.range (2 ^ j), (u t) ^ 2 := by
  induction j generalizing u with
  | zero => simp [walsh]
  | succ j ih =>
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      rw [hpow, sum_range_two_mul]
      have heven : ∀ s : ℕ,
          ∑ t ∈ Finset.range (2 * 2 ^ j), walsh (j + 1) (2 * s) t * u t =
            (∑ t ∈ Finset.range (2 ^ j), walsh j s t * u (2 * t)) +
            (∑ t ∈ Finset.range (2 ^ j), walsh j s t * u (2 * t + 1)) := by
        intro s
        rw [sum_range_two_mul, Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun t _ => ?_
        · simp [walsh, Nat.mul_div_right _ (by decide : 0 < 2)]
        · have hdiv : (2 * t + 1) / 2 = t := by omega
          simp [walsh, hdiv, Nat.mul_div_right _ (by decide : 0 < 2)]
      have hodd : ∀ s : ℕ,
          ∑ t ∈ Finset.range (2 * 2 ^ j), walsh (j + 1) (2 * s + 1) t * u t =
            (∑ t ∈ Finset.range (2 ^ j), walsh j s t * u (2 * t)) -
            (∑ t ∈ Finset.range (2 ^ j), walsh j s t * u (2 * t + 1)) := by
        intro s
        rw [sum_range_two_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun t _ => ?_
        · have hdiv : (2 * s + 1) / 2 = s := by omega
          simp [walsh, hdiv, Nat.mul_div_right _ (by decide : 0 < 2)]
        · have hdiv1 : (2 * s + 1) / 2 = s := by omega
          have hdiv2 : (2 * t + 1) / 2 = t := by omega
          have hm1 : (2 * s + 1) % 2 = 1 := by omega
          have hm2 : (2 * t + 1) % 2 = 1 := by omega
          simp [walsh, hdiv1, hdiv2, hm1, hm2]
      have hstep :
          ∑ s ∈ Finset.range (2 ^ j),
            ((∑ t ∈ Finset.range (2 * 2 ^ j), walsh (j + 1) (2 * s) t * u t) ^ 2 +
             (∑ t ∈ Finset.range (2 * 2 ^ j), walsh (j + 1) (2 * s + 1) t * u t) ^ 2) =
          2 * (∑ s ∈ Finset.range (2 ^ j),
                (∑ t ∈ Finset.range (2 ^ j), walsh j s t * u (2 * t)) ^ 2) +
          2 * (∑ s ∈ Finset.range (2 ^ j),
                (∑ t ∈ Finset.range (2 ^ j), walsh j s t * u (2 * t + 1)) ^ 2) := by
        rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [heven s, hodd s]
        ring
      rw [hstep, ih (fun t => u (2 * t)), ih (fun t => u (2 * t + 1))]
      rw [sum_range_two_mul, Finset.sum_add_distrib]
      ring

private lemma walsh_l1_bound (j : ℕ) (u : ℕ → ℝ) :
    ∑ s ∈ Finset.range (2 ^ j), |∑ t ∈ Finset.range (2 ^ j), walsh j s t * u t| ≤
      (2 ^ j : ℝ) * ∑ t ∈ Finset.range (2 ^ j), |u t| := by
  calc
    ∑ s ∈ Finset.range (2 ^ j), |∑ t ∈ Finset.range (2 ^ j), walsh j s t * u t|
        ≤ ∑ _s ∈ Finset.range (2 ^ j), ∑ t ∈ Finset.range (2 ^ j), |u t| := by
          refine Finset.sum_le_sum fun s _ => ?_
          calc
            |∑ t ∈ Finset.range (2 ^ j), walsh j s t * u t|
                ≤ ∑ t ∈ Finset.range (2 ^ j), |walsh j s t * u t| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ t ∈ Finset.range (2 ^ j), |u t| := by
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [abs_mul, abs_walsh, one_mul]
    _ = (2 ^ j : ℝ) * ∑ t ∈ Finset.range (2 ^ j), |u t| := by
          simp [Finset.sum_const]

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s,
        ∑ j ∈ s, (f i - f j) ^ 2 =
          (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i = 2 * ∑ i ∈ s, f i := (Finset.mul_sum _ _ _).symm
    rw [h2]
    ring
  linarith

private lemma walsh_l2_bound (j : ℕ) (u : ℕ → ℝ) :
    ∑ s ∈ Finset.range (2 ^ j), |∑ t ∈ Finset.range (2 ^ j), walsh j s t * u t| ≤
      (2 ^ j : ℝ) * Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (u t) ^ 2) := by
  have hcs :
      (∑ s ∈ Finset.range (2 ^ j), |∑ t ∈ Finset.range (2 ^ j), walsh j s t * u t|) ^ 2 ≤
        (Finset.range (2 ^ j)).card *
          ∑ s ∈ Finset.range (2 ^ j), |∑ t ∈ Finset.range (2 ^ j), walsh j s t * u t| ^ 2 :=
    sq_sum_le_card_mul_sum_sq' _ _
  have hsq :
      (∑ s ∈ Finset.range (2 ^ j), |∑ t ∈ Finset.range (2 ^ j), walsh j s t * u t|) ^ 2 ≤
        ((2 ^ j : ℝ) * Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (u t) ^ 2)) ^ 2 := by
    have hnonneg : 0 ≤ ∑ t ∈ Finset.range (2 ^ j), (u t) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      (∑ s ∈ Finset.range (2 ^ j), |∑ t ∈ Finset.range (2 ^ j), walsh j s t * u t|) ^ 2
          ≤ (2 ^ j : ℝ) *
              ∑ s ∈ Finset.range (2 ^ j), (∑ t ∈ Finset.range (2 ^ j), walsh j s t * u t) ^ 2 := by
            simpa [sq_abs] using hcs
      _ = (2 ^ j : ℝ) * ((2 ^ j : ℝ) * ∑ t ∈ Finset.range (2 ^ j), (u t) ^ 2) := by
            rw [walsh_parseval]
      _ = ((2 ^ j : ℝ) * Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (u t) ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hnonneg]
            ring
  have h0 : 0 ≤ (2 ^ j : ℝ) * Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (u t) ^ 2) := by
    positivity
  nlinarith [sq_nonneg ((2 ^ j : ℝ) * Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (u t) ^ 2) -
    ∑ s ∈ Finset.range (2 ^ j), |∑ t ∈ Finset.range (2 ^ j), walsh j s t * u t|)]

private lemma sum_range_mul_blocks (a b : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range a, ∑ t ∈ Finset.range b, f (r * b + t) =
      ∑ i ∈ Finset.range (a * b), f i := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

private lemma r_two_inv_cube_lt : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 4 / 5 := by
  have h1 : ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpos : 0 ≤ (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  by_contra hlt
  push Not at hlt
  have h3 : (4 / 5 : ℝ) ^ (3 : ℕ) < ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hlt (by norm_num) (by decide)
  rw [h1] at h3
  norm_num at h3

private lemma geom_sum_two_inv_cube (n : ℕ) :
    ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ k ≤ 5 := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hr0 : 0 ≤ r := by positivity
  have hrle : r ≤ 4 / 5 := r_two_inv_cube_lt
  have h1r : (1 / 5 : ℝ) ≤ 1 - r := by linarith
  have hmul : (∑ k ∈ Finset.range n, r ^ k) * (1 - r) = 1 - r ^ n := by
    have := geom_sum_mul r n
    linarith
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  have hle1 : (∑ k ∈ Finset.range n, r ^ k) * (1 - r) ≤ 1 := by linarith
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range n, r ^ k := Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _
  nlinarith

/-- Dyadic Walsh-Hadamard block vector supported on `[r * 2^j, (r + 1) * 2^j)` inside `[0, 2^m)`. -/
private noncomputable def blockVec (j r s i : ℕ) : ℝ :=
  if r * 2 ^ j ≤ i ∧ i < (r + 1) * 2 ^ j then
    (2 : ℝ) ^ (-(2 * (j : ℝ) / 3)) * walsh j s (i - r * 2 ^ j)
  else 0

private lemma blockVec_dot (m j r s : ℕ) (hj : j ≤ m) (hr : r < 2 ^ (m - j)) (y : ℕ → ℝ) :
    ∑ i ∈ Finset.range (2 ^ m), blockVec j r s i * y i =
      (2 : ℝ) ^ (-(2 * (j : ℝ) / 3)) *
        ∑ t ∈ Finset.range (2 ^ j), walsh j s t * y (r * 2 ^ j + t) := by
  have hpow : 2 ^ (m - j) * 2 ^ j = 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [← hpow, ← sum_range_mul_blocks]
  have houter :
      ∑ r' ∈ Finset.range (2 ^ (m - j)),
        ∑ t ∈ Finset.range (2 ^ j), blockVec j r s (r' * 2 ^ j + t) * y (r' * 2 ^ j + t) =
      ∑ t ∈ Finset.range (2 ^ j), blockVec j r s (r * 2 ^ j + t) * y (r * 2 ^ j + t) := by
    rw [Finset.sum_eq_single r]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht' : t < 2 ^ j := Finset.mem_range.mp ht
      have hnot : ¬ (r * 2 ^ j ≤ r' * 2 ^ j + t ∧ r' * 2 ^ j + t < (r + 1) * 2 ^ j) := by
        intro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hr' with hlt | hgt
        · have : (r' + 1) * 2 ^ j ≤ r * 2 ^ j := Nat.mul_le_mul_right _ hlt
          have : r' * 2 ^ j + t < (r' + 1) * 2 ^ j := by rw [Nat.succ_mul]; omega
          omega
        · have : (r + 1) * 2 ^ j ≤ r' * 2 ^ j := Nat.mul_le_mul_right _ hgt
          omega
      simp [blockVec, hnot]
    · intro hnr
      exact absurd (Finset.mem_range.mpr hr) hnr
  rw [houter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < 2 ^ j := Finset.mem_range.mp ht
  have hin : r * 2 ^ j ≤ r * 2 ^ j + t ∧ r * 2 ^ j + t < (r + 1) * 2 ^ j := by
    constructor
    · omega
    · rw [Nat.succ_mul]; omega
  simp [blockVec, hin, mul_assoc]

private lemma blockVec_l32_sum (m j r s : ℕ) (hj : j ≤ m) (hr : r < 2 ^ (m - j)) :
    ∑ i ∈ Finset.range (2 ^ m), |blockVec j r s i| ^ (3 / 2 : ℝ) = 1 := by
  have hpow : 2 ^ (m - j) * 2 ^ j = 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [← hpow, ← sum_range_mul_blocks]
  have houter :
      ∑ r' ∈ Finset.range (2 ^ (m - j)),
        ∑ t ∈ Finset.range (2 ^ j), |blockVec j r s (r' * 2 ^ j + t)| ^ (3 / 2 : ℝ) =
      ∑ t ∈ Finset.range (2 ^ j), |blockVec j r s (r * 2 ^ j + t)| ^ (3 / 2 : ℝ) := by
    rw [Finset.sum_eq_single r]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht' : t < 2 ^ j := Finset.mem_range.mp ht
      have hnot : ¬ (r * 2 ^ j ≤ r' * 2 ^ j + t ∧ r' * 2 ^ j + t < (r + 1) * 2 ^ j) := by
        intro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hr' with hlt | hgt
        · have : (r' + 1) * 2 ^ j ≤ r * 2 ^ j := Nat.mul_le_mul_right _ hlt
          have : r' * 2 ^ j + t < (r' + 1) * 2 ^ j := by rw [Nat.succ_mul]; omega
          omega
        · have : (r + 1) * 2 ^ j ≤ r' * 2 ^ j := Nat.mul_le_mul_right _ hgt
          omega
      simp [blockVec, hnot]
    · intro hnr
      exact absurd (Finset.mem_range.mpr hr) hnr
  rw [houter]
  have hterm : ∀ t ∈ Finset.range (2 ^ j),
      |blockVec j r s (r * 2 ^ j + t)| ^ (3 / 2 : ℝ) = ((2 : ℝ) ^ j)⁻¹ := by
    intro t ht
    have ht' : t < 2 ^ j := Finset.mem_range.mp ht
    have hin : r * 2 ^ j ≤ r * 2 ^ j + t ∧ r * 2 ^ j + t < (r + 1) * 2 ^ j := by
      constructor
      · omega
      · rw [Nat.succ_mul]; omega
    simp only [blockVec, hin, and_self, ↓reduceIte, abs_mul, abs_walsh, mul_one]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(2 * (j : ℝ) / 3)))]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : -(2 * (j : ℝ) / 3) * (3 / 2 : ℝ) = -(j : ℝ) := by ring
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hne : (2 : ℝ) ^ j ≠ 0 := by positivity
  push_cast
  exact mul_inv_cancel₀ hne

private lemma block_weak_l1_bound (m : ℕ) (y : ℕ → ℝ)
    (hy : ∑ i ∈ Finset.range (2 ^ m), |y i| ^ (3 / 2 : ℝ) = 1) :
    ∑ j ∈ Finset.range (m + 1),
      ∑ r ∈ Finset.range (2 ^ (m - j)),
        ∑ s ∈ Finset.range (2 ^ j),
          |∑ i ∈ Finset.range (2 ^ m), blockVec j r s i * y i|
      ≤ 8 * (2 : ℝ) ^ ((m : ℝ) / 3) * Real.sqrt ((m : ℝ) + 1) := by
  let thresh : ℕ → ℝ := fun j => (2 : ℝ) ^ (-(2 * ((m - j : ℕ) : ℝ) / 3))
  let T1 : ℕ → ℝ := fun j =>
    (2 : ℝ) ^ (-(((m - j : ℕ) : ℝ) / 3)) *
      ∑ i ∈ Finset.range (2 ^ m), if thresh j < |y i| then |y i| else 0
  let T2 : ℕ → ℝ := fun j =>
    Real.sqrt ((2 : ℝ) ^ (((m - j : ℕ) : ℝ) / 3) *
      ∑ i ∈ Finset.range (2 ^ m), if thresh j < |y i| then 0 else (y i) ^ 2)
  have hlevel : ∀ j ∈ Finset.range (m + 1),
      ∑ r ∈ Finset.range (2 ^ (m - j)),
        ∑ s ∈ Finset.range (2 ^ j),
          |∑ i ∈ Finset.range (2 ^ m), blockVec j r s i * y i|
      ≤ (2 : ℝ) ^ ((m : ℝ) / 3) * (T1 j + T2 j) := by
    intro j hjmem
    have hj : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjmem)
    let y1 : ℕ → ℝ := fun i => if thresh j < |y i| then y i else 0
    let y2 : ℕ → ℝ := fun i => if thresh j < |y i| then 0 else y i
    have hy_split : ∀ i, y i = y1 i + y2 i := by
      intro i
      dsimp only [y1, y2]
      split_ifs <;> ring
    have hr_bound : ∀ r ∈ Finset.range (2 ^ (m - j)),
        ∑ s ∈ Finset.range (2 ^ j),
          |∑ i ∈ Finset.range (2 ^ m), blockVec j r s i * y i|
        ≤ (2 : ℝ) ^ ((j : ℝ) / 3) * ∑ t ∈ Finset.range (2 ^ j), |y1 (r * 2 ^ j + t)| +
          (2 : ℝ) ^ ((j : ℝ) / 3) *
            Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2) := by
      intro r hrmem
      have hr : r < 2 ^ (m - j) := Finset.mem_range.mp hrmem
      have hdot : ∀ s,
          |∑ i ∈ Finset.range (2 ^ m), blockVec j r s i * y i| ≤
            (2 : ℝ) ^ (-(2 * (j : ℝ) / 3)) *
              (|∑ t ∈ Finset.range (2 ^ j), walsh j s t * y1 (r * 2 ^ j + t)| +
               |∑ t ∈ Finset.range (2 ^ j), walsh j s t * y2 (r * 2 ^ j + t)|) := by
        intro s
        rw [blockVec_dot m j r s hj hr y, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(2 * (j : ℝ) / 3)))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_eq :
            ∑ t ∈ Finset.range (2 ^ j), walsh j s t * y (r * 2 ^ j + t) =
              (∑ t ∈ Finset.range (2 ^ j), walsh j s t * y1 (r * 2 ^ j + t)) +
              (∑ t ∈ Finset.range (2 ^ j), walsh j s t * y2 (r * 2 ^ j + t)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hy_split, mul_add]
        rw [hsum_eq]
        exact abs_add_le _ _
      have hpow_j : (2 : ℝ) ^ (-(2 * (j : ℝ) / 3)) * (2 ^ j : ℝ) = (2 : ℝ) ^ ((j : ℝ) / 3) := by
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_add two_pos]
        congr 1
        ring
      calc
        ∑ s ∈ Finset.range (2 ^ j),
            |∑ i ∈ Finset.range (2 ^ m), blockVec j r s i * y i|
            ≤ ∑ s ∈ Finset.range (2 ^ j),
                (2 : ℝ) ^ (-(2 * (j : ℝ) / 3)) *
                  (|∑ t ∈ Finset.range (2 ^ j), walsh j s t * y1 (r * 2 ^ j + t)| +
                   |∑ t ∈ Finset.range (2 ^ j), walsh j s t * y2 (r * 2 ^ j + t)|) :=
              Finset.sum_le_sum fun s _ => hdot s
        _ = (2 : ℝ) ^ (-(2 * (j : ℝ) / 3)) *
              ((∑ s ∈ Finset.range (2 ^ j),
                  |∑ t ∈ Finset.range (2 ^ j), walsh j s t * y1 (r * 2 ^ j + t)|) +
               (∑ s ∈ Finset.range (2 ^ j),
                  |∑ t ∈ Finset.range (2 ^ j), walsh j s t * y2 (r * 2 ^ j + t)|)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (2 : ℝ) ^ (-(2 * (j : ℝ) / 3)) *
              ((2 ^ j : ℝ) * ∑ t ∈ Finset.range (2 ^ j), |y1 (r * 2 ^ j + t)| +
               (2 ^ j : ℝ) * Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
              · exact walsh_l1_bound j (fun t => y1 (r * 2 ^ j + t))
              · exact walsh_l2_bound j (fun t => y2 (r * 2 ^ j + t))
        _ = (2 : ℝ) ^ ((j : ℝ) / 3) * ∑ t ∈ Finset.range (2 ^ j), |y1 (r * 2 ^ j + t)| +
            (2 : ℝ) ^ ((j : ℝ) / 3) *
              Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2) := by
              rw [mul_add, ← mul_assoc, ← mul_assoc, hpow_j]
    have hpow_m : 2 ^ (m - j) * 2 ^ j = 2 ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    have hsum1 :
        (2 : ℝ) ^ ((j : ℝ) / 3) *
          ∑ r ∈ Finset.range (2 ^ (m - j)), ∑ t ∈ Finset.range (2 ^ j), |y1 (r * 2 ^ j + t)| =
        (2 : ℝ) ^ ((m : ℝ) / 3) * T1 j := by
      rw [sum_range_mul_blocks (2 ^ (m - j)) (2 ^ j) (fun i => |y1 i|), hpow_m]
      dsimp only [T1]
      rw [← mul_assoc, ← Real.rpow_add two_pos]
      have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hj
      have hexp : (m : ℝ) / 3 + -(((m - j : ℕ) : ℝ) / 3) = (j : ℝ) / 3 := by
        rw [hmj]; ring
      rw [hexp]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [y1]
      split_ifs <;> simp
    have hsum2 :
        (2 : ℝ) ^ ((j : ℝ) / 3) *
          ∑ r ∈ Finset.range (2 ^ (m - j)),
            Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2) ≤
        (2 : ℝ) ^ ((m : ℝ) / 3) * T2 j := by
      have hcs :
          (∑ r ∈ Finset.range (2 ^ (m - j)),
              Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2)) ^ 2 ≤
            (Finset.range (2 ^ (m - j))).card *
              ∑ r ∈ Finset.range (2 ^ (m - j)),
                (Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2)) ^ 2 :=
        sq_sum_le_card_mul_sum_sq' _ _
      have hsq_eq :
          ∑ r ∈ Finset.range (2 ^ (m - j)),
            (Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2)) ^ 2 =
          ∑ i ∈ Finset.range (2 ^ m), if thresh j < |y i| then 0 else (y i) ^ 2 := by
        have h1 :
            ∑ r ∈ Finset.range (2 ^ (m - j)),
              (Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2)) ^ 2 =
            ∑ r ∈ Finset.range (2 ^ (m - j)),
              ∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        rw [h1, sum_range_mul_blocks (2 ^ (m - j)) (2 ^ j) (fun i => (y2 i) ^ 2), hpow_m]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [y2]
        split_ifs <;> simp
      have hsqrt_le :
          ∑ r ∈ Finset.range (2 ^ (m - j)),
            Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2) ≤
          Real.sqrt ((2 ^ (m - j) : ℝ) *
            ∑ i ∈ Finset.range (2 ^ m), if thresh j < |y i| then 0 else (y i) ^ 2) := by
        rw [hsq_eq] at hcs
        have hnonneg :
            0 ≤ (2 ^ (m - j) : ℝ) *
              ∑ i ∈ Finset.range (2 ^ m), if thresh j < |y i| then 0 else (y i) ^ 2 := by
          refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_)
          split_ifs <;> positivity
        have hcs' :
            (∑ r ∈ Finset.range (2 ^ (m - j)),
              Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2)) ^ 2 ≤
            (Real.sqrt ((2 ^ (m - j) : ℝ) *
              ∑ i ∈ Finset.range (2 ^ m), if thresh j < |y i| then 0 else (y i) ^ 2)) ^ 2 := by
          rw [Real.sq_sqrt hnonneg]
          simpa using hcs
        nlinarith [Real.sqrt_nonneg ((2 ^ (m - j) : ℝ) *
          ∑ i ∈ Finset.range (2 ^ m), if thresh j < |y i| then 0 else (y i) ^ 2),
          sq_nonneg (Real.sqrt ((2 ^ (m - j) : ℝ) *
            ∑ i ∈ Finset.range (2 ^ m), if thresh j < |y i| then 0 else (y i) ^ 2) -
          ∑ r ∈ Finset.range (2 ^ (m - j)),
            Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2))]
      have hcoeff :
          (2 : ℝ) ^ ((j : ℝ) / 3) *
            Real.sqrt ((2 ^ (m - j) : ℝ) *
              ∑ i ∈ Finset.range (2 ^ m), if thresh j < |y i| then 0 else (y i) ^ 2) =
          (2 : ℝ) ^ ((m : ℝ) / 3) * T2 j := by
        dsimp only [T2]
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) (m - j)]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hj
        rw [hmj]
        ring
      calc
        (2 : ℝ) ^ ((j : ℝ) / 3) *
          ∑ r ∈ Finset.range (2 ^ (m - j)),
            Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2)
            ≤ (2 : ℝ) ^ ((j : ℝ) / 3) *
                Real.sqrt ((2 ^ (m - j) : ℝ) *
                  ∑ i ∈ Finset.range (2 ^ m), if thresh j < |y i| then 0 else (y i) ^ 2) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = (2 : ℝ) ^ ((m : ℝ) / 3) * T2 j := hcoeff
    calc
      ∑ r ∈ Finset.range (2 ^ (m - j)),
        ∑ s ∈ Finset.range (2 ^ j),
          |∑ i ∈ Finset.range (2 ^ m), blockVec j r s i * y i|
          ≤ ∑ r ∈ Finset.range (2 ^ (m - j)),
              ((2 : ℝ) ^ ((j : ℝ) / 3) * ∑ t ∈ Finset.range (2 ^ j), |y1 (r * 2 ^ j + t)| +
               (2 : ℝ) ^ ((j : ℝ) / 3) *
                 Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2)) :=
            Finset.sum_le_sum hr_bound
      _ = (2 : ℝ) ^ ((j : ℝ) / 3) *
            ∑ r ∈ Finset.range (2 ^ (m - j)), ∑ t ∈ Finset.range (2 ^ j), |y1 (r * 2 ^ j + t)| +
          (2 : ℝ) ^ ((j : ℝ) / 3) *
            ∑ r ∈ Finset.range (2 ^ (m - j)),
              Real.sqrt (∑ t ∈ Finset.range (2 ^ j), (y2 (r * 2 ^ j + t)) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ ((m : ℝ) / 3) * T1 j + (2 : ℝ) ^ ((m : ℝ) / 3) * T2 j := by
            rw [hsum1]
            exact add_le_add le_rfl hsum2
      _ = (2 : ℝ) ^ ((m : ℝ) / 3) * (T1 j + T2 j) := by ring
  -- Bound ∑ T1 j ≤ 5
  have hT1_sum : ∑ j ∈ Finset.range (m + 1), T1 j ≤ 5 := by
    have hswap :
        ∑ j ∈ Finset.range (m + 1), T1 j =
          ∑ i ∈ Finset.range (2 ^ m),
            |y i| * ∑ j ∈ (Finset.range (m + 1)).filter (fun j => thresh j < |y i|),
              (2 : ℝ) ^ (-(((m - j : ℕ) : ℝ) / 3)) := by
      calc
        ∑ j ∈ Finset.range (m + 1), T1 j
            = ∑ j ∈ Finset.range (m + 1),
                ∑ i ∈ Finset.range (2 ^ m),
                  (2 : ℝ) ^ (-(((m - j : ℕ) : ℝ) / 3)) * (if thresh j < |y i| then |y i| else 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp only [T1]
              rw [Finset.mul_sum]
        _ = ∑ i ∈ Finset.range (2 ^ m),
              ∑ j ∈ Finset.range (m + 1),
                (2 : ℝ) ^ (-(((m - j : ℕ) : ℝ) / 3)) * (if thresh j < |y i| then |y i| else 0) :=
              Finset.sum_comm
        _ = ∑ i ∈ Finset.range (2 ^ m),
              |y i| * ∑ j ∈ (Finset.range (m + 1)).filter (fun j => thresh j < |y i|),
                (2 : ℝ) ^ (-(((m - j : ℕ) : ℝ) / 3)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
    rw [hswap]
    calc
      ∑ i ∈ Finset.range (2 ^ m),
          |y i| * ∑ j ∈ (Finset.range (m + 1)).filter (fun j => thresh j < |y i|),
            (2 : ℝ) ^ (-(((m - j : ℕ) : ℝ) / 3))
          ≤ ∑ i ∈ Finset.range (2 ^ m), 5 * |y i| ^ (3 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            set S := (Finset.range (m + 1)).filter (fun j => thresh j < |y i|)
            by_cases hS : S.Nonempty
            · set j0 := S.max' hS
              have hj0_mem : j0 ∈ S := Finset.max'_mem S hS
              have hj0_le_m : j0 ≤ m :=
                Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1)
              have hj0_lt : thresh j0 < |y i| := (Finset.mem_filter.mp hj0_mem).2
              have hbase : (2 : ℝ) ^ (-(((m - j0 : ℕ) : ℝ) / 3)) ≤ |y i| ^ (1 / 2 : ℝ) := by
                have hsq : ((2 : ℝ) ^ (-(((m - j0 : ℕ) : ℝ) / 3))) ^ (2 : ℕ) = thresh j0 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                  dsimp only [thresh]
                  congr 1; ring
                have hy0 : 0 ≤ |y i| := abs_nonneg _
                have h2 : ((2 : ℝ) ^ (-(((m - j0 : ℕ) : ℝ) / 3))) ^ (2 : ℕ) ≤
                    (|y i| ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
                  rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul hy0]
                  norm_num
                  exact le_of_lt hj0_lt
                nlinarith [Real.rpow_nonneg hy0 (1 / 2 : ℝ),
                  sq_nonneg (|y i| ^ (1 / 2 : ℝ) - (2 : ℝ) ^ (-(((m - j0 : ℕ) : ℝ) / 3)))]
              have hinner :
                  ∑ j ∈ S, (2 : ℝ) ^ (-(((m - j : ℕ) : ℝ) / 3)) ≤
                    (2 : ℝ) ^ (-(((m - j0 : ℕ) : ℝ) / 3)) * 5 := by
                have hfac : ∀ j ∈ S,
                    (2 : ℝ) ^ (-(((m - j : ℕ) : ℝ) / 3)) =
                      (2 : ℝ) ^ (-(((m - j0 : ℕ) : ℝ) / 3)) *
                        ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (j0 - j) := by
                  intro j hjS
                  have hj_le_j0 : j ≤ j0 := Finset.le_max' S j hjS
                  have hsub : m - j = (m - j0) + (j0 - j) := by omega
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                      ← Real.rpow_add two_pos]
                  congr 1
                  rw [hsub, Nat.cast_add]
                  ring
                rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hinj :
                    ∑ j ∈ S, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (j0 - j) ≤
                      ∑ k ∈ Finset.range (j0 + 1), ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ k := by
                  have himg :
                      S.image (fun j => j0 - j) ⊆ Finset.range (j0 + 1) := by
                    intro k hk
                    rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
                    exact Finset.mem_range.mpr (by omega)
                  have heq :
                      ∑ j ∈ S, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (j0 - j) =
                        ∑ k ∈ S.image (fun j => j0 - j), ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ k := by
                    rw [Finset.sum_image]
                    intro a ha b hb hab
                    dsimp only at hab
                    have ha' : a ≤ j0 := Finset.le_max' S a ha
                    have hb' : b ≤ j0 := Finset.le_max' S b hb
                    omega
                  rw [heq]
                  exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
                exact le_trans hinj (geom_sum_two_inv_cube (j0 + 1))
              have hprod : |y i| * |y i| ^ (1 / 2 : ℝ) = |y i| ^ (3 / 2 : ℝ) := by
                by_cases hyz : |y i| = 0
                · simp [hyz]
                · have hpos : 0 < |y i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hyz)
                  calc
                    |y i| * |y i| ^ (1 / 2 : ℝ) = |y i| ^ (1 : ℝ) * |y i| ^ (1 / 2 : ℝ) := by
                      rw [Real.rpow_one]
                    _ = |y i| ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hpos _ _).symm
                    _ = |y i| ^ (3 / 2 : ℝ) := by norm_num
              calc
                |y i| * ∑ j ∈ S, (2 : ℝ) ^ (-(((m - j : ℕ) : ℝ) / 3))
                    ≤ |y i| * ((2 : ℝ) ^ (-(((m - j0 : ℕ) : ℝ) / 3)) * 5) :=
                      mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
                _ ≤ |y i| * (|y i| ^ (1 / 2 : ℝ) * 5) := by
                      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                      linarith
                _ = 5 * (|y i| * |y i| ^ (1 / 2 : ℝ)) := by ring
                _ = 5 * |y i| ^ (3 / 2 : ℝ) := by rw [hprod]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
              simp only [Finset.sum_empty, mul_zero]
              positivity
      _ = 5 * ∑ i ∈ Finset.range (2 ^ m), |y i| ^ (3 / 2 : ℝ) := by rw [← Finset.mul_sum]
      _ = 5 := by rw [hy, mul_one]
  -- Bound ∑ (T2 j)^2 ≤ 5
  have hT2_sq_sum : ∑ j ∈ Finset.range (m + 1), (T2 j) ^ 2 ≤ 5 := by
    have hsq_open :
        ∑ j ∈ Finset.range (m + 1), (T2 j) ^ 2 =
          ∑ j ∈ Finset.range (m + 1),
            (2 : ℝ) ^ (((m - j : ℕ) : ℝ) / 3) *
              ∑ i ∈ Finset.range (2 ^ m), if thresh j < |y i| then 0 else (y i) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [T2]
      refine Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ?_))
      split_ifs <;> positivity
    rw [hsq_open]
    have hswap :
        ∑ j ∈ Finset.range (m + 1),
          (2 : ℝ) ^ (((m - j : ℕ) : ℝ) / 3) *
            (∑ i ∈ Finset.range (2 ^ m), (if thresh j < |y i| then 0 else (y i) ^ 2)) =
        ∑ i ∈ Finset.range (2 ^ m),
          (y i) ^ 2 * ∑ j ∈ (Finset.range (m + 1)).filter (fun j => |y i| ≤ thresh j),
            (2 : ℝ) ^ (((m - j : ℕ) : ℝ) / 3) := by
      calc
        ∑ j ∈ Finset.range (m + 1),
            (2 : ℝ) ^ (((m - j : ℕ) : ℝ) / 3) *
              (∑ i ∈ Finset.range (2 ^ m), (if thresh j < |y i| then 0 else (y i) ^ 2))
            = ∑ j ∈ Finset.range (m + 1),
                ∑ i ∈ Finset.range (2 ^ m),
                  (2 : ℝ) ^ (((m - j : ℕ) : ℝ) / 3) * (if thresh j < |y i| then 0 else (y i) ^ 2) := by
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
        _ = ∑ i ∈ Finset.range (2 ^ m),
              ∑ j ∈ Finset.range (m + 1),
                (2 : ℝ) ^ (((m - j : ℕ) : ℝ) / 3) * (if thresh j < |y i| then 0 else (y i) ^ 2) :=
              Finset.sum_comm
        _ = ∑ i ∈ Finset.range (2 ^ m),
              (y i) ^ 2 * ∑ j ∈ (Finset.range (m + 1)).filter (fun j => |y i| ≤ thresh j),
                (2 : ℝ) ^ (((m - j : ℕ) : ℝ) / 3) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases h : thresh j < |y i|
              · have hnot : ¬ |y i| ≤ thresh j := not_le.mpr h
                simp [h, hnot]
              · have hle : |y i| ≤ thresh j := not_lt.mp h
                simp [h, hle, mul_comm]
    rw [hswap]
    calc
      ∑ i ∈ Finset.range (2 ^ m),
          (y i) ^ 2 * ∑ j ∈ (Finset.range (m + 1)).filter (fun j => |y i| ≤ thresh j),
            (2 : ℝ) ^ (((m - j : ℕ) : ℝ) / 3)
          ≤ ∑ i ∈ Finset.range (2 ^ m), 5 * |y i| ^ (3 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hyz : y i = 0
            · simp [hyz]
            · have hypos : 0 < |y i| := abs_pos.mpr hyz
              set K := (Finset.range (m + 1)).filter (fun j => |y i| ≤ thresh j)
              by_cases hK : K.Nonempty
              · set j0 := K.min' hK
                have hj0_mem : j0 ∈ K := Finset.min'_mem K hK
                have hj0_le_m : j0 ≤ m :=
                  Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj0_mem).1)
                have hj0_ge : |y i| ≤ thresh j0 := (Finset.mem_filter.mp hj0_mem).2
                have hbase :
                    (2 : ℝ) ^ (((m - j0 : ℕ) : ℝ) / 3) ≤ |y i| ^ (-(1 / 2 : ℝ)) := by
                  have hinv :
                      (2 : ℝ) ^ (((m - j0 : ℕ) : ℝ) / 3) =
                        ((2 : ℝ) ^ (-(((m - j0 : ℕ) : ℝ) / 3)))⁻¹ := by
                    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
                  have hsq : ((2 : ℝ) ^ (-(((m - j0 : ℕ) : ℝ) / 3))) ^ (2 : ℕ) = thresh j0 := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                    dsimp only [thresh]
                    congr 1; ring
                  have hsqrt_le : |y i| ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(((m - j0 : ℕ) : ℝ) / 3)) := by
                    have h2 : (|y i| ^ (1 / 2 : ℝ)) ^ (2 : ℕ) ≤
                        ((2 : ℝ) ^ (-(((m - j0 : ℕ) : ℝ) / 3))) ^ (2 : ℕ) := by
                      rw [hsq, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hypos)]
                      norm_num
                      exact hj0_ge
                    nlinarith [Real.rpow_nonneg (le_of_lt hypos) (1 / 2 : ℝ),
                      show (0 : ℝ) ≤ (2 : ℝ) ^ (-(((m - j0 : ℕ) : ℝ) / 3)) by positivity,
                      sq_nonneg ((2 : ℝ) ^ (-(((m - j0 : ℕ) : ℝ) / 3)) - |y i| ^ (1 / 2 : ℝ))]
                  rw [hinv, Real.rpow_neg (le_of_lt hypos)]
                  exact inv_anti₀ (Real.rpow_pos_of_pos hypos _) hsqrt_le
                have hinner :
                    ∑ j ∈ K, (2 : ℝ) ^ (((m - j : ℕ) : ℝ) / 3) ≤
                      (2 : ℝ) ^ (((m - j0 : ℕ) : ℝ) / 3) * 5 := by
                  have hfac : ∀ j ∈ K,
                      (2 : ℝ) ^ (((m - j : ℕ) : ℝ) / 3) =
                        (2 : ℝ) ^ (((m - j0 : ℕ) : ℝ) / 3) *
                          ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (j - j0) := by
                    intro j hjK
                    have hj_le_m : j ≤ m :=
                      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjK).1)
                    have hj0_le_j : j0 ≤ j := Finset.min'_le K j hjK
                    have hsub : m - j0 = (m - j) + (j - j0) := by omega
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                        ← Real.rpow_add two_pos]
                    congr 1
                    rw [hsub, Nat.cast_add]
                    ring
                  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  have hinj :
                      ∑ j ∈ K, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (j - j0) ≤
                        ∑ k ∈ Finset.range (m + 1), ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ k := by
                    have himg : K.image (fun j => j - j0) ⊆ Finset.range (m + 1) := by
                      intro k hk
                      rcases Finset.mem_image.mp hk with ⟨j, hjK, rfl⟩
                      have hj_le_m : j ≤ m :=
                        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjK).1)
                      exact Finset.mem_range.mpr (by omega)
                    have heq :
                        ∑ j ∈ K, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (j - j0) =
                          ∑ k ∈ K.image (fun j => j - j0), ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ k := by
                      rw [Finset.sum_image]
                      intro a ha b hb hab
                      dsimp only at hab
                      have ha' : j0 ≤ a := Finset.min'_le K a ha
                      have hb' : j0 ≤ b := Finset.min'_le K b hb
                      omega
                    rw [heq]
                    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
                  exact le_trans hinj (geom_sum_two_inv_cube (m + 1))
                have hprod : (y i) ^ 2 * |y i| ^ (-(1 / 2 : ℝ)) = |y i| ^ (3 / 2 : ℝ) := by
                  rw [← sq_abs (y i), ← Real.rpow_natCast |y i| 2, ← Real.rpow_add hypos]
                  norm_num
                calc
                  (y i) ^ 2 * ∑ j ∈ K, (2 : ℝ) ^ (((m - j : ℕ) : ℝ) / 3)
                      ≤ (y i) ^ 2 * ((2 : ℝ) ^ (((m - j0 : ℕ) : ℝ) / 3) * 5) :=
                        mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
                  _ ≤ (y i) ^ 2 * (|y i| ^ (-(1 / 2 : ℝ)) * 5) := by
                        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                        linarith
                  _ = 5 * ((y i) ^ 2 * |y i| ^ (-(1 / 2 : ℝ))) := by ring
                  _ = 5 * |y i| ^ (3 / 2 : ℝ) := by rw [hprod]
              · rw [Finset.not_nonempty_iff_eq_empty.mp hK]
                simp only [Finset.sum_empty, mul_zero]
                positivity
      _ = 5 * ∑ i ∈ Finset.range (2 ^ m), |y i| ^ (3 / 2 : ℝ) := by rw [← Finset.mul_sum]
      _ = 5 := by rw [hy, mul_one]
  -- Bound ∑ T2 j ≤ 3 * sqrt(m + 1)
  have hT2_sum : ∑ j ∈ Finset.range (m + 1), T2 j ≤ 3 * Real.sqrt ((m : ℝ) + 1) := by
    have hcs :
        (∑ j ∈ Finset.range (m + 1), T2 j) ^ 2 ≤
          ((Finset.range (m + 1)).card : ℝ) * ∑ j ∈ Finset.range (m + 1), (T2 j) ^ 2 :=
      sq_sum_le_card_mul_sum_sq' _ _
    have hsq :
        (∑ j ∈ Finset.range (m + 1), T2 j) ^ 2 ≤ (3 * Real.sqrt ((m : ℝ) + 1)) ^ 2 := by
      have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      calc
        (∑ j ∈ Finset.range (m + 1), T2 j) ^ 2
            ≤ ((m : ℝ) + 1) * 5 := by
              have hcard : ((Finset.range (m + 1)).card : ℝ) = (m : ℝ) + 1 := by simp
              rw [hcard] at hcs
              exact le_trans hcs (mul_le_mul_of_nonneg_left hT2_sq_sum hm1)
        _ ≤ 9 * ((m : ℝ) + 1) := by linarith
        _ = (3 * Real.sqrt ((m : ℝ) + 1)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hm1]; norm_num
    nlinarith [Real.sqrt_nonneg ((m : ℝ) + 1),
      sq_nonneg (3 * Real.sqrt ((m : ℝ) + 1) - ∑ j ∈ Finset.range (m + 1), T2 j)]
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
  calc
    ∑ j ∈ Finset.range (m + 1),
        ∑ r ∈ Finset.range (2 ^ (m - j)),
          ∑ s ∈ Finset.range (2 ^ j),
            |∑ i ∈ Finset.range (2 ^ m), blockVec j r s i * y i|
        ≤ ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ ((m : ℝ) / 3) * (T1 j + T2 j) :=
          Finset.sum_le_sum hlevel
    _ = (2 : ℝ) ^ ((m : ℝ) / 3) *
          ((∑ j ∈ Finset.range (m + 1), T1 j) + (∑ j ∈ Finset.range (m + 1), T2 j)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (2 : ℝ) ^ ((m : ℝ) / 3) * (5 + 3 * Real.sqrt ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hT1_sum hT2_sum) (by positivity)
    _ ≤ (2 : ℝ) ^ ((m : ℝ) / 3) * (8 * Real.sqrt ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 8 * (2 : ℝ) ^ ((m : ℝ) / 3) * Real.sqrt ((m : ℝ) + 1) := by ring

/-- Index finset for block `m`: triples `(j, r, s)` with `j ≤ m`, `r < 2^(m-j)`, `s < 2^j`. -/
private def blockIndices (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (m + 1)).biUnion fun j =>
    (Finset.range (2 ^ (m - j))).biUnion fun r =>
      (Finset.range (2 ^ j)).image fun s => (j, r, s)

private lemma mem_blockIndices {m j r s : ℕ} :
    (j, r, s) ∈ blockIndices m ↔ j ≤ m ∧ r < 2 ^ (m - j) ∧ s < 2 ^ j := by
  simp only [blockIndices, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', r', hr', s', hs', rfl, rfl, rfl⟩
    exact ⟨Nat.lt_succ_iff.mp hj', hr', hs'⟩
  · rintro ⟨hj, hr, hs⟩
    exact ⟨j, Nat.lt_succ_iff.mpr hj, r, hr, s, hs, rfl, rfl, rfl⟩

private lemma sum_blockIndices (m : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ u ∈ blockIndices m, f u.1 u.2.1 u.2.2 =
      ∑ j ∈ Finset.range (m + 1),
        ∑ r ∈ Finset.range (2 ^ (m - j)),
          ∑ s ∈ Finset.range (2 ^ j), f j r s := by
  unfold blockIndices
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_image]
      intro a _ b _ h
      exact (Prod.mk.inj (Prod.mk.inj h).2).2
    · intro r1 _ r2 _ hr
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨s1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨s2, _, h⟩
      exact hr (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  · intro j1 _ j2 _ hj
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_biUnion.mp hx1 with ⟨r1, _, hx1'⟩
    rcases Finset.mem_image.mp hx1' with ⟨s1, _, rfl⟩
    rcases Finset.mem_biUnion.mp hx2 with ⟨r2, _, hx2'⟩
    rcases Finset.mem_image.mp hx2' with ⟨s2, _, h⟩
    exact hj (Prod.mk.inj h).1.symm

private lemma card_blockIndices (m : ℕ) :
    (blockIndices m).card = (m + 1) * 2 ^ m := by
  have hsum : ((blockIndices m).card : ℝ) = ((m + 1) * 2 ^ m : ℕ) := by
    have h1 : ((blockIndices m).card : ℝ) = ∑ _u ∈ blockIndices m, (1 : ℝ) := by simp
    rw [h1, sum_blockIndices m (fun _ _ _ => (1 : ℝ))]
    have hinner : ∀ j ∈ Finset.range (m + 1),
        ∑ _r ∈ Finset.range (2 ^ (m - j)), ∑ _s ∈ Finset.range (2 ^ j), (1 : ℝ) = (2 ^ m : ℝ) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      norm_cast
      rw [← pow_add, Nat.sub_add_cancel hjm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  exact_mod_cast hsum

private lemma block_l3_subset_bound (m : ℕ) (F : Finset (ℕ × ℕ × ℕ)) (hF : F ⊆ blockIndices m) :
    ∑ i ∈ Finset.range (2 ^ m),
        |∑ u ∈ F, blockVec u.1 u.2.1 u.2.2 i| ^ (3 : ℕ)
      ≤ 512 * (2 : ℝ) ^ m * ((m : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  let w : ℕ → ℝ := fun i => ∑ u ∈ F, blockVec u.1 u.2.1 u.2.2 i
  set S : ℝ := ∑ i ∈ Finset.range (2 ^ m), |w i| ^ (3 : ℕ)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  by_cases hSz : S = 0
  · rw [hSz]; positivity
  have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSz)
  set M : ℝ := S ^ (1 / 3 : ℝ)
  have hMpos : 0 < M := Real.rpow_pos_of_pos hSpos _
  have hM3 : M ^ (3 : ℕ) = S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS0]
    norm_num
  let y : ℕ → ℝ := fun i => (w i * |w i|) / M ^ (2 : ℕ)
  have hy_norm : ∑ i ∈ Finset.range (2 ^ m), |y i| ^ (3 / 2 : ℝ) = 1 := by
    have hterm : ∀ i, |y i| ^ (3 / 2 : ℝ) = |w i| ^ (3 : ℕ) / S := by
      intro i
      dsimp only [y]
      rw [abs_div, abs_mul, abs_abs, abs_of_pos (pow_pos hMpos 2)]
      rw [Real.div_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_of_lt (pow_pos hMpos 2))]
      have hnum : (|w i| * |w i|) ^ (3 / 2 : ℝ) = |w i| ^ (3 : ℕ) := by
        rw [← sq, ← Real.rpow_natCast |w i| 2, ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      have hden : (M ^ (2 : ℕ)) ^ (3 / 2 : ℝ) = S := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul (le_of_lt hMpos)]
        norm_num
        exact hM3
      rw [hnum, hden]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hSz
  have hdot_M : ∑ i ∈ Finset.range (2 ^ m), w i * y i = M := by
    have hterm : ∀ i, w i * y i = |w i| ^ (3 : ℕ) / M ^ (2 : ℕ) := by
      intro i
      dsimp only [y]
      have hsq : w i * w i = |w i| ^ (2 : ℕ) := by rw [← sq, sq_abs]
      calc
        w i * (w i * |w i| / M ^ (2 : ℕ)) = (w i * w i) * |w i| / M ^ (2 : ℕ) := by ring
        _ = |w i| ^ (2 : ℕ) * |w i| / M ^ (2 : ℕ) := by rw [hsq]
        _ = |w i| ^ (3 : ℕ) / M ^ (2 : ℕ) := by ring
    simp_rw [hterm, ← Finset.sum_div]
    change S / M ^ (2 : ℕ) = M
    have : S = M * M ^ (2 : ℕ) := by rw [← hM3]; ring
    rw [this, mul_div_cancel_right₀ _ (ne_of_gt (pow_pos hMpos 2))]
  have hM_le : M ≤ 8 * (2 : ℝ) ^ ((m : ℝ) / 3) * Real.sqrt ((m : ℝ) + 1) := by
    calc
      M = ∑ i ∈ Finset.range (2 ^ m), w i * y i := hdot_M.symm
      _ = ∑ u ∈ F, ∑ i ∈ Finset.range (2 ^ m), blockVec u.1 u.2.1 u.2.2 i * y i := by
            simp_rw [w, Finset.sum_mul]
            exact Finset.sum_comm
      _ ≤ ∑ u ∈ F, |∑ i ∈ Finset.range (2 ^ m), blockVec u.1 u.2.1 u.2.2 i * y i| :=
            Finset.sum_le_sum fun u _ => le_abs_self _
      _ ≤ ∑ u ∈ blockIndices m,
            |∑ i ∈ Finset.range (2 ^ m), blockVec u.1 u.2.1 u.2.2 i * y i| :=
            Finset.sum_le_sum_of_subset_of_nonneg hF fun _ _ _ => abs_nonneg _
      _ = ∑ j ∈ Finset.range (m + 1),
            ∑ r ∈ Finset.range (2 ^ (m - j)),
              ∑ s ∈ Finset.range (2 ^ j),
                |∑ i ∈ Finset.range (2 ^ m), blockVec j r s i * y i| :=
            sum_blockIndices m (fun j r s => |∑ i ∈ Finset.range (2 ^ m), blockVec j r s i * y i|)
      _ ≤ 8 * (2 : ℝ) ^ ((m : ℝ) / 3) * Real.sqrt ((m : ℝ) + 1) :=
            block_weak_l1_bound m y hy_norm
  have hcube :
      M ^ (3 : ℕ) ≤ (8 * (2 : ℝ) ^ ((m : ℝ) / 3) * Real.sqrt ((m : ℝ) + 1)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (le_of_lt hMpos) hM_le 3
  rw [hM3] at hcube
  have hrhs :
      (8 * (2 : ℝ) ^ ((m : ℝ) / 3) * Real.sqrt ((m : ℝ) + 1)) ^ (3 : ℕ) =
        512 * (2 : ℝ) ^ m * ((m : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    rw [mul_pow, mul_pow]
    have h1 : (8 : ℝ) ^ (3 : ℕ) = 512 := by norm_num
    have h2 : ((2 : ℝ) ^ ((m : ℝ) / 3)) ^ (3 : ℕ) = (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have : ((m : ℝ) / 3) * (3 : ℕ) = (m : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    have h3 : (Real.sqrt ((m : ℝ) + 1)) ^ (3 : ℕ) = ((m : ℝ) + 1) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h1, h2, h3]
  rwa [hrhs] at hcube

/-- Block sizes and offsets in `ℕ`. -/
private def mSeq (k : ℕ) : ℕ := 4 ^ k
private def blockLen (k : ℕ) : ℕ := 2 ^ mSeq k
private def offset (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, blockLen i

private lemma blockLen_pos (k : ℕ) : 0 < blockLen k := pow_pos (by decide) _

private lemma offset_succ (k : ℕ) : offset (k + 1) = offset k + blockLen k :=
  Finset.sum_range_succ _ _

private lemma offset_strictMono : StrictMono offset :=
  strictMono_nat_of_lt_succ fun k => by
    rw [offset_succ]
    exact Nat.lt_add_of_pos_right (blockLen_pos k)

private lemma offset_ge (k : ℕ) : k ≤ offset k := by
  induction k with
  | zero => simp [offset]
  | succ k ih =>
      rw [offset_succ]
      have := blockLen_pos k
      omega

private lemma block_disjoint {k₁ k₂ n : ℕ}
    (h1 : offset k₁ ≤ n ∧ n < offset (k₁ + 1))
    (h2 : offset k₂ ≤ n ∧ n < offset (k₂ + 1)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : offset (k₁ + 1) ≤ offset k₂ := offset_strictMono.monotone (Nat.succ_le_of_lt hlt)
    omega
  · have : offset (k₂ + 1) ≤ offset k₁ := offset_strictMono.monotone (Nat.succ_le_of_lt hgt)
    omega

private lemma exists_unique_block (n : ℕ) :
    ∃ k : ℕ, offset k ≤ n ∧ n < offset (k + 1) := by
  have hex : ∃ k : ℕ, n < offset (k + 1) :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (offset_ge (n + 1))⟩
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hk : Nat.find hex with
  | zero => simp [offset]
  | succ k' =>
      have hnot := Nat.find_min hex (m := k') (by omega)
      omega

private noncomputable def blockOf (n : ℕ) : ℕ :=
  Classical.choose (exists_unique_block n)

private lemma blockOf_spec (n : ℕ) :
    offset (blockOf n) ≤ n ∧ n < offset (blockOf n + 1) :=
  Classical.choose_spec (exists_unique_block n)

private lemma blockOf_eq {k n : ℕ} (h : offset k ≤ n ∧ n < offset (k + 1)) :
    blockOf n = k :=
  block_disjoint (blockOf_spec n) h

private noncomputable def cSeq (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(2 * (((k + mSeq k : ℕ) : ℝ)) / 3))

private noncomputable def lamSeq (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((((k + mSeq k : ℕ) : ℝ)) / 3)) / Real.sqrt ((mSeq k : ℝ) + 1)

private lemma cSeq_pos (k : ℕ) : 0 < cSeq k := by unfold cSeq; positivity
private lemma lamSeq_pos (k : ℕ) : 0 < lamSeq k := by unfold lamSeq; positivity

private lemma cSeq_rpow_32 (k : ℕ) :
    (cSeq k) ^ (3 / 2 : ℝ) = ((1 / 2 : ℝ) ^ k) / (blockLen k : ℝ) := by
  unfold cSeq blockLen
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : -(2 * ((k + mSeq k : ℕ) : ℝ) / 3) * (3 / 2 : ℝ) = -(k : ℝ) + -(mSeq k : ℝ) := by
    push_cast; ring
  rw [hexp, Real.rpow_add two_pos, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Real.rpow_natCast]
  rw [div_eq_mul_inv, one_div, inv_pow]
  push_cast
  rfl

private lemma lamSeq_cube (k : ℕ) :
    (lamSeq k) ^ (3 : ℕ) * (blockLen k : ℝ) * ((mSeq k : ℝ) + 1) ^ (3 / 2 : ℝ) =
      (1 / 2 : ℝ) ^ k := by
  unfold lamSeq blockLen
  rw [div_pow]
  have h1 : ((2 : ℝ) ^ (-(((k + mSeq k : ℕ) : ℝ) / 3))) ^ (3 : ℕ) =
      (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ mSeq k)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : -(((k + mSeq k : ℕ) : ℝ) / 3) * (3 : ℕ) = -(k : ℝ) + -(mSeq k : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_add two_pos, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Real.rpow_natCast,
        one_div, inv_pow]
  have h2 : (Real.sqrt ((mSeq k : ℝ) + 1)) ^ (3 : ℕ) = ((mSeq k : ℝ) + 1) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [h1, h2]
  have hne1 : ((2 : ℝ) ^ mSeq k) ≠ 0 := by positivity
  have hne2 : (((mSeq k : ℝ) + 1) ^ (3 / 2 : ℝ)) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma cSeq_mul_lamSeq_block (k : ℕ) :
    1 ≤ cSeq k * lamSeq k * (((mSeq k + 1) * blockLen k : ℕ) : ℝ) := by
  unfold cSeq lamSeq blockLen
  have hprod :
      (2 : ℝ) ^ (-(2 * ((k + mSeq k : ℕ) : ℝ) / 3)) *
        (2 : ℝ) ^ (-(((k + mSeq k : ℕ) : ℝ) / 3)) =
      (1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ mSeq k)⁻¹ := by
    rw [← Real.rpow_add two_pos]
    have hexp :
        -(2 * ((k + mSeq k : ℕ) : ℝ) / 3) + -(((k + mSeq k : ℕ) : ℝ) / 3) =
          -(k : ℝ) + -(mSeq k : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_add two_pos, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, Real.rpow_natCast,
        one_div, inv_pow]
  have hsqrt_sq : (mSeq k : ℝ) + 1 = Real.sqrt ((mSeq k : ℝ) + 1) * Real.sqrt ((mSeq k : ℝ) + 1) :=
    (Real.mul_self_sqrt (by positivity)).symm
  have hne1 : (2 : ℝ) ^ mSeq k ≠ 0 := by positivity
  have hne2 : Real.sqrt ((mSeq k : ℝ) + 1) ≠ 0 := by positivity
  have hsimp :
      (2 : ℝ) ^ (-(2 * ((k + mSeq k : ℕ) : ℝ) / 3)) *
        ((2 : ℝ) ^ (-(((k + mSeq k : ℕ) : ℝ) / 3)) / Real.sqrt ((mSeq k : ℝ) + 1)) *
        (((mSeq k + 1) * 2 ^ mSeq k : ℕ) : ℝ) =
      (1 / 2 : ℝ) ^ k * Real.sqrt ((mSeq k : ℝ) + 1) := by
    have hcast : (((mSeq k + 1) * 2 ^ mSeq k : ℕ) : ℝ) = ((mSeq k : ℝ) + 1) * (2 : ℝ) ^ mSeq k := by
      push_cast; ring
    rw [hcast]
    calc
      (2 : ℝ) ^ (-(2 * ((k + mSeq k : ℕ) : ℝ) / 3)) *
          ((2 : ℝ) ^ (-(((k + mSeq k : ℕ) : ℝ) / 3)) / Real.sqrt ((mSeq k : ℝ) + 1)) *
          (((mSeq k : ℝ) + 1) * (2 : ℝ) ^ mSeq k)
          = ((2 : ℝ) ^ (-(2 * ((k + mSeq k : ℕ) : ℝ) / 3)) *
              (2 : ℝ) ^ (-(((k + mSeq k : ℕ) : ℝ) / 3))) *
            (2 : ℝ) ^ mSeq k * (((mSeq k : ℝ) + 1) / Real.sqrt ((mSeq k : ℝ) + 1)) := by ring
      _ = ((1 / 2 : ℝ) ^ k * ((2 : ℝ) ^ mSeq k)⁻¹) * (2 : ℝ) ^ mSeq k *
            (Real.sqrt ((mSeq k : ℝ) + 1) * Real.sqrt ((mSeq k : ℝ) + 1) /
              Real.sqrt ((mSeq k : ℝ) + 1)) := by rw [hprod, ← hsqrt_sq]
      _ = (1 / 2 : ℝ) ^ k * Real.sqrt ((mSeq k : ℝ) + 1) := by
            rw [mul_assoc ((1 / 2 : ℝ) ^ k), inv_mul_cancel₀ hne1, mul_one,
                mul_div_cancel_right₀ _ hne2]
  rw [hsimp]
  have h4k : (2 : ℝ) ^ k ≤ Real.sqrt ((mSeq k : ℝ) + 1) := by
    unfold mSeq
    have hsq : ((2 : ℝ) ^ k) ^ (2 : ℕ) ≤ (4 ^ k : ℕ) + (1 : ℝ) := by
      have : ((2 : ℝ) ^ k) ^ (2 : ℕ) = ((4 ^ k : ℕ) : ℝ) := by
        rw [← pow_mul, mul_comm k 2, pow_mul]
        norm_num
      linarith
    have h2 : (2 : ℝ) ^ k = Real.sqrt (((2 : ℝ) ^ k) ^ (2 : ℕ)) :=
      (Real.sqrt_sq (by positivity)).symm
    rw [h2]
    exact Real.sqrt_le_sqrt hsq
  have h1 : (1 : ℝ) = (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
  calc
    (1 : ℝ) = (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k := h1
    _ ≤ (1 / 2 : ℝ) ^ k * Real.sqrt ((mSeq k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h4k (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)

private noncomputable def p0 : ENNReal := ENNReal.ofReal 3
private noncomputable def q0 : ENNReal := ENNReal.ofReal (3 / 2)

private lemma p0_toReal : p0.toReal = 3 := ENNReal.toReal_ofReal (by norm_num)
private lemma q0_toReal : q0.toReal = 3 / 2 := ENNReal.toReal_ofReal (by norm_num)

private lemma p0_ge_one : 1 ≤ p0 := by
  rw [p0, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private lemma q0_ge_one : 1 ≤ q0 := by
  rw [q0, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private noncomputable def zFun (n : ℕ) : ℝ := cSeq (blockOf n)

private lemma zFun_memℓp : Memℓp zFun q0 := by
  rw [memℓp_gen_iff (by rw [q0_toReal]; norm_num)]
  rw [q0_toReal]
  refine summable_of_sum_le (fun _ => by positivity) (c := 2) fun s => ?_
  let K := (s.sup blockOf) + 1
  have hs_sub : s ⊆ Finset.range (offset K) := by
    intro n hn
    have hbk : blockOf n < K := Nat.lt_succ_of_le (Finset.le_sup (f := blockOf) hn)
    have hnlt : n < offset (blockOf n + 1) := (blockOf_spec n).2
    have hle : offset (blockOf n + 1) ≤ offset K := offset_strictMono.monotone hbk
    exact Finset.mem_range.mpr (lt_of_lt_of_le hnlt hle)
  have hpart : ∀ M : ℕ,
      ∑ n ∈ Finset.range (offset M), ‖zFun n‖ ^ (3 / 2 : ℝ) =
        ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k := by
    intro M
    induction M with
    | zero => simp [offset]
    | succ M ih =>
        rw [offset_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
        congr 1
        have hterm : ∀ i ∈ Finset.range (blockLen M),
            ‖zFun (offset M + i)‖ ^ (3 / 2 : ℝ) = ((1 / 2 : ℝ) ^ M) / (blockLen M : ℝ) := by
          intro i hi
          have hi' : i < blockLen M := Finset.mem_range.mp hi
          have hin : offset M ≤ offset M + i ∧ offset M + i < offset (M + 1) := by
            rw [offset_succ]; omega
          rw [zFun, blockOf_eq hin, Real.norm_eq_abs, abs_of_pos (cSeq_pos M), cSeq_rpow_32]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (by exact_mod_cast (ne_of_gt (blockLen_pos M)))
  calc
    ∑ n ∈ s, ‖zFun n‖ ^ (3 / 2 : ℝ)
        ≤ ∑ n ∈ Finset.range (offset K), ‖zFun n‖ ^ (3 / 2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => by positivity
    _ = ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := hpart K
    _ ≤ 2 := by
          have h := geom_sum_mul (1 / 2 : ℝ) K
          have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
          linarith

private noncomputable def zElem : lp (fun _ : ℕ => ℝ) q0 := ⟨zFun, zFun_memℓp⟩

private abbrev Idx := Σ k : ℕ, { u : ℕ × ℕ × ℕ // u ∈ blockIndices (mSeq k) }

private noncomputable def xFun (idx : Idx) (n : ℕ) : ℝ :=
  let k := idx.1
  let u := idx.2.1
  if offset k ≤ n ∧ n < offset (k + 1) then
    lamSeq k * blockVec u.1 u.2.1 u.2.2 (n - offset k)
  else 0

private lemma xFun_memℓp (idx : Idx) : Memℓp (xFun idx) p0 := by
  rw [memℓp_gen_iff (by rw [p0_toReal]; norm_num)]
  refine summable_of_ne_finset_zero (s := Finset.range (offset (idx.1 + 1))) fun n hn => ?_
  have hge : offset (idx.1 + 1) ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
  have hnot : ¬ (offset idx.1 ≤ n ∧ n < offset (idx.1 + 1)) := by omega
  simp [xFun, hnot, p0_toReal]

private noncomputable def xElem (idx : Idx) : lp (fun _ : ℕ => ℝ) p0 :=
  ⟨xFun idx, xFun_memℓp idx⟩

private lemma xElem_sum_norm_cube_bound (F : Finset Idx) (K : ℕ)
    (hFK : ∀ p ∈ F, K ≤ p.1) :
    letI : Fact (1 ≤ p0) := ⟨p0_ge_one⟩
    ‖∑ p ∈ F, xElem p‖ ^ (3 : ℕ) ≤ 1024 * (1 / 2 : ℝ) ^ K := by
  have : Fact (1 ≤ p0) := ⟨p0_ge_one⟩
  set Svec : lp (fun _ : ℕ => ℝ) p0 := ∑ p ∈ F, xElem p
  have hnorm_cube : ‖Svec‖ ^ (3 : ℕ) = ∑' n : ℕ, |Svec n| ^ (3 : ℕ) := by
    rw [lp.norm_eq_tsum_rpow (by rw [p0_toReal]; norm_num), p0_toReal]
    have hnonneg : 0 ≤ ∑' n : ℕ, ‖Svec n‖ ^ (3 : ℝ) :=
      tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
    norm_num
  rw [hnorm_cube]
  set M := (F.sup Sigma.fst) + 1
  have hsupp : ∀ n ∉ Finset.range (offset M), |Svec n| ^ (3 : ℕ) = 0 := by
    intro n hn
    have hge : offset M ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
    have hval : Svec n = 0 := by
      simp only [Svec, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpM : p.1 + 1 ≤ M := Nat.succ_le_of_lt (Nat.lt_succ_of_le (Finset.le_sup hp))
      have hle : offset (p.1 + 1) ≤ offset M := offset_strictMono.monotone hpM
      have hnot : ¬ (offset p.1 ≤ n ∧ n < offset (p.1 + 1)) := by omega
      simp [xElem, xFun, hnot]
    simp [hval]
  rw [tsum_eq_sum hsupp]
  -- Break sum over range (offset M) into blocks k < M
  have hblocks :
      ∑ n ∈ Finset.range (offset M), |Svec n| ^ (3 : ℕ) =
        ∑ k ∈ Finset.range M, ∑ i ∈ Finset.range (blockLen k), |Svec (offset k + i)| ^ (3 : ℕ) := by
    clear hsupp hnorm_cube
    induction M with
    | zero => simp [offset]
    | succ M' ih =>
        rw [offset_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
  rw [hblocks]
  have hblock_le : ∀ k ∈ Finset.range M,
      ∑ i ∈ Finset.range (blockLen k), |Svec (offset k + i)| ^ (3 : ℕ) ≤
        if K ≤ k then 512 * (1 / 2 : ℝ) ^ k else 0 := by
    intro k _
    by_cases hKk : K ≤ k
    · rw [if_pos hKk]
      let Fk : Finset (ℕ × ℕ × ℕ) :=
        (F.filter (fun p => p.1 = k)).image (fun p => p.2.1)
      have hFk_sub : Fk ⊆ blockIndices (mSeq k) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨⟨k', ⟨u', hu'⟩⟩, hp, rfl⟩
        have hk' : k' = k := (Finset.mem_filter.mp hp).2
        subst hk'
        exact hu'
      have hval_block : ∀ i ∈ Finset.range (blockLen k),
          Svec (offset k + i) =
            lamSeq k * ∑ u ∈ Fk, blockVec u.1 u.2.1 u.2.2 i := by
        intro i hi
        have hi' : i < blockLen k := Finset.mem_range.mp hi
        have hink : offset k ≤ offset k + i ∧ offset k + i < offset (k + 1) := by
          rw [offset_succ]; omega
        simp only [Svec, lp.coeFn_sum, Finset.sum_apply]
        have hfilt :
            ∑ p ∈ F, xElem p (offset k + i) =
              ∑ p ∈ F.filter (fun p => p.1 = k), xElem p (offset k + i) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hpk : p.1 = k
          · simp [hpk]
          · rw [if_neg hpk]
            have hnot : ¬ (offset p.1 ≤ offset k + i ∧ offset k + i < offset (p.1 + 1)) :=
              fun hinp => hpk (block_disjoint hinp hink)
            simp [xElem, xFun, hnot]
        rw [hfilt, Finset.mul_sum]
        have himg :
            ∑ u ∈ Fk, lamSeq k * blockVec u.1 u.2.1 u.2.2 i =
              ∑ p ∈ F.filter (fun p => p.1 = k), lamSeq k * blockVec p.2.1.1 p.2.1.2.1 p.2.1.2.2 i := by
          dsimp only [Fk]
          rw [Finset.sum_image]
          intro p1 hp1 p2 hp2 heq
          have hk1 : p1.1 = k := (Finset.mem_filter.mp hp1).2
          have hk2 : p2.1 = k := (Finset.mem_filter.mp hp2).2
          rcases p1 with ⟨k1, ⟨u1, hu1⟩⟩
          rcases p2 with ⟨k2, ⟨u2, hu2⟩⟩
          simp only at hk1 hk2 heq
          subst hk1; subst hk2; subst heq
          rfl
        rw [himg]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpk : p.1 = k := (Finset.mem_filter.mp hp).2
        rcases p with ⟨k', ⟨u', hu'⟩⟩
        simp only at hpk
        subst hpk
        simp [xElem, xFun, hink]
      have hsum_eq :
          ∑ i ∈ Finset.range (blockLen k), |Svec (offset k + i)| ^ (3 : ℕ) =
            (lamSeq k) ^ (3 : ℕ) *
              ∑ i ∈ Finset.range (2 ^ mSeq k), |∑ u ∈ Fk, blockVec u.1 u.2.1 u.2.2 i| ^ (3 : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hval_block i hi, abs_mul, abs_of_pos (lamSeq_pos k), mul_pow]
      rw [hsum_eq]
      calc
        (lamSeq k) ^ (3 : ℕ) *
            ∑ i ∈ Finset.range (2 ^ mSeq k), |∑ u ∈ Fk, blockVec u.1 u.2.1 u.2.2 i| ^ (3 : ℕ)
            ≤ (lamSeq k) ^ (3 : ℕ) *
                (512 * (2 : ℝ) ^ mSeq k * ((mSeq k : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (block_l3_subset_bound (mSeq k) Fk hFk_sub)
                (pow_nonneg (le_of_lt (lamSeq_pos k)) 3)
        _ = 512 * ((lamSeq k) ^ (3 : ℕ) * (blockLen k : ℝ) * ((mSeq k : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
              unfold blockLen; push_cast; ring
        _ = 512 * (1 / 2 : ℝ) ^ k := by rw [lamSeq_cube k]
    · rw [if_neg hKk]
      have hzero : ∀ i ∈ Finset.range (blockLen k), Svec (offset k + i) = 0 := by
        intro i hi
        have hi' : i < blockLen k := Finset.mem_range.mp hi
        have hink : offset k ≤ offset k + i ∧ offset k + i < offset (k + 1) := by
          rw [offset_succ]; omega
        simp only [Svec, lp.coeFn_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hne : p.1 ≠ k := fun h => hKk (h ▸ hFK p hp)
        have hnot : ¬ (offset p.1 ≤ offset k + i ∧ offset k + i < offset (p.1 + 1)) :=
          fun hinp => hne (block_disjoint hinp hink)
        simp [xElem, xFun, hnot]
      rw [Finset.sum_eq_zero fun i hi => by simp [hzero i hi]]
  calc
    ∑ k ∈ Finset.range M, ∑ i ∈ Finset.range (blockLen k), |Svec (offset k + i)| ^ (3 : ℕ)
        ≤ ∑ k ∈ Finset.range M, if K ≤ k then 512 * (1 / 2 : ℝ) ^ k else 0 :=
          Finset.sum_le_sum hblock_le
    _ ≤ 1024 * (1 / 2 : ℝ) ^ K := by
          by_cases hKM : M ≤ K
          · have h0 : ∑ k ∈ Finset.range M, (if K ≤ k then 512 * (1 / 2 : ℝ) ^ k else 0) = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have : ¬ K ≤ k := by have := Finset.mem_range.mp hk; omega
              rw [if_neg this]
            rw [h0]; positivity
          · push Not at hKM
            have hsplit :
                ∑ k ∈ Finset.range M, (if K ≤ k then 512 * (1 / 2 : ℝ) ^ k else 0) =
                  ∑ j ∈ Finset.range (M - K), 512 * (1 / 2 : ℝ) ^ (K + j) := by
              have hM : M = K + (M - K) := by omega
              conv_lhs => rw [hM, Finset.sum_range_add]
              have hfirst :
                  ∑ k ∈ Finset.range K, (if K ≤ k then 512 * (1 / 2 : ℝ) ^ k else 0) = 0 :=
                Finset.sum_eq_zero fun k hk => if_neg (not_le.mpr (Finset.mem_range.mp hk))
              rw [hfirst, zero_add]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [if_pos (Nat.le_add_right K j)]
            rw [hsplit]
            have hfac :
                ∑ j ∈ Finset.range (M - K), 512 * (1 / 2 : ℝ) ^ (K + j) =
                  512 * (1 / 2 : ℝ) ^ K * ∑ j ∈ Finset.range (M - K), (1 / 2 : ℝ) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [pow_add]; ring
            rw [hfac]
            have hgeom : ∑ j ∈ Finset.range (M - K), (1 / 2 : ℝ) ^ j ≤ 2 := by
              have h := geom_sum_mul (1 / 2 : ℝ) (M - K)
              have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M - K) := by positivity
              linarith
            nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K by positivity]

private lemma xElem_summable :
    letI : Fact (1 ≤ p0) := ⟨p0_ge_one⟩
    Summable xElem := by
  have : Fact (1 ≤ p0) := ⟨p0_ge_one⟩
  rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1024 * (1 / 2 : ℝ) ^ K < (ε / 2) ^ (3 : ℕ) := by
    have htend : Filter.Tendsto (fun k : ℕ => 1024 * (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h1.const_mul (1024 : ℝ)
    have hev := (tendsto_order.mp htend).2 ((ε / 2) ^ (3 : ℕ)) (by positivity)
    exact Filter.eventually_atTop.mp hev |> fun ⟨K, h⟩ => ⟨K, h K le_rfl⟩
  let s : Finset Idx :=
    (Finset.range K).biUnion fun k =>
      (blockIndices (mSeq k)).attach.image fun u => (⟨k, u⟩ : Idx)
  refine ⟨s, fun t1 ht1 t2 ht2 => ?_⟩
  have hbound : ∀ t : Finset Idx, Disjoint t s → ‖∑ p ∈ t, xElem p‖ < ε / 2 := by
    intro t hdisj
    have hFK : ∀ p ∈ t, K ≤ p.1 := by
      intro p hp
      by_contra hlt
      push Not at hlt
      have hps : p ∈ s := by
        dsimp only [s]
        refine Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_range.mpr hlt, ?_⟩
        refine Finset.mem_image.mpr ⟨p.2, Finset.mem_attach _ _, ?_⟩
        cases p; rfl
      exact Finset.disjoint_left.mp hdisj hp hps
    have hcube := xElem_sum_norm_cube_bound t K hFK
    have hlt3 : ‖∑ p ∈ t, xElem p‖ ^ (3 : ℕ) < (ε / 2) ^ (3 : ℕ) := lt_of_le_of_lt hcube hK
    by_contra hge
    push Not at hge
    have : (ε / 2) ^ (3 : ℕ) ≤ ‖∑ p ∈ t, xElem p‖ ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hge 3
    linarith
  have hdiff :
      ∑ p ∈ t1, xElem p - ∑ p ∈ t2, xElem p =
        ∑ p ∈ t1 \ s, xElem p - ∑ p ∈ t2 \ s, xElem p := by
    have h1 : ∑ p ∈ t1, xElem p = ∑ p ∈ t1 \ s, xElem p + ∑ p ∈ s, xElem p := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset ht1]
    have h2 : ∑ p ∈ t2, xElem p = ∑ p ∈ t2 \ s, xElem p + ∑ p ∈ s, xElem p := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset ht2]
    rw [h1, h2]
    abel
  rw [dist_eq_norm, hdiff]
  calc
    ‖∑ p ∈ t1 \ s, xElem p - ∑ p ∈ t2 \ s, xElem p‖
        ≤ ‖∑ p ∈ t1 \ s, xElem p‖ + ‖∑ p ∈ t2 \ s, xElem p‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 :=
        add_lt_add (hbound _ Finset.sdiff_disjoint) (hbound _ Finset.sdiff_disjoint)
    _ = ε := add_halves ε

private lemma mulOp_xElem_norm (idx : Idx) :
    letI : Fact (1 ≤ p0) := ⟨p0_ge_one⟩
    letI : Fact (1 ≤ q0) := ⟨q0_ge_one⟩
    ‖mulOp p0 q0 zElem (xElem idx)‖ = cSeq idx.1 * lamSeq idx.1 := by
  have : Fact (1 ≤ p0) := ⟨p0_ge_one⟩
  have : Fact (1 ≤ q0) := ⟨q0_ge_one⟩
  rcases idx with ⟨k, ⟨⟨j, r, s⟩, hu⟩⟩
  have hmem := mem_blockIndices.mp hu
  rw [lp.norm_eq_tsum_rpow (by rw [q0_toReal]; norm_num), q0_toReal]
  have hsupp :
      ∀ n ∉ Finset.Ico (offset k) (offset (k + 1)),
        ‖(mulOp p0 q0 zElem (xElem ⟨k, ⟨(j, r, s), hu⟩⟩)) n‖ ^ (3 / 2 : ℝ) = 0 := by
    intro n hn
    have hnot : ¬ (offset k ≤ n ∧ n < offset (k + 1)) := by
      simpa [Finset.mem_Ico] using hn
    have hval : (mulOp p0 q0 zElem (xElem ⟨k, ⟨(j, r, s), hu⟩⟩)) n = 0 := by
      simp [mulOp, xElem, xFun, hnot]
    simp [hval]
  rw [tsum_eq_sum hsupp]
  have hico :
      ∑ n ∈ Finset.Ico (offset k) (offset (k + 1)),
        ‖(mulOp p0 q0 zElem (xElem ⟨k, ⟨(j, r, s), hu⟩⟩)) n‖ ^ (3 / 2 : ℝ) =
      ∑ i ∈ Finset.range (blockLen k),
        ‖(mulOp p0 q0 zElem (xElem ⟨k, ⟨(j, r, s), hu⟩⟩)) (offset k + i)‖ ^ (3 / 2 : ℝ) := by
    rw [offset_succ, Finset.sum_Ico_eq_sum_range]
    simp
  rw [hico]
  have hterm : ∀ i ∈ Finset.range (blockLen k),
      ‖(mulOp p0 q0 zElem (xElem ⟨k, ⟨(j, r, s), hu⟩⟩)) (offset k + i)‖ ^ (3 / 2 : ℝ) =
        (cSeq k * lamSeq k) ^ (3 / 2 : ℝ) * |blockVec j r s i| ^ (3 / 2 : ℝ) := by
    intro i hi
    have hi' : i < blockLen k := Finset.mem_range.mp hi
    have hin : offset k ≤ offset k + i ∧ offset k + i < offset (k + 1) := by
      rw [offset_succ]; omega
    have hval :
        (mulOp p0 q0 zElem (xElem ⟨k, ⟨(j, r, s), hu⟩⟩)) (offset k + i) =
          (cSeq k * lamSeq k) * blockVec j r s i := by
      change zElem (offset k + i) * xElem ⟨k, ⟨(j, r, s), hu⟩⟩ (offset k + i) = _
      simp [zElem, zFun, blockOf_eq hin, xElem, xFun, hin, mul_assoc]
    rw [hval, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (cSeq_pos k) (lamSeq_pos k)),
        Real.mul_rpow (le_of_lt (mul_pos (cSeq_pos k) (lamSeq_pos k))) (abs_nonneg _)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  unfold blockLen
  rw [blockVec_l32_sum (mSeq k) j r s hmem.1 hmem.2.1, mul_one]
  rw [← Real.rpow_mul (le_of_lt (mul_pos (cSeq_pos k) (lamSeq_pos k)))]
  norm_num

private lemma mulOp_xElem_not_summable :
    letI : Fact (1 ≤ p0) := ⟨p0_ge_one⟩
    letI : Fact (1 ≤ q0) := ⟨q0_ge_one⟩
    ¬ Summable (fun idx : Idx => ‖mulOp p0 q0 zElem (xElem idx)‖) := by
  have : Fact (1 ≤ p0) := ⟨p0_ge_one⟩
  have : Fact (1 ≤ q0) := ⟨q0_ge_one⟩
  intro hsum
  obtain ⟨K, hK⟩ := exists_nat_gt (∑' idx : Idx, ‖mulOp p0 q0 zElem (xElem idx)‖)
  let s : Finset Idx :=
    (Finset.range K).biUnion fun k =>
      (blockIndices (mSeq k)).attach.image fun u => (⟨k, u⟩ : Idx)
  have hle : ∑ idx ∈ s, ‖mulOp p0 q0 zElem (xElem idx)‖ ≤
      ∑' idx : Idx, ‖mulOp p0 q0 zElem (xElem idx)‖ :=
    hsum.sum_le_tsum s fun _ _ => norm_nonneg _
  have hge : (K : ℝ) ≤ ∑ idx ∈ s, ‖mulOp p0 q0 zElem (xElem idx)‖ := by
    dsimp only [s]
    rw [Finset.sum_biUnion]
    · calc
        (K : ℝ) = ∑ _k ∈ Finset.range K, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range K,
              ∑ idx ∈ (blockIndices (mSeq k)).attach.image (fun u => (⟨k, u⟩ : Idx)),
                ‖mulOp p0 q0 zElem (xElem idx)‖ := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Finset.sum_image]
            · have hconst : ∀ u ∈ (blockIndices (mSeq k)).attach,
                  ‖mulOp p0 q0 zElem (xElem ⟨k, u⟩)‖ = cSeq k * lamSeq k :=
                fun u _ => mulOp_xElem_norm ⟨k, u⟩
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_attach,
                  card_blockIndices (mSeq k), nsmul_eq_mul, mul_comm]
              exact cSeq_mul_lamSeq_block k
            · intro a _ b _ h
              exact eq_of_heq (Sigma.mk.inj h).2
    · intro k1 _ k2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨u2, _, h⟩
      exact hne (congr_arg Sigma.fst h).symm
  linarith

private lemma idx_equiv_nat : Nonempty (ℕ ≃ Idx) := by
  have : Infinite Idx := Infinite.of_injective
    (fun k : ℕ =>
      (⟨k, ⟨(0, 0, 0), mem_blockIndices.mpr ⟨Nat.zero_le _, pow_pos (by decide) _, by decide⟩⟩⟩ : Idx))
    (fun a b h => congr_arg Sigma.fst h)
  have hcard : Cardinal.mk ℕ = Cardinal.mk Idx := by
    rw [Cardinal.mk_nat, Cardinal.mk_eq_aleph0]
  exact Cardinal.eq.mp hcard

end MO408823Proof

open MO408823Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408823.main) := by
  intro hmain
  have : Fact (1 ≤ p0) := ⟨p0_ge_one⟩
  have : Fact (1 ≤ q0) := ⟨q0_ge_one⟩
  have hp2 : (2 : ENNReal) < p0 := by
    rw [p0, show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hpt : p0 < ⊤ := ENNReal.ofReal_lt_top
  have hq1 : (1 : ENNReal) < q0 := by
    rw [q0, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hqt : q0 < ⊤ := ENNReal.ofReal_lt_top
  have hconj : 1 / p0.toReal + 1 / q0.toReal = 1 := by
    rw [p0_toReal, q0_toReal]
    norm_num
  have has := hmain p0 q0 hp2 hpt hq1 hqt hconj zElem
  obtain ⟨e⟩ := idx_equiv_nat
  have hx_sum : Summable (xElem ∘ e) := e.summable_iff.mpr xElem_summable
  have hnorm_sum : Summable (fun i => ‖mulOp p0 q0 zElem ((xElem ∘ e) i)‖) := has (xElem ∘ e) hx_sum
  exact mulOp_xElem_not_summable (e.summable_iff.mp hnorm_sum)
