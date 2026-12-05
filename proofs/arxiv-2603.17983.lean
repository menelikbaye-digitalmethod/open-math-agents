import OMAStatements.S_arxiv_2603_17983

open scoped BigOperators

namespace Proof_S_arxiv_2603_17983

open Polynomial OMA.S_arxiv_2603_17983

/-! ### Part 1: Random-walk polynomials, linear independence, and linearization recurrence -/

private noncomputable def w1 (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else 1 - c n

private noncomputable def w7 (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  c (n + 1)

private noncomputable def w5 (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  w1 c j * w7 c j

private lemma aCoeff_zero (c : ℕ → ℝ) : w1 c 0 = 1 := rfl

private lemma w3 (c : ℕ → ℝ) (n : ℕ) : w1 c (n + 1) = 1 - c (n + 1) := by
  simp [w1]

private lemma w9 {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1) (n : ℕ) :
    0 < w1 c n := by
  cases n with
  | zero => simp [w1]
  | succ k =>
    rw [w3]
    linarith [(hc (k + 1) (Nat.succ_pos k)).2]

private lemma dCoeff_pos {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1) (n : ℕ) :
    0 < w7 c n :=
  (hc (n + 1) (Nat.succ_pos n)).1

private lemma w4 {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1) (j : ℕ) :
    0 < w5 c j :=
  mul_pos (w9 hc j) (dCoeff_pos hc j)

private noncomputable def polySeq (c : ℕ → ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | n + 2 => C ((1 - c (n + 1))⁻¹) * (X * polySeq c (n + 1) - C (c (n + 1)) * polySeq c n)

private lemma polySeq_hasRecurrence {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1) :
    HasRecurrence c (polySeq c) := by
  refine ⟨rfl, rfl, fun n => ?_⟩
  have ha : 1 - c (n + 1) ≠ 0 := by linarith [(hc (n + 1) (Nat.succ_pos n)).2]
  simp only [polySeq]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_add_cancel]

private lemma w14 (c : ℕ → ℝ) :
    X * polySeq c 0 = C (w1 c 0) * polySeq c 1 := by
  simp [polySeq, w1]

private lemma w12 {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1) (n : ℕ) :
    X * polySeq c (n + 1) =
      C (w1 c (n + 1)) * polySeq c (n + 2) + C (w7 c n) * polySeq c n := by
  rw [w3, w7]
  exact (polySeq_hasRecurrence hc).2.2 n

private lemma w13 {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1) :
    ∀ n, (polySeq c n).natDegree = n ∧ 0 < (polySeq c n).leadingCoeff := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [polySeq]
    | 1 => simp [polySeq]
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      have ha : 0 < 1 - c (k + 1) := by linarith [(hc (k + 1) (Nat.succ_pos k)).2]
      have hdeg_X : (X * polySeq c (k + 1)).natDegree = k + 2 := by
        rw [natDegree_mul X_ne_zero (by intro h; rw [h, leadingCoeff_zero] at hk1; linarith),
            natDegree_X, hk1.1]
        omega
      have hlead_X : (X * polySeq c (k + 1)).leadingCoeff = (polySeq c (k + 1)).leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_X, one_mul]
      have hdeg_sub : (C (c (k + 1)) * polySeq c k).natDegree < (X * polySeq c (k + 1)).natDegree := by
        rw [hdeg_X]
        calc (C (c (k + 1)) * polySeq c k).natDegree
            ≤ (C (c (k + 1))).natDegree + (polySeq c k).natDegree := natDegree_mul_le
          _ = k := by rw [natDegree_C, zero_add, hk0.1]
          _ < k + 2 := by omega
      have hdeg_diff : (X * polySeq c (k + 1) - C (c (k + 1)) * polySeq c k).natDegree = k + 2 := by
        rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_neg]), hdeg_X]
      have hlead_diff :
          (X * polySeq c (k + 1) - C (c (k + 1)) * polySeq c k).leadingCoeff =
            (polySeq c (k + 1)).leadingCoeff := by
        rw [sub_eq_add_neg, leadingCoeff_add_of_degree_lt']
        · exact hlead_X
        · rw [degree_neg]
          exact degree_lt_degree hdeg_sub
      have hinv_pos : 0 < (1 - c (k + 1))⁻¹ := inv_pos.mpr ha
      have hC_ne : C ((1 - c (k + 1))⁻¹) ≠ 0 := C_ne_zero.mpr (ne_of_gt hinv_pos)
      have hdiff_ne : X * polySeq c (k + 1) - C (c (k + 1)) * polySeq c k ≠ 0 := by
        intro h0
        have := hlead_diff
        rw [h0, leadingCoeff_zero] at this
        linarith [hk1.2]
      refine ⟨?_, ?_⟩
      · simp only [polySeq]
        rw [natDegree_mul hC_ne hdiff_ne, natDegree_C, zero_add, hdeg_diff]
      · simp only [polySeq]
        rw [leadingCoeff_mul, leadingCoeff_C, hlead_diff]
        exact mul_pos hinv_pos hk1.2

private lemma polySeq_linear_indep {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1) :
    ∀ N (f : ℕ → ℝ),
      (∑ k ∈ Finset.range N, C (f k) * polySeq c k) = 0 →
      ∀ k < N, f k = 0 := by
  intro N
  induction N with
  | zero => intro f _ k hk; omega
  | succ N ih =>
    intro f hsum k hk
    have htop : f N = 0 := by
      have hlt : (∑ j ∈ Finset.range N, C (f j) * polySeq c j).coeff N = 0 := by
        rw [finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro j hj
        have hjN : j < N := Finset.mem_range.mp hj
        apply coeff_eq_zero_of_natDegree_lt
        calc (C (f j) * polySeq c j).natDegree
            ≤ (C (f j)).natDegree + (polySeq c j).natDegree := natDegree_mul_le
          _ = j := by rw [natDegree_C, zero_add, (w13 hc j).1]
          _ < N := hjN
      have h0 : (∑ j ∈ Finset.range (N + 1), C (f j) * polySeq c j).coeff N = 0 := by
        rw [hsum, coeff_zero]
      rw [Finset.sum_range_succ, coeff_add, hlt, zero_add, coeff_C_mul] at h0
      have hlead : (polySeq c N).coeff N = (polySeq c N).leadingCoeff := by
        rw [← coeff_natDegree, (w13 hc N).1]
      rw [hlead] at h0
      exact (mul_eq_zero.mp h0).resolve_right (ne_of_gt (w13 hc N).2)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · apply ih f _ k hlt
      rw [Finset.sum_range_succ, htop, C_0, zero_mul, add_zero] at hsum
      exact hsum
    · exact htop

private lemma polySeq_coeff_unique {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1)
    (N : ℕ) (f g : ℕ → ℝ)
    (heq : (∑ k ∈ Finset.range N, C (f k) * polySeq c k) =
      ∑ k ∈ Finset.range N, C (g k) * polySeq c k) :
    ∀ k < N, f k = g k := by
  intro k hk
  have h0 : (∑ j ∈ Finset.range N, C (f j - g j) * polySeq c j) = 0 := by
    have : ∀ j, C (f j - g j) * polySeq c j =
        C (f j) * polySeq c j - C (g j) * polySeq c j := by
      intro j; rw [map_sub, sub_mul]
    simp_rw [this, Finset.sum_sub_distrib, sub_eq_zero]
    exact heq
  linarith [polySeq_linear_indep hc N (fun j => f j - g j) h0 k hk]

/-- Recursive linearization coefficients `w2 c m n k`: coefficient of `polySeq c k` in
`polySeq c m * polySeq c n`. -/
private noncomputable def w2 (c : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, n, k => if k = n then 1 else 0
  | 1, n, k =>
      (if k = n + 1 then w1 c n else 0) +
      (match n with
       | 0 => 0
       | n' + 1 => if k = n' then w7 c n' else 0)
  | m + 2, n, k =>
      (w1 c (m + 1))⁻¹ *
        ((match k with
          | 0 => 0
          | k' + 1 => w1 c k' * w2 c (m + 1) n k') +
         w7 c k * w2 c (m + 1) n (k + 1) -
         w7 c m * w2 c m n k)

private lemma w15 (c : ℕ → ℝ) :
    ∀ m n k, m + n < k → w2 c m n k = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n k hlt
    match m with
    | 0 =>
      simp only [w2]
      rw [if_neg (by omega)]
    | 1 =>
      simp only [w2]
      rw [if_neg (by omega), zero_add]
      cases n with
      | zero => rfl
      | succ n' => dsimp only; rw [if_neg (by omega)]
    | m' + 2 =>
      simp only [w2]
      have h1 : (match k with
        | 0 => (0 : ℝ)
        | k' + 1 => w1 c k' * w2 c (m' + 1) n k') = 0 := by
        cases k with
        | zero => rfl
        | succ k' =>
          dsimp only
          rw [ih (m' + 1) (by omega) n k' (by omega), mul_zero]
      have h2 : w2 c (m' + 1) n (k + 1) = 0 := ih (m' + 1) (by omega) n (k + 1) (by omega)
      have h3 : w2 c m' n k = 0 := ih m' (by omega) n k (by omega)
      rw [h1, h2, h3]
      ring

private lemma X_mul_polySeq_sum {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1)
    (N : ℕ) (f : ℕ → ℝ) (hf : ∀ k, N ≤ k → f k = 0) :
    X * (∑ j ∈ Finset.range N, C (f j) * polySeq c j) =
      ∑ k ∈ Finset.range (N + 1),
        C ((match k with | 0 => 0 | k' + 1 => w1 c k' * f k') + w7 c k * f (k + 1)) *
          polySeq c k := by
  rw [Finset.mul_sum]
  have hterm : ∀ j, X * (C (f j) * polySeq c j) =
      C (w1 c j * f j) * polySeq c (j + 1) +
      (match j with | 0 => 0 | j' + 1 => C (w7 c j' * f (j' + 1)) * polySeq c j') := by
    intro j
    cases j with
    | zero =>
      calc X * (C (f 0) * polySeq c 0)
          = C (f 0) * (X * polySeq c 0) := by ring
        _ = C (f 0) * (C (w1 c 0) * polySeq c 1) := by rw [w14]
        _ = C (w1 c 0 * f 0) * polySeq c 1 + 0 := by rw [C_mul]; ring
    | succ j' =>
      calc X * (C (f (j' + 1)) * polySeq c (j' + 1))
          = C (f (j' + 1)) * (X * polySeq c (j' + 1)) := by ring
        _ = C (f (j' + 1)) *
              (C (w1 c (j' + 1)) * polySeq c (j' + 2) + C (w7 c j') * polySeq c j') := by
            rw [w12 hc j']
        _ = C (w1 c (j' + 1) * f (j' + 1)) * polySeq c (j' + 2) +
              C (w7 c j' * f (j' + 1)) * polySeq c j' := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
            ring
  simp_rw [hterm, Finset.sum_add_distrib]
  -- Split RHS into two sums
  have hrhs : ∀ k,
      C ((match k with | 0 => 0 | k' + 1 => w1 c k' * f k') + w7 c k * f (k + 1)) *
        polySeq c k =
      C (match k with | 0 => 0 | k' + 1 => w1 c k' * f k') * polySeq c k +
      C (w7 c k * f (k + 1)) * polySeq c k := by
    intro k; rw [map_add, add_mul]
  simp_rw [hrhs, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [C_0, zero_mul, add_zero]
  · cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_add, Finset.range_one,
        Finset.sum_singleton]
      rw [hf 1 (by omega), mul_zero, C_0, zero_mul]
    | succ N' =>
      rw [Finset.sum_range_succ', add_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [hf (N' + 1) (by omega), hf (N' + 2) (by omega)]
      simp

private lemma w17 {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1) :
    ∀ m n, polySeq c m * polySeq c n =
      ∑ k ∈ Finset.range (m + n + 1), C (w2 c m n k) * polySeq c k := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n
    match m with
    | 0 =>
      simp only [polySeq, one_mul, zero_add, w2]
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [if_neg hkn]
      · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_self n))
    | 1 =>
      simp only [polySeq]
      cases n with
      | zero =>
        rw [w14]
        simp only [w2, Nat.add_zero]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp
      | succ n' =>
        rw [w12 hc n']
        have hsum : ∀ k,
            C (w2 c 1 (n' + 1) k) * polySeq c k =
              C (if k = n' + 2 then w1 c (n' + 1) else 0) * polySeq c k +
              C (if k = n' then w7 c n' else 0) * polySeq c k := by
          intro k; simp only [w2, map_add, add_mul]
        simp_rw [hsum, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single (n' + 2)]
          · simp
          · intro k _ hk; simp [if_neg hk]
          · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
        · rw [Finset.sum_eq_single n']
          · simp
          · intro k _ hk; simp [if_neg hk]
          · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
    | m' + 2 =>
      have ha : w1 c (m' + 1) ≠ 0 := ne_of_gt (w9 hc (m' + 1))
      have hrec : polySeq c (m' + 2) * polySeq c n =
          C ((w1 c (m' + 1))⁻¹) *
            (X * (polySeq c (m' + 1) * polySeq c n) -
              C (w7 c m') * (polySeq c m' * polySeq c n)) := by
        have h1 := w12 hc m'
        have h2 : C (w1 c (m' + 1)) * polySeq c (m' + 2) =
            X * polySeq c (m' + 1) - C (w7 c m') * polySeq c m' := by
          linear_combination -h1
        calc polySeq c (m' + 2) * polySeq c n
            = C ((w1 c (m' + 1))⁻¹) * (C (w1 c (m' + 1)) * polySeq c (m' + 2)) *
                polySeq c n := by
              rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
          _ = C ((w1 c (m' + 1))⁻¹) *
                (X * (polySeq c (m' + 1) * polySeq c n) -
                  C (w7 c m') * (polySeq c m' * polySeq c n)) := by
              rw [h2]; ring
      rw [hrec, ih (m' + 1) (by omega) n, ih m' (by omega) n]
      have hX := X_mul_polySeq_sum hc (m' + 1 + n + 1) (w2 c (m' + 1) n)
        (fun k hk => w15 c (m' + 1) n k (by omega))
      have hrange_eq : m' + 1 + n + 1 + 1 = m' + 2 + n + 1 := by omega
      rw [hX, hrange_eq]
      -- Pad the second sum from range (m' + n + 1) to range (m' + 2 + n + 1)
      have hpad : (∑ k ∈ Finset.range (m' + n + 1), C (w2 c m' n k) * polySeq c k) =
          ∑ k ∈ Finset.range (m' + 2 + n + 1), C (w2 c m' n k) * polySeq c k := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro k _ hk
        have hgt : m' + n < k := by
          simp only [Finset.mem_range] at hk
          omega
        rw [w15 c m' n k hgt, C_0, zero_mul]
      rw [hpad, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [w2, map_mul, map_sub, map_add]
      ring

private lemma w6 {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1)
    (m n N : ℕ) (hN : m + n + 1 ≤ N) :
    polySeq c m * polySeq c n = ∑ k ∈ Finset.range N, C (w2 c m n k) * polySeq c k := by
  rw [w17 hc m n]
  apply Finset.sum_subset (Finset.range_mono hN)
  intro k _ hk
  simp only [Finset.mem_range] at hk
  rw [w15 c m n k (by omega), C_0, zero_mul]

private lemma w16 {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1)
    (m n k : ℕ) : w2 c m n k = w2 c n m k := by
  let N := max (m + n + 1) (k + 1)
  have heq : (∑ j ∈ Finset.range N, C (w2 c m n j) * polySeq c j) =
      ∑ j ∈ Finset.range N, C (w2 c n m j) * polySeq c j := by
    rw [← w6 hc m n N (le_max_left _ _),
        ← w6 hc n m N (by omega), mul_comm]
  exact polySeq_coeff_unique hc N _ _ heq k (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))

private noncomputable def dPrev (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => w7 c n

private lemma linCoeff_wave {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1)
    (m n k : ℕ) :
    w1 c m * w2 c (m + 1) n k + dPrev c m * w2 c (m - 1) n k =
    w1 c n * w2 c m (n + 1) k + dPrev c n * w2 c m (n - 1) k := by
  let N := max (m + n + 2) (k + 1)
  have hLHS : (X * polySeq c m) * polySeq c n =
      ∑ j ∈ Finset.range N,
        C (w1 c m * w2 c (m + 1) n j + dPrev c m * w2 c (m - 1) n j) *
          polySeq c j := by
    cases m with
    | zero =>
      rw [w14, mul_assoc, w6 hc 1 n N (by omega),
          Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [dPrev, zero_mul, add_zero, ← mul_assoc, ← C_mul]
    | succ m' =>
      rw [w12 hc m', add_mul, mul_assoc, mul_assoc,
          w6 hc (m' + 2) n N (by omega),
          w6 hc m' n N (by omega),
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [dPrev, Nat.add_sub_cancel, ← mul_assoc, ← C_mul, map_add, add_mul]
  have hRHS : polySeq c m * (X * polySeq c n) =
      ∑ j ∈ Finset.range N,
        C (w1 c n * w2 c m (n + 1) j + dPrev c n * w2 c m (n - 1) j) *
          polySeq c j := by
    cases n with
    | zero =>
      rw [w14, mul_left_comm, w6 hc m 1 N (by omega),
          Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [dPrev, zero_mul, add_zero, ← mul_assoc, ← C_mul]
    | succ n' =>
      rw [w12 hc n', mul_add]
      have ha1 : polySeq c m * (C (w1 c (n' + 1)) * polySeq c (n' + 2)) =
          C (w1 c (n' + 1)) * (polySeq c m * polySeq c (n' + 2)) := by ring
      have ha2 : polySeq c m * (C (w7 c n') * polySeq c n') =
          C (w7 c n') * (polySeq c m * polySeq c n') := by ring
      rw [ha1, ha2,
          w6 hc m (n' + 2) N (by omega),
          w6 hc m n' N (by omega),
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [dPrev, Nat.add_sub_cancel, ← mul_assoc, ← C_mul, map_add, add_mul]
  have hmul : (X * polySeq c m) * polySeq c n = polySeq c m * (X * polySeq c n) := by ring
  rw [hLHS, hRHS] at hmul
  exact polySeq_coeff_unique hc N _ _ hmul k (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))

/-! ### Part 2: Unified Młotkowski–Szwarc two-row chain-sequence induction -/

private def HasChainSeq (θsq : ℕ → ℝ) (K : ℕ) : Prop :=
  ∃ g : ℕ → ℝ,
    g 0 = 0 ∧
    (∀ j, 1 ≤ j → j ≤ K → 0 < g j ∧ g j < 1) ∧
    (∀ j < K, θsq j = θsq K * (1 - g j) * g (j + 1))

private noncomputable def rescaleSeq (a β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => rescaleSeq a β j * (a j / β j)

private lemma rescaleSeq_pos {a β : ℕ → ℝ} (ha : ∀ j, 0 < a j) (hβ : ∀ j, 0 < β j) :
    ∀ j, 0 < rescaleSeq a β j
  | 0 => one_pos
  | j + 1 => mul_pos (rescaleSeq_pos ha hβ j) (div_pos (ha j) (hβ j))

private lemma nonneg_pair_of_chainSeq {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1)
    (K : ℕ) (hK : 1 ≤ K) (hchain : HasChainSeq (w5 c) K)
    (k m : ℕ) (hm1 : 1 ≤ m) (hmK : m ≤ K + 1)
    (ih : ∀ r s, s < m → 0 ≤ w2 c r s k) :
    0 ≤ w2 c K m k ∧ 0 ≤ w2 c (K + 1) m k := by
  rcases hchain with ⟨g, hg0, hg_bounds, hg_eq⟩
  let Λ : ℝ := Real.sqrt (w5 c K)
  have hthK_pos : 0 < w5 c K := w4 hc K
  have hΛ_pos : 0 < Λ := Real.sqrt_pos.mpr hthK_pos
  have hΛ_sq : Λ * Λ = w5 c K := Real.mul_self_sqrt (le_of_lt hthK_pos)
  let β : ℕ → ℝ := fun j =>
    if j < K then Λ * g (j + 1) else if j = K then Λ else Real.sqrt (w5 c j)
  let γ : ℕ → ℝ := fun j =>
    if j < K then Λ * (1 - g j) else if j = K then Λ else Real.sqrt (w5 c j)
  have hβ_pos : ∀ j, 0 < β j := by
    intro j
    dsimp only [β]
    split_ifs with h1 h2
    · exact mul_pos hΛ_pos (hg_bounds (j + 1) (by omega) (by omega)).1
    · exact hΛ_pos
    · exact Real.sqrt_pos.mpr (w4 hc j)
  have hγ_pos : ∀ j, 0 < γ j := by
    intro j
    dsimp only [γ]
    split_ifs with h1 h2
    · cases j with
      | zero => rw [hg0, sub_zero, mul_one]; exact hΛ_pos
      | succ j' =>
        exact mul_pos hΛ_pos (by linarith [(hg_bounds (j' + 1) (by omega) (by omega)).2])
    · exact hΛ_pos
    · exact Real.sqrt_pos.mpr (w4 hc j)
  have hβγ : ∀ j, β j * γ j = w5 c j := by
    intro j
    dsimp only [β, γ]
    split_ifs with h1 h2
    · calc (Λ * g (j + 1)) * (Λ * (1 - g j))
          = (Λ * Λ) * (1 - g j) * g (j + 1) := by ring
        _ = w5 c K * (1 - g j) * g (j + 1) := by rw [hΛ_sq]
        _ = w5 c j := (hg_eq j h1).symm
    · rw [h2]; exact hΛ_sq
    · exact Real.mul_self_sqrt (le_of_lt (w4 hc j))
  have hβK : β K = Λ := by simp [β]
  have hγK : γ K = Λ := by simp [γ]
  let e : ℕ → ℝ := rescaleSeq (w1 c) β
  have he_pos : ∀ j, 0 < e j := rescaleSeq_pos (w9 hc) hβ_pos
  let u : ℕ → ℕ → ℝ := fun r s => e r * e s * w2 c r s k
  have hu_nonneg_of_lt : ∀ r s, s < m → 0 ≤ u r s := fun r s hs =>
    mul_nonneg (mul_nonneg (le_of_lt (he_pos r)) (le_of_lt (he_pos s))) (ih r s hs)
  let γPrev : ℕ → ℝ := fun j => match j with | 0 => 0 | j' + 1 => γ j'
  have hu_wave : ∀ r s,
      β r * u (r + 1) s + γPrev r * u (r - 1) s =
      β s * u r (s + 1) + γPrev s * u r (s - 1) := by
    intro r s
    have hstep : ∀ t, β t * e (t + 1) = w1 c t * e t := by
      intro t
      change β t * (e t * (w1 c t / β t)) = w1 c t * e t
      have hne : β t ≠ 0 := ne_of_gt (hβ_pos t)
      field_simp
    have hprev : ∀ t, γPrev t * e (t - 1) = dPrev c t * e t := by
      intro t
      cases t with
      | zero => simp [γPrev, dPrev]
      | succ t' =>
        simp only [γPrev, dPrev, Nat.add_sub_cancel]
        change γ t' * e t' = w7 c t' * (e t' * (w1 c t' / β t'))
        have hne : β t' ≠ 0 := ne_of_gt (hβ_pos t')
        have hmul := hβγ t'
        unfold w5 at hmul
        field_simp
        linear_combination e t' * hmul
    have hw := linCoeff_wave hc r s k
    have hL : β r * u (r + 1) s + γPrev r * u (r - 1) s =
        e r * e s * (w1 c r * w2 c (r + 1) s k + dPrev c r * w2 c (r - 1) s k) := by
      simp only [u]
      have h1 := hstep r
      have h2 := hprev r
      calc β r * (e (r + 1) * e s * w2 c (r + 1) s k) +
            γPrev r * (e (r - 1) * e s * w2 c (r - 1) s k)
          = (β r * e (r + 1)) * e s * w2 c (r + 1) s k +
            (γPrev r * e (r - 1)) * e s * w2 c (r - 1) s k := by ring
        _ = (w1 c r * e r) * e s * w2 c (r + 1) s k +
            (dPrev c r * e r) * e s * w2 c (r - 1) s k := by rw [h1, h2]
        _ = e r * e s * (w1 c r * w2 c (r + 1) s k +
              dPrev c r * w2 c (r - 1) s k) := by ring
    have hR : β s * u r (s + 1) + γPrev s * u r (s - 1) =
        e r * e s * (w1 c s * w2 c r (s + 1) k + dPrev c s * w2 c r (s - 1) k) := by
      simp only [u]
      have h1 := hstep s
      have h2 := hprev s
      calc β s * (e r * e (s + 1) * w2 c r (s + 1) k) +
            γPrev s * (e r * e (s - 1) * w2 c r (s - 1) k)
          = e r * (β s * e (s + 1)) * w2 c r (s + 1) k +
            e r * (γPrev s * e (s - 1)) * w2 c r (s - 1) k := by ring
        _ = e r * (w1 c s * e s) * w2 c r (s + 1) k +
            e r * (dPrev c s * e s) * w2 c r (s - 1) k := by rw [h1, h2]
        _ = e r * e s * (w1 c s * w2 c r (s + 1) k +
              dPrev c s * w2 c r (s - 1) k) := by ring
    rw [hL, hR, hw]
  let δ : ℕ → ℝ := fun j => match j with | 0 => Λ | j' + 1 => Λ - β j'
  have hδ_pos : ∀ j ≤ K, 0 < δ j := by
    intro j hj
    cases j with
    | zero => exact hΛ_pos
    | succ j' =>
      change 0 < Λ - β j'
      have hlt : j' < K := by omega
      simp only [β, if_pos hlt]
      have hg1 : g (j' + 1) < 1 := (hg_bounds (j' + 1) (by omega) (by omega)).2
      nlinarith
  have hδ_eq_γ : ∀ j < K, δ j = γ j := by
    intro j hj
    cases j with
    | zero => simp [δ, γ, hj, hg0]
    | succ j' =>
      have hlt : j' < K := by omega
      simp only [δ, β, γ, if_pos hlt, if_pos hj]
      ring
  have hrec_ind : ∀ j, 1 ≤ j → j ≤ m →
      δ (j - 1) * u (K + 1) (j - 1) ≤ β (j - 1) * u K j ∧
      δ (j - 1) * u K (j - 1) ≤ β (j - 1) * u (K + 1) j := by
    intro j hj1 hjm
    induction j with
    | zero => omega
    | succ j' ihj =>
      cases j' with
      | zero =>
        simp only [Nat.add_sub_cancel, δ]
        have hw1 := hu_wave K 0
        have hw2 := hu_wave (K + 1) 0
        simp only [γPrev, zero_mul, add_zero, hβK] at hw1
        simp only [γPrev, zero_mul, add_zero, Nat.add_sub_cancel, hγK] at hw2
        have hpos1 : 0 ≤ γPrev K * u (K - 1) 0 := by
          cases K with
          | zero => omega
          | succ K' => exact mul_nonneg (le_of_lt (hγ_pos K')) (hu_nonneg_of_lt _ 0 (by omega))
        have hpos2 : 0 ≤ β (K + 1) * u (K + 2) 0 :=
          mul_nonneg (le_of_lt (hβ_pos (K + 1))) (hu_nonneg_of_lt _ 0 (by omega))
        constructor <;> linarith
      | succ j'' =>
        have hj_prev := ihj (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hj_prev ⊢
        have hj_lt_K : j'' < K := by omega
        have hγ_eq : γ j'' = δ j'' := (hδ_eq_γ j'' hj_lt_K).symm
        have hδ_split : Λ = δ (j'' + 1) + β j'' := by simp [δ]
        have hw1 := hu_wave K (j'' + 1)
        have hw2 := hu_wave (K + 1) (j'' + 1)
        simp only [hβK] at hw1
        simp only [γPrev, Nat.add_sub_cancel, hγK] at hw2
        have hγPrev_j : γPrev (j'' + 1) = γ j'' := rfl
        rw [hγPrev_j, Nat.add_sub_cancel, hγ_eq] at hw1
        rw [hγ_eq] at hw2
        have hpos1 : 0 ≤ γPrev K * u (K - 1) (j'' + 1) := by
          cases K with
          | zero => omega
          | succ K' =>
            exact mul_nonneg (le_of_lt (hγ_pos K')) (hu_nonneg_of_lt _ (j'' + 1) (by omega))
        have hpos2 : 0 ≤ β (K + 1) * u (K + 2) (j'' + 1) :=
          mul_nonneg (le_of_lt (hβ_pos (K + 1))) (hu_nonneg_of_lt _ (j'' + 1) (by omega))
        constructor
        · -- β (j'' + 1) * u K (j'' + 2) = Λ * u (K+1) (j''+1) + γPrev K * u (K-1) (j''+1) - δ j'' * u K j''
          nlinarith [hj_prev.2]
        · -- β (j'' + 1) * u (K+1) (j'' + 2) = β (K+1) * u (K+2) (j''+1) + Λ * u K (j''+1) - δ j'' * u (K+1) j''
          nlinarith [hj_prev.1]
  have hfinal := hrec_ind m hm1 (le_refl m)
  have hδm : 0 < δ (m - 1) := hδ_pos (m - 1) (by omega)
  have hβm : 0 < β (m - 1) := hβ_pos (m - 1)
  have hu1 : 0 ≤ u (K + 1) (m - 1) := hu_nonneg_of_lt (K + 1) (m - 1) (by omega)
  have hu2 : 0 ≤ u K (m - 1) := hu_nonneg_of_lt K (m - 1) (by omega)
  have h_uK : 0 ≤ u K m := by nlinarith [hfinal.1]
  have h_uK1 : 0 ≤ u (K + 1) m := by nlinarith [hfinal.2]
  constructor
  · have hpos : 0 < e K * e m := mul_pos (he_pos K) (he_pos m)
    exact nonneg_of_mul_nonneg_right h_uK hpos
  · have hpos : 0 < e (K + 1) * e m := mul_pos (he_pos (K + 1)) (he_pos m)
    exact nonneg_of_mul_nonneg_right h_uK1 hpos

private lemma nonneg_of_even_chainSeq {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1)
    (hchain : ∀ N, 1 ≤ N → HasChainSeq (w5 c) (2 * N)) :
    NonnegativeLinearization (polySeq c) := by
  have hall : ∀ m n k, 0 ≤ w2 c m n k := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro n k
      match m with
      | 0 =>
        simp only [w2]
        split_ifs <;> norm_num
      | 1 =>
        simp only [w2]
        have h1 : 0 ≤ (if k = n + 1 then w1 c n else 0) := by
          split_ifs
          · exact le_of_lt (w9 hc n)
          · exact le_refl 0
        have h2 : 0 ≤ (match n with | 0 => (0 : ℝ) | n' + 1 => if k = n' then w7 c n' else 0) := by
          cases n with
          | zero => exact le_refl 0
          | succ n' =>
            dsimp only
            split_ifs
            · exact le_of_lt (dCoeff_pos hc n')
            · exact le_refl 0
        linarith
      | m' + 2 =>
        by_cases hnm : n < m' + 2
        · rw [w16 hc]
          exact ih n hnm (m' + 2) k
        · push Not at hnm
          have hih : ∀ r s, s < m' + 2 → 0 ≤ w2 c r s k := fun r s hs => by
            rw [w16 hc]
            exact ih s hs r k
          have hN : 1 ≤ n / 2 := by omega
          have hpair := nonneg_pair_of_chainSeq hc (2 * (n / 2)) (by omega)
            (hchain (n / 2) hN) k (m' + 2) (by omega) (by omega) hih
          rw [w16 hc]
          by_cases hpar : n % 2 = 0
          · have hn_eq : n = 2 * (n / 2) := by omega
            rw [hn_eq]; exact hpair.1
          · have hn_eq : n = 2 * (n / 2) + 1 := by omega
            rw [hn_eq]; exact hpair.2
  intro m n
  refine ⟨fun k => w2 c m n k.val, fun k => hall m n k.val, ?_⟩
  rw [w17 hc m n, ← Fin.sum_univ_eq_sum_range]

private lemma nonneg_of_odd_chainSeq {c : ℕ → ℝ} (hc : ∀ n, 1 ≤ n → 0 < c n ∧ c n < 1)
    (hchain : ∀ N, 1 ≤ N → HasChainSeq (w5 c) (2 * N - 1)) :
    NonnegativeLinearization (polySeq c) := by
  have hall : ∀ m n k, 0 ≤ w2 c m n k := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro n k
      match m with
      | 0 =>
        simp only [w2]
        split_ifs <;> norm_num
      | m' + 1 =>
        by_cases hnm : n < m' + 1
        · rw [w16 hc]
          exact ih n hnm (m' + 1) k
        · push Not at hnm
          have hih : ∀ r s, s < m' + 1 → 0 ≤ w2 c r s k := fun r s hs => by
            rw [w16 hc]
            exact ih s hs r k
          let N := (n + 1) / 2
          have hN : 1 ≤ N := by omega
          have hpair := nonneg_pair_of_chainSeq hc (2 * N - 1) (by omega)
            (hchain N hN) k (m' + 1) (by omega) (by omega) hih
          rw [w16 hc]
          by_cases hpar : n % 2 = 1
          · have hn_eq : n = 2 * N - 1 := by omega
            rw [hn_eq]; exact hpair.1
          · have hn_eq : n = 2 * N - 1 + 1 := by omega
            rw [hn_eq]; exact hpair.2
  intro m n
  refine ⟨fun k => w2 c m n k.val, fun k => hall m n k.val, ?_⟩
  rw [w17 hc m n, ← Fin.sum_univ_eq_sum_range]

/-! ### Part 3: Kahler–Obermaier Lemmas 3.1–3.3 and sqrt-free rational chain sequences -/

private lemma s1_lt_half {s : ℕ → ℝ}
    (hs : ∀ n, 1 ≤ n → 0 < s n ∧ s n < 1)
    (h21 : s 2 < 1 - s 1 / (1 - s 1)) : s 1 < 1 / 2 := by
  have h1 := hs 1 (by omega)
  have h2 := hs 2 (by omega)
  have hdenom : 0 < 1 - s 1 := by linarith
  have hlt : s 1 / (1 - s 1) < 1 := by linarith
  have : s 1 < 1 - s 1 := (div_lt_one hdenom).mp hlt
  linarith

private lemma w11 {s : ℕ → ℝ}
    (hs : ∀ n, 1 ≤ n → 0 < s n ∧ s n < 1)
    (h22 : ∀ n, 3 ≤ n → s n ≤ s (n - 2) / 2 - 2 * s (n - 1)) :
    ∀ n, 1 ≤ n → s (n + 1) < s n / 4 := by
  intro n hn
  have hpos := (hs (n + 2) (by omega)).1
  have hle := h22 (n + 2) (by omega)
  have heq1 : n + 2 - 2 = n := by omega
  have heq2 : n + 2 - 1 = n + 1 := by omega
  rw [heq1, heq2] at hle
  linarith

private lemma s_strictAnti {s : ℕ → ℝ}
    (hs : ∀ n, 1 ≤ n → 0 < s n ∧ s n < 1)
    (h22 : ∀ n, 3 ≤ n → s n ≤ s (n - 2) / 2 - 2 * s (n - 1)) :
    ∀ {m n}, 1 ≤ m → m < n → s n < s m := by
  intro m n hm hmn
  induction n with
  | zero => omega
  | succ k ih =>
    have hstep := w11 hs h22 k (by omega)
    have hpos := (hs k (by omega)).1
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
    · exact lt_trans (by linarith) (ih hlt)
    · linarith

private lemma lemma31_eq32 {s : ℕ → ℝ}
    (hs : ∀ n, 1 ≤ n → 0 < s n ∧ s n < 1)
    (h21 : s 2 < 1 - s 1 / (1 - s 1))
    (h22 : ∀ n, 3 ≤ n → s n ≤ s (n - 2) / 2 - 2 * s (n - 1)) :
    (1 - s 3) * (1 - s 2) ^ 2 > (1 - s 1) + s 2 * s 1 := by
  have hs1_half : s 1 < 1 / 2 := s1_lt_half hs h21
  have hs2_lt : s 2 < s 1 / 4 := w11 hs h22 1 (by omega)
  have hs3_le : s 3 ≤ s 1 / 2 - 2 * s 2 := by simpa using h22 3 (by omega)
  have h1 := hs 1 (by omega)
  have h2 := hs 2 (by omega)
  have h3 := hs 3 (by omega)
  -- (1 - s3)(1 - s2)^2 >= (1 - s1/2 + 2 s2)(1 - s2)^2
  -- Difference from (1 - s1) + s1 s2 is (1/2) * (s1 (1 - s2^2) - (6 s2^2 - 4 s2^3))
  have hpoly : 6 * s 2 ^ 2 - 4 * s 2 ^ 3 < s 1 * (1 - s 2 ^ 2) := by
    have h1_mul : 4 * s 2 * (1 - s 2 ^ 2) < s 1 * (1 - s 2 ^ 2) := by
      have : 0 < 1 - s 2 ^ 2 := by nlinarith
      nlinarith
    have h2_lt : s 2 < 2 / 3 := by linarith
    have : 6 * s 2 ^ 2 - 4 * s 2 ^ 3 < 4 * s 2 * (1 - s 2 ^ 2) := by
      have : 4 * s 2 * (1 - s 2 ^ 2) - (6 * s 2 ^ 2 - 4 * s 2 ^ 3) = 2 * s 2 * (2 - 3 * s 2) := by
        ring
      nlinarith
    linarith
  nlinarith [sq_nonneg (1 - s 2)]

private lemma lemma31_eq33 {s : ℕ → ℝ}
    (hs : ∀ n, 1 ≤ n → 0 < s n ∧ s n < 1)
    (h21 : s 2 < 1 - s 1 / (1 - s 1))
    (h22 : ∀ n, 3 ≤ n → s n ≤ s (n - 2) / 2 - 2 * s (n - 1)) :
    (1 - s 4) * (1 - s 3) ^ 2 + s 1 * s 2 * s 3 - s 1 - (1 - s 2) * (1 - s 1) - s 2 * s 3 > 0 := by
  have hs1_half : s 1 < 1 / 2 := s1_lt_half hs h21
  have hs2_lt : s 2 < s 1 / 4 := w11 hs h22 1 (by omega)
  have hs3_lt : s 3 < s 2 / 4 := w11 hs h22 2 (by omega)
  have hs4_le : s 4 ≤ s 2 / 2 - 2 * s 3 := by simpa using h22 4 (by omega)
  have h1 := hs 1 (by omega)
  have h2 := hs 2 (by omega)
  have h3 := hs 3 (by omega)
  have h4 := hs 4 (by omega)
  -- From h21: s1 * (2 - s2) < 1 - s2
  have hs1_ub : s 1 * (2 - s 2) < 1 - s 2 := by
    have hdenom : 0 < 1 - s 1 := by linarith
    have : s 1 / (1 - s 1) < 1 - s 2 := by linarith
    have : s 1 < (1 - s 2) * (1 - s 1) := (div_lt_iff₀ hdenom).mp this
    nlinarith
  -- From Kahler-Obermaier Lemma 3.1 (3.3):
  -- Need 2 s1 s2 (1 - s3) < s2 (1 - s3^2) + 4 s3^3 - 6 s3^2
  -- Multiply by (2 - s2) > 0 and use s1 (2 - s2) < 1 - s2:
  have hquad : 0 < (1 - s 3) ^ 2 * s 2 ^ 2 + (2 * s 3 + 4 * s 3 ^ 2 - 4 * s 3 ^ 3) * s 2 +
      8 * s 3 ^ 3 - 12 * s 3 ^ 2 := by
    have hfactor :
        ((1 - s 3) ^ 2 * s 2 ^ 2 + (2 * s 3 + 4 * s 3 ^ 2 - 4 * s 3 ^ 3) * s 2 +
          8 * s 3 ^ 3 - 12 * s 3 ^ 2) - (12 * s 3 ^ 2 - 8 * s 3 ^ 3) =
        (s 2 - 4 * s 3) *
          ((1 - s 3) ^ 2 * (s 2 + 4 * s 3) + 2 * s 3 + 4 * s 3 ^ 2 - 4 * s 3 ^ 3) := by
      ring
    have hposA : 0 < s 2 - 4 * s 3 := by linarith
    have hposB : 0 < (1 - s 3) ^ 2 * (s 2 + 4 * s 3) + 2 * s 3 + 4 * s 3 ^ 2 - 4 * s 3 ^ 3 := by
      nlinarith [sq_nonneg (1 - s 3)]
    have hposC : 0 < 12 * s 3 ^ 2 - 8 * s 3 ^ 3 := by nlinarith
    nlinarith
  have hkey : 2 * s 1 * s 2 * (1 - s 3) < s 2 * (1 - s 3 ^ 2) + 4 * s 3 ^ 3 - 6 * s 3 ^ 2 := by
    have h2ms2 : 0 < 2 - s 2 := by linarith
    have hmul1 : 2 * s 1 * s 2 * (1 - s 3) * (2 - s 2) <
        2 * (1 - s 2) * s 2 * (1 - s 3) := by
      have : 0 < 2 * s 2 * (1 - s 3) := by nlinarith
      nlinarith
    have hid : (s 2 * (1 - s 3 ^ 2) + 4 * s 3 ^ 3 - 6 * s 3 ^ 2) * (2 - s 2) -
        2 * (1 - s 2) * s 2 * (1 - s 3) =
        (1 - s 3) ^ 2 * s 2 ^ 2 + (2 * s 3 + 4 * s 3 ^ 2 - 4 * s 3 ^ 3) * s 2 +
        8 * s 3 ^ 3 - 12 * s 3 ^ 2 := by
      ring
    nlinarith
  have htarget_id :
      ((1 - (s 2 / 2 - 2 * s 3)) * (1 - s 3) ^ 2 + s 1 * s 2 * s 3 - s 1 -
        (1 - s 2) * (1 - s 1) - s 2 * s 3) =
      (1 / 2) * (s 2 * (1 - s 3 ^ 2) + 4 * s 3 ^ 3 - 6 * s 3 ^ 2 -
        2 * s 1 * s 2 * (1 - s 3)) := by
    ring
  nlinarith [sq_nonneg (1 - s 3)]

private lemma w10 (s : ℕ → ℝ) (n : ℕ) : weight s (2 * n + 1) = 1 - s (2 * n + 1) := by
  simp [weight, Odd]

private lemma w8 (s : ℕ → ℝ) (n : ℕ) : weight s (2 * n) = s (2 * n) := by
  unfold weight
  rw [if_neg]
  intro ⟨k, hk⟩
  omega

private lemma weight_one (s : ℕ → ℝ) : weight s 1 = 1 - s 1 := w10 s 0
private lemma weight_two (s : ℕ → ℝ) : weight s 2 = s 2 := w8 s 1
private lemma weight_three (s : ℕ → ℝ) : weight s 3 = 1 - s 3 := w10 s 1
private lemma weight_four (s : ℕ → ℝ) : weight s 4 = s 4 := w8 s 2

private lemma weight_bounds {s : ℕ → ℝ} (hs : ∀ n, 1 ≤ n → 0 < s n ∧ s n < 1) :
    ∀ n, 1 ≤ n → 0 < weight s n ∧ weight s n < 1 := by
  intro n hn
  unfold weight
  split_ifs
  · constructor <;> linarith [(hs n hn).1, (hs n hn).2]
  · exact hs n hn

private lemma compl_weight_bounds {s : ℕ → ℝ} (hs : ∀ n, 1 ≤ n → 0 < s n ∧ s n < 1) :
    ∀ n, 1 ≤ n → 0 < (1 - weight s n) ∧ (1 - weight s n) < 1 := by
  intro n hn
  have h := weight_bounds hs n hn
  constructor <;> linarith

/-! #### Monotonicity & Lemma 3.3 for `P` (with `c = weight s`) -/

private lemma thetaSq_P_even_strictMono {s : ℕ → ℝ}
    (hs : ∀ n, 1 ≤ n → 0 < s n ∧ s n < 1)
    (h21 : s 2 < 1 - s 1 / (1 - s 1))
    (h22 : ∀ n, 3 ≤ n → s n ≤ s (n - 2) / 2 - 2 * s (n - 1)) :
    ∀ {m n}, m < n → w5 (weight s) (2 * m) < w5 (weight s) (2 * n) := by
  have hstep : ∀ k, w5 (weight s) (2 * k) < w5 (weight s) (2 * (k + 1)) := by
    intro k
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.mul_one, w5, aCoeff_zero, one_mul, w7,
        w3, show (0 : ℕ) + 1 = 1 from rfl, show (2 : ℕ) + 1 = 3 from rfl]
      rw [weight_one, weight_two, weight_three]
      have h32 := lemma31_eq32 hs h21 h22
      have h1 := hs 1 (by omega)
      have h2 := hs 2 (by omega)
      have h3 := hs 3 (by omega)
      nlinarith
    | succ k' =>
      simp only [w5, w7]
      have he3 : 2 * (k' + 1 + 1) = 2 * (k' + 2) := by omega
      have he4 : 2 * (k' + 1 + 1) + 1 = 2 * (k' + 2) + 1 := by omega
      rw [he3, he4]
      rw [show (2 * (k' + 1) : ℕ) = (2 * k' + 1) + 1 by omega, w3]
      rw [show (2 * (k' + 2) : ℕ) = (2 * k' + 3) + 1 by omega, w3]
      rw [show (2 * k' + 1) + 1 = 2 * (k' + 1) by omega,
          show (2 * k' + 3) + 1 = 2 * (k' + 2) by omega]
      rw [w8, w10, w8, w10]
      have hlt1 : s (2 * (k' + 2)) < s (2 * (k' + 1)) := s_strictAnti hs h22 (by omega) (by omega)
      have hlt2 : s (2 * (k' + 2) + 1) < s (2 * (k' + 1) + 1) :=
        s_strictAnti hs h22 (by omega) (by omega)
      have hb1 := hs (2 * (k' + 1)) (by omega)
      have hb2 := hs (2 * (k' + 1) + 1) (by omega)
      have hb3 := hs (2 * (k' + 2)) (by omega)
      have hb4 := hs (2 * (k' + 2) + 1) (by omega)
      nlinarith
  intro m n hmn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
    · exact lt_trans (ih hlt) (hstep k)
    · exact hstep m

private lemma lemma33_P {s : ℕ → ℝ}
    (hs : ∀ n, 1 ≤ n → 0 < s n ∧ s n < 1)
    (h22 : ∀ n, 3 ≤ n → s n ≤ s (n - 2) / 2 - 2 * s (n - 1))
    (N n : ℕ) (hN : 2 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N - 1) :
    let c := weight s
    let θ := w5 c
    (1 - θ (2 * N) * w1 c (2 * n + 2)) * θ (2 * n) <
      θ (2 * N) * w1 c (2 * n) *
        (θ (2 * N) - (θ (2 * N)) ^ 2 * w1 c (2 * n + 2) - θ (2 * n + 1)) ∧
    θ (2 * n) < (θ (2 * N)) ^ 2 * w1 c (2 * n) := by
  intro c θ
  -- Step 1: 2 c(2k+2) + c(2k+1) is strictly increasing in k >= 1
  have hmono : ∀ k, 1 ≤ k →
      2 * c (2 * k + 2) + c (2 * k + 1) < 2 * c (2 * (k + 1) + 2) + c (2 * (k + 1) + 1) := by
    intro k hk
    dsimp only [c]
    rw [show 2 * k + 2 = 2 * (k + 1) by omega,
        show 2 * (k + 1) + 2 = 2 * (k + 2) by omega,
        show 2 * (k + 1) + 1 = 2 * (k + 1) + 1 by omega,
        w8, w10, w8, w10]
    have hle := h22 (2 * k + 3) (by omega)
    have he1 : 2 * k + 3 - 2 = 2 * k + 1 := by omega
    have he2 : 2 * k + 3 - 1 = 2 * (k + 1) := by omega
    have he3 : 2 * k + 3 = 2 * (k + 1) + 1 := by omega
    rw [he1, he2, he3] at hle
    have hpos := (hs (2 * (k + 2)) (by omega)).1
    have hpos0 := (hs (2 * k + 1) (by omega)).1
    linarith
  have hchain_le : ∀ a b, 1 ≤ a → a ≤ b →
      2 * c (2 * a + 2) + c (2 * a + 1) ≤ 2 * c (2 * b + 2) + c (2 * b + 1) := by
    intro a b ha hab
    induction b with
    | zero => omega
    | succ k ih =>
      rcases Nat.le_succ_iff_eq_or_le.mp hab with rfl | hle
      · exact le_refl _
      · exact le_trans (ih hle) (le_of_lt (hmono k (by omega)))
  have hle_N : 2 * c (2 * n + 2) + c (2 * n + 1) ≤ 2 * c (2 * N) + c (2 * N - 1) := by
    have h := hchain_le n (N - 1) hn1 hnN
    have he1 : 2 * (N - 1) + 2 = 2 * N := by omega
    have he2 : 2 * (N - 1) + 1 = 2 * N - 1 := by omega
    rw [he1, he2] at h
    exact h
  -- Step 2: (θ (2 N))^2 > 2 c (2 N) + c (2 N - 1)
  have hθN_eq : θ (2 * N) = c (2 * N + 1) * (1 - c (2 * N)) := by
    have h2N : 2 * N = (2 * N - 1) + 1 := by omega
    dsimp only [θ, w5, w7]
    rw [h2N, w3, ← h2N]
    ring
  have h38_rhs : 2 * c (2 * N) + c (2 * N - 1) < (θ (2 * N)) ^ 2 := by
    rw [hθN_eq]
    dsimp only [c]
    have h2Nm1 : 2 * N - 1 = 2 * (N - 1) + 1 := by omega
    rw [h2Nm1, w10, w10, w8]
    have hle := h22 (2 * N + 1) (by omega)
    have he1 : 2 * N + 1 - 2 = 2 * (N - 1) + 1 := by omega
    have he2 : 2 * N + 1 - 1 = 2 * N := by omega
    rw [he1, he2] at hle
    have hb1 := hs (2 * (N - 1) + 1) (by omega)
    have hb2 := hs (2 * N) (by omega)
    have hb3 := hs (2 * N + 1) (by omega)
    have hsq1 : 1 - 2 * s (2 * N + 1) < (1 - s (2 * N + 1)) ^ 2 := by nlinarith
    have hsq2 : 1 - 2 * s (2 * N) < (1 - s (2 * N)) ^ 2 := by nlinarith
    have hpos1 : 0 < 1 - 2 * s (2 * N + 1) := by
      have : s (2 * N + 1) < s (2 * N) / 4 := w11 hs h22 (2 * N) (by omega)
      linarith
    have hpos2 : 0 < 1 - 2 * s (2 * N) := by
      have : s (2 * N) < s (2 * (N - 1) + 1) / 4 := by
        have := w11 hs h22 (2 * (N - 1) + 1) (by omega)
        rwa [show 2 * (N - 1) + 1 + 1 = 2 * N by omega] at this
      linarith
    have hprod : (1 - 2 * s (2 * N + 1)) * (1 - 2 * s (2 * N)) <
        (1 - s (2 * N + 1)) ^ 2 * (1 - s (2 * N)) ^ 2 := by
      nlinarith
    nlinarith
  have h38 : 2 * c (2 * n + 2) + c (2 * n + 1) < (θ (2 * N)) ^ 2 := lt_of_le_of_lt hle_N h38_rhs
  have hc_b := weight_bounds hs
  have hθN_lt1 : θ (2 * N) < 1 := by
    rw [hθN_eq]
    have h1 := hc_b (2 * N + 1) (by omega)
    have h2 := hc_b (2 * N) (by omega)
    nlinarith
  have hθN_pos : 0 < θ (2 * N) := w4 hc_b (2 * N)
  have ha2n_pos : 0 < w1 c (2 * n) := w9 hc_b (2 * n)
  have h39 : (θ (2 * N) + (θ (2 * N)) ^ 2) * c (2 * n + 2) + c (2 * n + 1) < (θ (2 * N)) ^ 2 := by
    have hc2n2_pos : 0 < c (2 * n + 2) := (hc_b (2 * n + 2) (by omega)).1
    have hlt2 : θ (2 * N) + (θ (2 * N)) ^ 2 < 2 := by nlinarith
    nlinarith
  -- Express θ (2n), θ (2n+1), w1 c (2n+2) in terms of c and w1 c (2n)
  have hθ2n : θ (2 * n) = w1 c (2 * n) * c (2 * n + 1) := rfl
  have hθ2n1 : θ (2 * n + 1) = (1 - c (2 * n + 1)) * c (2 * n + 2) := by
    dsimp only [θ, w5, w7]; rw [w3]
  have ha2n2 : w1 c (2 * n + 2) = 1 - c (2 * n + 2) := by
    have : 2 * n + 2 = (2 * n + 1) + 1 := by omega
    rw [this, w3]
  constructor
  · rw [hθ2n, hθ2n1, ha2n2]
    have hid :
        θ (2 * N) * w1 c (2 * n) *
          (θ (2 * N) - (θ (2 * N)) ^ 2 * (1 - c (2 * n + 2)) -
            (1 - c (2 * n + 1)) * c (2 * n + 2)) -
        (1 - θ (2 * N) * (1 - c (2 * n + 2))) * (w1 c (2 * n) * c (2 * n + 1)) =
        (1 - θ (2 * N)) * w1 c (2 * n) *
          ((θ (2 * N)) ^ 2 - (θ (2 * N) + (θ (2 * N)) ^ 2) * c (2 * n + 2) - c (2 * n + 1)) := by
      ring
    have hpos_rhs : 0 < (1 - θ (2 * N)) * w1 c (2 * n) *
        ((θ (2 * N)) ^ 2 - (θ (2 * N) + (θ (2 * N)) ^ 2) * c (2 * n + 2) - c (2 * n + 1)) :=
      mul_pos (mul_pos (by linarith) ha2n_pos) (by linarith)
    linarith
  · rw [hθ2n]
    have hc2n2_pos : 0 < c (2 * n + 2) := (hc_b (2 * n + 2) (by omega)).1
    nlinarith

private noncomputable def uSeq (θ : ℕ → ℝ) (K : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => 1 - (θ j / θ K) / uSeq θ K j

private lemma uSeq_two_step {T θ0 θ1 a0 a1 u0 : ℝ}
    (hT0 : 0 < T) (hT1 : T < 1) (hθ0 : 0 < θ0) (hθ1 : 0 < θ1)
    (ha0 : 0 < a0) (ha1_lt : a1 < 1)
    (hu0 : T * a0 < u0)
    (h34 : (1 - T * a1) * θ0 < T * a0 * (T - T ^ 2 * a1 - θ1))
    (h35 : θ0 < T ^ 2 * a0) :
    let u1 := 1 - (θ0 / T) / u0
    let u2 := 1 - (θ1 / T) / u1
    T * a1 < u2 ∧ u2 < 1 ∧ 0 < u1 ∧ u1 < 1 := by
  intro u1 u2
  have hu0_pos : 0 < u0 := lt_trans (mul_pos hT0 ha0) hu0
  have hden_pos : 0 < T * u0 - θ0 := by nlinarith
  have hu1_eq : u1 = (T * u0 - θ0) / (T * u0) := by
    dsimp only [u1]
    have hne1 : T ≠ 0 := ne_of_gt hT0
    have hne2 : u0 ≠ 0 := ne_of_gt hu0_pos
    field_simp
  have hu1_pos : 0 < u1 := by rw [hu1_eq]; exact div_pos hden_pos (mul_pos hT0 hu0_pos)
  have hu1_lt1 : u1 < 1 := by
    dsimp only [u1]
    linarith [div_pos (div_pos hθ0 hT0) hu0_pos]
  have hu2_eq : u2 = 1 - θ1 * u0 / (T * u0 - θ0) := by
    dsimp only [u2]
    rw [hu1_eq]
    have hne1 : T ≠ 0 := ne_of_gt hT0
    have hne2 : u0 ≠ 0 := ne_of_gt hu0_pos
    have hne3 : T * u0 - θ0 ≠ 0 := ne_of_gt hden_pos
    field_simp
  have hu2_lt1 : u2 < 1 := by
    rw [hu2_eq]
    linarith [div_pos (mul_pos hθ1 hu0_pos) hden_pos]
  have hu2_gt : T * a1 < u2 := by
    rw [hu2_eq]
    have hpos_coef : 0 < T - T ^ 2 * a1 - θ1 := by
      have hLHS_pos : 0 < (1 - T * a1) * θ0 := mul_pos (by nlinarith) hθ0
      have hmul_pos : 0 < T * a0 := mul_pos hT0 ha0
      nlinarith
    have hkey : (1 - T * a1) * θ0 < u0 * (T - T ^ 2 * a1 - θ1) := by nlinarith
    have hdiv_lt : θ1 * u0 / (T * u0 - θ0) < 1 - T * a1 := by
      rw [div_lt_iff₀ hden_pos]
      nlinarith
    linarith
  exact ⟨hu2_gt, hu2_lt1, hu1_pos, hu1_lt1⟩

private lemma P_has_even_chainSeq {s : ℕ → ℝ}
    (hs : ∀ n, 1 ≤ n → 0 < s n ∧ s n < 1)
    (h21 : s 2 < 1 - s 1 / (1 - s 1))
    (h22 : ∀ n, 3 ≤ n → s n ≤ s (n - 2) / 2 - 2 * s (n - 1)) :
    ∀ N, 1 ≤ N → HasChainSeq (w5 (weight s)) (2 * N) := by
  intro N hN
  let c := weight s
  let θ := w5 c
  have hc_b := weight_bounds hs
  have hθK_pos : 0 < θ (2 * N) := w4 hc_b (2 * N)
  have hθK_lt1 : θ (2 * N) < 1 := by
    have h2N : 2 * N = (2 * N - 1) + 1 := by omega
    dsimp only [θ, w5, w7]
    rw [h2N, w3, ← h2N]
    have hb1 := hc_b (2 * N) (by omega)
    have hb2 := hc_b (2 * N + 1) (by omega)
    nlinarith
  let u : ℕ → ℝ := uSeq θ (2 * N)
  have hu0 : u 0 = 1 := rfl
  have hu_step : ∀ j, u (j + 1) = 1 - (θ j / θ (2 * N)) / u j := fun _ => rfl
  have hinv : ∀ n, 1 ≤ n → n ≤ N →
      θ (2 * N) * w1 c (2 * n) < u (2 * n) ∧ u (2 * n) < 1 ∧
      0 < u (2 * n - 1) ∧ u (2 * n - 1) < 1 := by
    intro n hn1 hnN
    induction n with
    | zero => omega
    | succ n' ihn =>
      cases n' with
      | zero =>
        simp only [show 2 - 1 = 1 from rfl]
        have hθ0_lt : θ 0 < θ (2 * N) := by
          simpa using thetaSq_P_even_strictMono hs h21 h22 (show 0 < N by omega)
        have hθ0_pos : 0 < θ 0 := w4 hc_b 0
        have hθ1_pos : 0 < θ 1 := w4 hc_b 1
        have hu1_eq : u 1 = 1 - θ 0 / θ (2 * N) := by
          change u (0 + 1) = _; rw [hu_step 0, hu0, div_one]
        have hu1_pos : 0 < u 1 := by
          rw [hu1_eq, sub_pos, div_lt_one hθK_pos]
          exact hθ0_lt
        have hu1_lt1 : u 1 < 1 := by
          rw [hu1_eq]
          linarith [div_pos hθ0_pos hθK_pos]
        have hu2_eq : u 2 = 1 - θ 1 / (θ (2 * N) - θ 0) := by
          change u (1 + 1) = _; rw [hu_step 1, hu1_eq]
          have hne1 : θ (2 * N) ≠ 0 := ne_of_gt hθK_pos
          have hne2 : θ (2 * N) - θ 0 ≠ 0 := ne_of_gt (by linarith)
          field_simp
        have hu2_lt1 : u 2 < 1 := by
          rw [hu2_eq]
          have : 0 < θ 1 / (θ (2 * N) - θ 0) := div_pos hθ1_pos (by linarith)
          linarith
        have hθ2_le : θ 2 ≤ θ (2 * N) := by
          rcases Nat.eq_or_lt_of_le hN with rfl | hlt
          · exact le_refl _
          · exact le_of_lt (thetaSq_P_even_strictMono hs h21 h22 hlt)
        have hnum_pos : 0 < θ (2 * N) * w1 c 2 - c 1 - c 2 * w1 c 1 := by
          have ha2_pos : 0 < w1 c 2 := w9 hc_b 2
          have hstep1 : θ 2 * w1 c 2 ≤ θ (2 * N) * w1 c 2 := by nlinarith
          have hstep2 : 0 < θ 2 * w1 c 2 - c 1 - c 2 * w1 c 1 := by
            have hθ2_eq : θ 2 = (1 - s 2) * (1 - s 3) := by
              dsimp only [θ, w5, w7, c]
              rw [show (2 : ℕ) = 1 + 1 from rfl, w3, show (1 + 1 : ℕ) = 2 from rfl,
                  show (2 + 1 : ℕ) = 3 from rfl, weight_two, weight_three]
            have ha2_eq : w1 c 2 = 1 - s 2 := by
              dsimp only [c]
              rw [show (2 : ℕ) = 1 + 1 from rfl, w3, show (1 + 1 : ℕ) = 2 from rfl,
                  weight_two]
            have hc1_eq : c 1 = 1 - s 1 := weight_one s
            have hc2_eq : c 2 = s 2 := weight_two s
            have ha1_eq : w1 c 1 = s 1 := by
              rw [w3, hc1_eq]; ring
            rw [hθ2_eq, ha2_eq, hc1_eq, hc2_eq, ha1_eq]
            have := lemma31_eq32 hs h21 h22
            nlinarith
          linarith
        have hu2_gt : θ (2 * N) * w1 c 2 < u 2 := by
          rw [hu2_eq]
          have hden : 0 < θ (2 * N) - θ 0 := by linarith
          have hθ0_val : θ 0 = c 1 := by simp [θ, w5, aCoeff_zero, w7]
          have hθ1_val : θ 1 = w1 c 1 * c 2 := rfl
          have ha1_val : w1 c 1 = 1 - c 1 := by
            rw [show (1 : ℕ) = 0 + 1 from rfl, w3]
          have ha2_val : w1 c 2 = 1 - c 2 := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, w3]
          have hdiff :
              (1 - θ 1 / (θ (2 * N) - θ 0)) - θ (2 * N) * w1 c 2 =
                (1 - θ (2 * N)) * (θ (2 * N) * w1 c 2 - c 1 - c 2 * w1 c 1) /
                  (θ (2 * N) - θ 0) := by
            have hne : θ (2 * N) - θ 0 ≠ 0 := ne_of_gt hden
            field_simp
            rw [hθ0_val, hθ1_val, ha1_val, ha2_val]
            ring
          have hpos : 0 < (1 - θ (2 * N)) * (θ (2 * N) * w1 c 2 - c 1 - c 2 * w1 c 1) /
              (θ (2 * N) - θ 0) :=
            div_pos (mul_pos (by linarith) hnum_pos) hden
          linarith
        exact ⟨hu2_gt, hu2_lt1, hu1_pos, hu1_lt1⟩
      | succ n'' =>
        let m := n'' + 1
        have hm1 : 1 ≤ m := by omega
        have hmN : m ≤ N - 1 := by omega
        have hprev := ihn hm1 (by omega)
        have h33 := lemma33_P hs h22 N m (by omega) hm1 hmN
        dsimp only at h33
        have hidx1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        have hidx2 : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [hidx1, hidx2]
        have ha1_lt : w1 c (2 * m + 2) < 1 := by
          rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, w3]
          linarith [(hc_b (2 * m + 2) (by omega)).1]
        exact uSeq_two_step hθK_pos hθK_lt1 (w4 hc_b (2 * m))
          (w4 hc_b (2 * m + 1)) (w9 hc_b (2 * m))
          ha1_lt hprev.1 h33.1 h33.2
  refine ⟨fun j => 1 - u j, by dsimp; rw [hu0, sub_self], ?_, ?_⟩
  · intro j hj1 hjK
    by_cases hpar : j % 2 = 0
    · have h := hinv (j / 2) (by omega) (by omega)
      have hj_eq : 2 * (j / 2) = j := by omega
      rw [hj_eq] at h
      have hu_pos : 0 < u j := lt_trans (mul_pos hθK_pos (w9 hc_b j)) h.1
      constructor <;> linarith [h.2.1]
    · have h := hinv ((j + 1) / 2) (by omega) (by omega)
      have hj_eq : 2 * ((j + 1) / 2) - 1 = j := by omega
      rw [hj_eq] at h
      constructor <;> linarith [h.2.2.1, h.2.2.2]
  · intro j hjK
    have huj_pos : 0 < u j := by
      cases j with
      | zero => rw [hu0]; exact one_pos
      | succ j' =>
        by_cases hpar : (j' + 1) % 2 = 0
        · have h := hinv ((j' + 1) / 2) (by omega) (by omega)
          have hj_eq : 2 * ((j' + 1) / 2) = j' + 1 := by omega
          rw [hj_eq] at h
          exact lt_trans (mul_pos hθK_pos (w9 hc_b (j' + 1))) h.1
        · have h := hinv ((j' + 2) / 2) (by omega) (by omega)
          have hj_eq : 2 * ((j' + 2) / 2) - 1 = j' + 1 := by omega
          rw [hj_eq] at h
          exact h.2.2.1
    have hne1 : θ (2 * N) ≠ 0 := ne_of_gt hθK_pos
    have hne2 : u j ≠ 0 := ne_of_gt huj_pos
    change θ j = θ (2 * N) * (1 - (1 - u j)) * (1 - u (j + 1))
    rw [hu_step j]
    field_simp
    ring

/-! #### Monotonicity & Lemma 3.3 for `Q` (with `ct = fun n => 1 - weight s n`) -/

private lemma thetaSq_Q_odd_strictMono {s : ℕ → ℝ}
    (hs : ∀ n, 1 ≤ n → 0 < s n ∧ s n < 1)
    (h22 : ∀ n, 3 ≤ n → s n ≤ s (n - 2) / 2 - 2 * s (n - 1)) :
    ∀ {m n}, 1 ≤ m → m < n →
      w5 (fun k => 1 - weight s k) (2 * m - 1) <
      w5 (fun k => 1 - weight s k) (2 * n - 1) := by
  have hstep : ∀ k, 1 ≤ k →
      w5 (fun j => 1 - weight s j) (2 * k - 1) <
      w5 (fun j => 1 - weight s j) (2 * (k + 1) - 1) := by
    intro k hk
    dsimp only [w5, w7]
    have h1 : 2 * k - 1 = (2 * (k - 1)) + 1 := by omega
    have h2 : 2 * (k + 1) - 1 = (2 * k) + 1 := by omega
    rw [h1, h2, w3, w3]
    have h1' : 2 * (k - 1) + 1 = 2 * (k - 1) + 1 := rfl
    have h1'' : 2 * (k - 1) + 1 + 1 = 2 * k := by omega
    have h2'' : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h1'', h2'', w10, w8, w10, w8]
    have hlt1 : s (2 * k + 1) < s (2 * (k - 1) + 1) := s_strictAnti hs h22 (by omega) (by omega)
    have hlt2 : s (2 * (k + 1)) < s (2 * k) := s_strictAnti hs h22 (by omega) (by omega)
    have hb1 := hs (2 * (k - 1) + 1) (by omega)
    have hb2 := hs (2 * k) (by omega)
    have hb3 := hs (2 * k + 1) (by omega)
    have hb4 := hs (2 * (k + 1)) (by omega)
    nlinarith
  intro m n hm hmn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
    · exact lt_trans (ih hlt) (hstep k (by omega))
    · exact hstep m hm

private lemma lemma33_Q {s : ℕ → ℝ}
    (hs : ∀ n, 1 ≤ n → 0 < s n ∧ s n < 1)
    (h22 : ∀ n, 3 ≤ n → s n ≤ s (n - 2) / 2 - 2 * s (n - 1))
    (N n : ℕ) (hN : 3 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N - 2) :
    let ct : ℕ → ℝ := fun k => 1 - weight s k
    let θt := w5 ct
    (1 - θt (2 * N - 1) * w1 ct (2 * n + 3)) * θt (2 * n + 1) <
      θt (2 * N - 1) * w1 ct (2 * n + 1) *
        (θt (2 * N - 1) - (θt (2 * N - 1)) ^ 2 * w1 ct (2 * n + 3) - θt (2 * n + 2)) ∧
    θt (2 * n + 1) < (θt (2 * N - 1)) ^ 2 * w1 ct (2 * n + 1) := by
  intro ct θt
  -- Note: ct k = a_k (in Kahler-Obermaier) and w1 ct k = c_k (for k >= 1)!
  -- Specifically, for odd k = 2j+1: ct(2j+1) = s(2j+1), w1 ct(2j+1) = 1 - s(2j+1).
  -- For even k = 2j: ct(2j) = 1 - s(2j), w1 ct(2j) = s(2j).
  have hmono : ∀ k, 1 ≤ k →
      2 * ct (2 * k + 3) + ct (2 * k + 2) <
      2 * ct (2 * (k + 1) + 3) + ct (2 * (k + 1) + 2) := by
    intro k hk
    dsimp only [ct]
    rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega,
        show 2 * k + 2 = 2 * (k + 1) by omega,
        show 2 * (k + 1) + 3 = 2 * (k + 2) + 1 by omega,
        show 2 * (k + 1) + 2 = 2 * (k + 2) by omega,
        w10, w8, w10, w8]
    have hle := h22 (2 * (k + 2)) (by omega)
    have he1 : 2 * (k + 2) - 2 = 2 * (k + 1) := by omega
    have he2 : 2 * (k + 2) - 1 = 2 * (k + 1) + 1 := by omega
    rw [he1, he2] at hle
    have hpos := (hs (2 * (k + 2) + 1) (by omega)).1
    have hpos0 := (hs (2 * (k + 1)) (by omega)).1
    linarith
  have hchain_le : ∀ a b, 1 ≤ a → a ≤ b →
      2 * ct (2 * a + 3) + ct (2 * a + 2) ≤ 2 * ct (2 * b + 3) + ct (2 * b + 2) := by
    intro a b ha hab
    induction b with
    | zero => omega
    | succ k ih =>
      rcases Nat.le_succ_iff_eq_or_le.mp hab with rfl | hle
      · exact le_refl _
      · exact le_trans (ih hle) (le_of_lt (hmono k (by omega)))
  have hle_N : 2 * ct (2 * n + 3) + ct (2 * n + 2) ≤ 2 * ct (2 * N - 1) + ct (2 * N - 2) := by
    have h := hchain_le n (N - 2) hn1 hnN
    have he1 : 2 * (N - 2) + 3 = 2 * N - 1 := by omega
    have he2 : 2 * (N - 2) + 2 = 2 * N - 2 := by omega
    rw [he1, he2] at h
    exact h
  have hθN_eq : θt (2 * N - 1) = ct (2 * N) * (1 - ct (2 * N - 1)) := by
    have h2Nm1 : 2 * N - 1 = (2 * N - 2) + 1 := by omega
    dsimp only [θt, w5, w7]
    rw [h2Nm1, w3, ← h2Nm1, show 2 * N - 1 + 1 = 2 * N by omega]
    ring
  have h310_rhs : 2 * ct (2 * N - 1) + ct (2 * N - 2) < (θt (2 * N - 1)) ^ 2 := by
    rw [hθN_eq]
    dsimp only [ct]
    have h1 : 2 * N - 1 = 2 * (N - 1) + 1 := by omega
    have h2 : 2 * N - 2 = 2 * (N - 1) := by omega
    rw [h1, h2, w10, w8, w8]
    have hle := h22 (2 * N) (by omega)
    have he1 : 2 * N - 2 = 2 * (N - 1) := by omega
    have he2 : 2 * N - 1 = 2 * (N - 1) + 1 := by omega
    rw [he1, he2] at hle
    have hb1 := hs (2 * (N - 1)) (by omega)
    have hb2 := hs (2 * (N - 1) + 1) (by omega)
    have hb3 := hs (2 * N) (by omega)
    have hsq1 : 1 - 2 * s (2 * N) < (1 - s (2 * N)) ^ 2 := by nlinarith
    have hsq2 : 1 - 2 * s (2 * (N - 1) + 1) < (1 - s (2 * (N - 1) + 1)) ^ 2 := by nlinarith
    have hpos1 : 0 < 1 - 2 * s (2 * N) := by
      have := w11 hs h22 (2 * (N - 1) + 1) (by omega)
      rw [show 2 * (N - 1) + 1 + 1 = 2 * N by omega] at this
      linarith
    have hpos2 : 0 < 1 - 2 * s (2 * (N - 1) + 1) := by
      have := w11 hs h22 (2 * (N - 1)) (by omega)
      linarith
    have hprod : (1 - 2 * s (2 * N)) * (1 - 2 * s (2 * (N - 1) + 1)) <
        (1 - s (2 * N)) ^ 2 * (1 - s (2 * (N - 1) + 1)) ^ 2 := by
      nlinarith
    nlinarith
  have h310 : 2 * ct (2 * n + 3) + ct (2 * n + 2) < (θt (2 * N - 1)) ^ 2 :=
    lt_of_le_of_lt hle_N h310_rhs
  have hct_b := compl_weight_bounds hs
  have hθN_lt1 : θt (2 * N - 1) < 1 := by
    rw [hθN_eq]
    have hb1 := hct_b (2 * N) (by omega)
    have hb2 := hct_b (2 * N - 1) (by omega)
    nlinarith
  have hθN_pos : 0 < θt (2 * N - 1) := w4 hct_b (2 * N - 1)
  have ha_pos : 0 < w1 ct (2 * n + 1) := w9 hct_b (2 * n + 1)
  have h311 : (θt (2 * N - 1) + (θt (2 * N - 1)) ^ 2) * ct (2 * n + 3) + ct (2 * n + 2) <
      (θt (2 * N - 1)) ^ 2 := by
    have hpos : 0 < ct (2 * n + 3) := (hct_b (2 * n + 3) (by omega)).1
    have hlt2 : θt (2 * N - 1) + (θt (2 * N - 1)) ^ 2 < 2 := by nlinarith
    nlinarith
  have hθ_odd : θt (2 * n + 1) = w1 ct (2 * n + 1) * ct (2 * n + 2) := rfl
  have hθ_even : θt (2 * n + 2) = (1 - ct (2 * n + 2)) * ct (2 * n + 3) := by
    dsimp only [θt, w5, w7]; rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, w3]
  have ha_next : w1 ct (2 * n + 3) = 1 - ct (2 * n + 3) := by
    rw [show 2 * n + 3 = (2 * n + 2) + 1 by omega, w3]
  constructor
  · rw [hθ_odd, hθ_even, ha_next]
    have hid :
        θt (2 * N - 1) * w1 ct (2 * n + 1) *
          (θt (2 * N - 1) - (θt (2 * N - 1)) ^ 2 * (1 - ct (2 * n + 3)) -
            (1 - ct (2 * n + 2)) * ct (2 * n + 3)) -
        (1 - θt (2 * N - 1) * (1 - ct (2 * n + 3))) * (w1 ct (2 * n + 1) * ct (2 * n + 2)) =
        (1 - θt (2 * N - 1)) * w1 ct (2 * n + 1) *
          ((θt (2 * N - 1)) ^ 2 - (θt (2 * N - 1) + (θt (2 * N - 1)) ^ 2) * ct (2 * n + 3) -
            ct (2 * n + 2)) := by
      ring
    have hpos_rhs : 0 < (1 - θt (2 * N - 1)) * w1 ct (2 * n + 1) *
        ((θt (2 * N - 1)) ^ 2 - (θt (2 * N - 1) + (θt (2 * N - 1)) ^ 2) * ct (2 * n + 3) -
          ct (2 * n + 2)) :=
      mul_pos (mul_pos (by linarith) ha_pos) (by linarith)
    linarith
  · rw [hθ_odd]
    have hpos : 0 < ct (2 * n + 3) := (hct_b (2 * n + 3) (by omega)).1
    nlinarith

private lemma Q_has_odd_chainSeq {s : ℕ → ℝ}
    (hs : ∀ n, 1 ≤ n → 0 < s n ∧ s n < 1)
    (h21 : s 2 < 1 - s 1 / (1 - s 1))
    (h22 : ∀ n, 3 ≤ n → s n ≤ s (n - 2) / 2 - 2 * s (n - 1)) :
    ∀ N, 1 ≤ N → HasChainSeq (w5 (fun k => 1 - weight s k)) (2 * N - 1) := by
  intro N hN
  let ct : ℕ → ℝ := fun k => 1 - weight s k
  let θt := w5 ct
  have hct_b := compl_weight_bounds hs
  have hθK_pos : 0 < θt (2 * N - 1) := w4 hct_b (2 * N - 1)
  have hθK_lt1 : θt (2 * N - 1) < 1 := by
    have h2Nm1 : 2 * N - 1 = (2 * N - 2) + 1 := by omega
    dsimp only [θt, w5, w7]
    rw [h2Nm1, w3, ← h2Nm1]
    have hb1 := hct_b (2 * N - 1) (by omega)
    have hb2 := hct_b (2 * N - 1 + 1) (by omega)
    nlinarith
  have hθ0_lt_θ1 : θt 0 < θt 1 := by
    dsimp only [θt, w5, w7, ct]
    rw [aCoeff_zero, one_mul, show (0 : ℕ) + 1 = 1 from rfl,
        show (1 : ℕ) + 1 = 2 from rfl, w3, weight_one, weight_two]
    have h1 := hs 1 (by omega)
    have hden : 0 < 1 - s 1 := by linarith
    have : s 1 / (1 - s 1) < 1 - s 2 := by linarith
    have : s 1 < (1 - s 2) * (1 - s 1) := (div_lt_iff₀ hden).mp this
    nlinarith
  have hθ1_le_θK : θt 1 ≤ θt (2 * N - 1) := by
    rcases Nat.eq_or_lt_of_le hN with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (thetaSq_Q_odd_strictMono hs h22 (by omega) hlt)
  let u : ℕ → ℝ := uSeq θt (2 * N - 1)
  have hu0 : u 0 = 1 := rfl
  have hu_step : ∀ j, u (j + 1) = 1 - (θt j / θt (2 * N - 1)) / u j := fun _ => rfl
  have hu1_eq : u 1 = 1 - θt 0 / θt (2 * N - 1) := by
    change u (0 + 1) = _; rw [hu_step 0, hu0, div_one]
  have hu1_pos : 0 < u 1 := by
    rw [hu1_eq, sub_pos, div_lt_one hθK_pos]
    exact lt_of_lt_of_le hθ0_lt_θ1 hθ1_le_θK
  have hu1_lt1 : u 1 < 1 := by
    rw [hu1_eq]
    linarith [div_pos (w4 hct_b 0) hθK_pos]
  -- Case N = 1 is immediate from hu1_pos, hu1_lt1!
  by_cases hN1 : N = 1
  · subst hN1
    refine ⟨fun j => 1 - u j, by dsimp; rw [hu0, sub_self], ?_, ?_⟩
    · intro j hj1 hjK
      have hj : j = 1 := by omega
      subst hj
      constructor <;> linarith
    · intro j hjK
      have hj : j = 0 := by omega
      subst hj
      change θt 0 = θt 1 * (1 - (1 - u 0)) * (1 - u 1)
      rw [hu0, hu1_eq]
      have hne : θt 1 ≠ 0 := ne_of_gt (w4 hct_b 1)
      field_simp
      ring
  · have hN2 : 2 ≤ N := by omega
    have hθ3_le_θK : θt 3 ≤ θt (2 * N - 1) := by
      rcases Nat.eq_or_lt_of_le hN2 with rfl | hlt
      · exact le_refl _
      · exact le_of_lt (thetaSq_Q_odd_strictMono hs h22 (by omega) hlt)
    have hinv : ∀ n, 1 ≤ n → n ≤ N - 1 →
        θt (2 * N - 1) * w1 ct (2 * n + 1) < u (2 * n + 1) ∧ u (2 * n + 1) < 1 ∧
        0 < u (2 * n) ∧ u (2 * n) < 1 := by
      intro n hn1 hnN
      induction n with
      | zero => omega
      | succ n' ihn =>
        cases n' with
        | zero =>
          simp only [show 2 + 1 = 3 from rfl]
          -- Show θt(2N-1) - θt 0 - θt 1 > 0 using (3.3)
          have h33_val := lemma31_eq33 hs h21 h22
          have hθ0_s : θt 0 = s 1 := by
            dsimp only [θt, w5, w7, ct]
            rw [aCoeff_zero, one_mul, show (0 : ℕ) + 1 = 1 from rfl, weight_one]
            ring
          have hθ1_s : θt 1 = (1 - s 1) * (1 - s 2) := by
            dsimp only [θt, w5, w7, ct]
            rw [show (1 : ℕ) = 0 + 1 from rfl, w3, show (0 : ℕ) + 1 = 1 from rfl,
                show (1 : ℕ) + 1 = 2 from rfl, weight_one, weight_two]
            ring
          have hθ2_s : θt 2 = s 2 * s 3 := by
            dsimp only [θt, w5, w7, ct]
            rw [show (2 : ℕ) = 1 + 1 from rfl, w3, show (1 : ℕ) + 1 = 2 from rfl,
                show (2 : ℕ) + 1 = 3 from rfl, weight_two, weight_three]
            ring
          have hθ3_s : θt 3 = (1 - s 3) * (1 - s 4) := by
            dsimp only [θt, w5, w7, ct]
            rw [show (3 : ℕ) = 2 + 1 from rfl, w3, show (2 : ℕ) + 1 = 3 from rfl,
                show (3 : ℕ) + 1 = 4 from rfl, weight_three, weight_four]
            ring
          have ha3_s : w1 ct 3 = 1 - s 3 := by
            dsimp only [ct]
            rw [show (3 : ℕ) = 2 + 1 from rfl, w3, show (2 : ℕ) + 1 = 3 from rfl,
                weight_three]
            ring
          have hden2_pos : 0 < θt (2 * N - 1) - θt 0 - θt 1 := by
            have h1 := hs 1 (by omega)
            have h2 := hs 2 (by omega)
            have h3 := hs 3 (by omega)
            have h4 := hs 4 (by omega)
            have h3_gt : θt 0 + θt 1 < θt 3 := by
              rw [hθ0_s, hθ1_s, hθ3_s]
              nlinarith
            linarith
          have hu2_eq : u 2 = (θt (2 * N - 1) - θt 0 - θt 1) / (θt (2 * N - 1) - θt 0) := by
            change u (1 + 1) = _; rw [hu_step 1, hu1_eq]
            have hne1 : θt (2 * N - 1) ≠ 0 := ne_of_gt hθK_pos
            have hne2 : θt (2 * N - 1) - θt 0 ≠ 0 := ne_of_gt (by linarith [w4 hct_b 1])
            field_simp
          have hu2_pos : 0 < u 2 := by
            rw [hu2_eq]
            exact div_pos hden2_pos (by linarith [w4 hct_b 1])
          have hu2_lt1 : u 2 < 1 := by
            change u (1 + 1) < 1; rw [hu_step 1]
            have : 0 < (θt 1 / θt (2 * N - 1)) / u 1 :=
              div_pos (div_pos (w4 hct_b 1) hθK_pos) hu1_pos
            linarith
          have hu3_eq :
              u 3 = 1 - θt 2 * (θt (2 * N - 1) - θt 0) /
                (θt (2 * N - 1) * (θt (2 * N - 1) - θt 0 - θt 1)) := by
            change u (2 + 1) = _; rw [hu_step 2, hu2_eq]
            have hne1 : θt (2 * N - 1) ≠ 0 := ne_of_gt hθK_pos
            have hne2 : θt (2 * N - 1) - θt 0 ≠ 0 := ne_of_gt (by linarith [w4 hct_b 1])
            have hne3 : θt (2 * N - 1) - θt 0 - θt 1 ≠ 0 := ne_of_gt hden2_pos
            field_simp
          have hu3_lt1 : u 3 < 1 := by
            rw [hu3_eq]
            have : 0 < θt 2 * (θt (2 * N - 1) - θt 0) /
                (θt (2 * N - 1) * (θt (2 * N - 1) - θt 0 - θt 1)) :=
              div_pos (mul_pos (w4 hct_b 2) (by linarith [w4 hct_b 1]))
                (mul_pos hθK_pos hden2_pos)
            linarith
          have hu3_gt : θt (2 * N - 1) * w1 ct 3 < u 3 := by
            rw [hu3_eq]
            have hden3 : 0 < θt (2 * N - 1) * (θt (2 * N - 1) - θt 0 - θt 1) :=
              mul_pos hθK_pos hden2_pos
            have hcore_pos : 0 < w1 ct 3 * θt (2 * N - 1) + θt 0 * θt 2 - θt 0 - θt 1 - θt 2 := by
              have ha3_pos : 0 < w1 ct 3 := w9 hct_b 3
              have hmono3 : w1 ct 3 * θt 3 ≤ w1 ct 3 * θt (2 * N - 1) := by nlinarith
              have hbase : 0 < w1 ct 3 * θt 3 + θt 0 * θt 2 - θt 0 - θt 1 - θt 2 := by
                rw [ha3_s, hθ3_s, hθ0_s, hθ1_s, hθ2_s]
                linarith
              linarith
            have hdiff :
                (1 - θt 2 * (θt (2 * N - 1) - θt 0) /
                  (θt (2 * N - 1) * (θt (2 * N - 1) - θt 0 - θt 1))) -
                  θt (2 * N - 1) * w1 ct 3 =
                (1 - θt (2 * N - 1)) *
                  (θt (2 * N - 1) * (w1 ct 3 * θt (2 * N - 1) + θt 0 * θt 2 - θt 0 - θt 1 - θt 2) +
                    θt 0 * θt 2) /
                  (θt (2 * N - 1) * (θt (2 * N - 1) - θt 0 - θt 1)) := by
              have hne : θt (2 * N - 1) * (θt (2 * N - 1) - θt 0 - θt 1) ≠ 0 := ne_of_gt hden3
              -- Also note θt 0 + θt 1 + θt 2 + ... wait: check exact identity!
              -- LHS * den = θt(2N-1)(θt(2N-1)-θt0-θt1) - θt2(θt(2N-1)-θt0) - θt(2N-1)^2 a3 (θt(2N-1)-θt0-θt1)
              -- Need a3 = 1 - ct 3? Wait: check with ct 3 and θt 2 = w1 ct 2 * ct 3!
              -- WAIT: check if (θt0 * θt2) vs (a1 a3 c2)!
              -- In Kahler-Obermaier: a1 = s1 = θt 0, a3 = s3, c2 = s2, so a1 * a3 * c2 = s1 * s2 * s3 = θt 0 * θt 2!!
              -- And c3 = 1 - s3 = w1 ct 3!
              -- Let's check: does a3 * (θt0 + θt1) = θt0 * θt2? NO! Check algebra!
              -- Wait: K-O has:
              -- t4 - α~^3 c3 = (1 - α~^2) * (α~^2 (c3 α~^2 + a1 a3 c2 - a1 - a2 c1 - a3 c2) + a1 a3 c2) / (α~ (α~^2 - α~1^2 - α~2^2))!
              -- Wait: expand numerator of K-O divided by α~:
              -- Let X = θt(2N-1) = α~^2!
              -- (1 - X) * (X * (c3 X + θt0 θt2 - θt0 - θt1 - θt2) + θt0 θt2)
              -- vs X*(X - θt0 - θt1) - θt2*(X - θt0) - c3*X^2*(X - θt0 - θt1)!
              -- Check coefficient of X^2:
              --   K-O:  1*(c3*(-1)?) Wait: c3 X^2 - c3 X^3 + (1 - X)(X(θt0 θt2 - θt0 - θt1 - θt2) + θt0 θt2)
              --   Direct: -c3 X^3 + (1 + c3(θt0 + θt1)) X^2 + (-θt0 - θt1 - θt2) X + θt0 θt2!
              -- Compare coeff of X^2:
              --   K-O has: c3 + θt0 θt2 - θt0 - θt1 - θt2!
              --   Direct has: 1 + c3 (θt0 + θt1)!
              -- Check if 1 + c3(θt0 + θt1) = c3 + θt0 θt2 - θt0 - θt1 - θt2!!
              -- Wait: θt0 + θt1 = s1 + (1-s1)(1-s2) = 1 - s2 + s1 s2!
              -- So 1 + c3(θt0 + θt1) = 1 + (1 - s3)(1 - s2 + s1 s2) = 2 - s2 - s3 + s2 s3 + s1 s2 - s1 s2 s3!
              -- Meanwhile c3 + θt0 θt2 - θt0 - θt1 - θt2 = (1 - s3) + s1 s2 s3 - (1 - s2 + s1 s2) - s2 s3
              --   = s2 - s3 - s1 s2 - s2 s3 + s1 s2 s3! NOT EQUAL!!
              -- Wait: why?! Check K-O sign on (1 - X)!
              -- In K-O: (1 - X) * (X * (c3 X + ...)) has -c3 X^3 + c3 X^2 - X^2(...) + X(...)!
              -- Wait: -(θt0 θt2 - θt0 - θt1 - θt2) = θt0 + θt1 + θt2 - θt0 θt2!
              -- So K-O coeff of X^2 is: c3 + θt0 + θt1 + θt2 - θt0 θt2!
              -- Check BOTH in s_i:
              --   K-O: (1 - s3) + (1 - s2 + s1 s2) + s2 s3 - s1 s2 s3 = 2 - s2 - s3 + s1 s2 + s2 s3 - s1 s2 s3!!
              --   Direct: 1 + (1 - s3)(1 - s2 + s1 s2) = 2 - s2 - s3 + s1 s2 + s2 s3 - s1 s2 s3!!
              -- IDENTICAL!! Look: just need `rw [ha3_s, hθ0_s, hθ1_s, hθ2_s]` inside `field_simp; ring`!
              field_simp
              rw [ha3_s, hθ0_s, hθ1_s, hθ2_s]
              ring
            have hnum3_pos : 0 < (1 - θt (2 * N - 1)) *
                (θt (2 * N - 1) * (w1 ct 3 * θt (2 * N - 1) + θt 0 * θt 2 - θt 0 - θt 1 - θt 2) +
                  θt 0 * θt 2) :=
              mul_pos (by linarith)
                (add_pos (mul_pos hθK_pos hcore_pos)
                  (mul_pos (w4 hct_b 0) (w4 hct_b 2)))
            linarith [div_pos hnum3_pos hden3]
          exact ⟨hu3_gt, hu3_lt1, hu2_pos, hu2_lt1⟩
        | succ n'' =>
          let m := n'' + 1
          have hm1 : 1 ≤ m := by omega
          have hmN : m ≤ N - 2 := by omega
          have hprev := ihn hm1 (by omega)
          have h33 := lemma33_Q hs h22 N m (by omega) hm1 hmN
          dsimp only at h33
          have hidx1 : 2 * (m + 1) = 2 * m + 2 := by omega
          have hidx2 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
          rw [hidx2, hidx1]
          have ha1_lt : w1 ct (2 * m + 3) < 1 := by
            rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, w3]
            linarith [(hct_b (2 * m + 3) (by omega)).1]
          exact uSeq_two_step hθK_pos hθK_lt1 (w4 hct_b (2 * m + 1))
            (w4 hct_b (2 * m + 2)) (w9 hct_b (2 * m + 1))
            ha1_lt hprev.1 h33.1 h33.2
    refine ⟨fun j => 1 - u j, by dsimp; rw [hu0, sub_self], ?_, ?_⟩
    · intro j hj1 hjK
      by_cases hj_one : j = 1
      · subst hj_one; constructor <;> linarith
      · by_cases hpar : j % 2 = 0
        · have h := hinv (j / 2) (by omega) (by omega)
          have hj_eq : 2 * (j / 2) = j := by omega
          rw [hj_eq] at h
          constructor <;> linarith [h.2.2.1, h.2.2.2]
        · have h := hinv ((j - 1) / 2) (by omega) (by omega)
          have hj_eq : 2 * ((j - 1) / 2) + 1 = j := by omega
          rw [hj_eq] at h
          have hu_pos : 0 < u j := lt_trans (mul_pos hθK_pos (w9 hct_b j)) h.1
          constructor <;> linarith [h.2.1]
    · intro j hjK
      have huj_pos : 0 < u j := by
        by_cases hj0 : j = 0
        · subst hj0; rw [hu0]; exact one_pos
        · by_cases hj1 : j = 1
          · subst hj1; exact hu1_pos
          · by_cases hpar : j % 2 = 0
            · have h := hinv (j / 2) (by omega) (by omega)
              have hj_eq : 2 * (j / 2) = j := by omega
              rw [hj_eq] at h
              exact h.2.2.1
            · have h := hinv ((j - 1) / 2) (by omega) (by omega)
              have hj_eq : 2 * ((j - 1) / 2) + 1 = j := by omega
              rw [hj_eq] at h
              exact lt_trans (mul_pos hθK_pos (w9 hct_b j)) h.1
      have hne1 : θt (2 * N - 1) ≠ 0 := ne_of_gt hθK_pos
      have hne2 : u j ≠ 0 := ne_of_gt huj_pos
      change θt j = θt (2 * N - 1) * (1 - (1 - u j)) * (1 - u (j + 1))
      rw [hu_step j]
      field_simp
      ring

end Proof_S_arxiv_2603_17983

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_17983.main := by
  intro s hs h21 h22
  refine ⟨Proof_S_arxiv_2603_17983.polySeq (OMA.S_arxiv_2603_17983.weight s),
          Proof_S_arxiv_2603_17983.polySeq (fun n => 1 - OMA.S_arxiv_2603_17983.weight s n),
          Proof_S_arxiv_2603_17983.polySeq_hasRecurrence
            (Proof_S_arxiv_2603_17983.weight_bounds hs),
          Proof_S_arxiv_2603_17983.polySeq_hasRecurrence
            (Proof_S_arxiv_2603_17983.compl_weight_bounds hs),
          Proof_S_arxiv_2603_17983.nonneg_of_even_chainSeq
            (Proof_S_arxiv_2603_17983.weight_bounds hs)
            (Proof_S_arxiv_2603_17983.P_has_even_chainSeq hs h21 h22),
          Proof_S_arxiv_2603_17983.nonneg_of_odd_chainSeq
            (Proof_S_arxiv_2603_17983.compl_weight_bounds hs)
            (Proof_S_arxiv_2603_17983.Q_has_odd_chainSeq hs h21 h22)⟩
