import OMAStatements.S_oeis_a285594

open OMA.S_oeis_a285594

namespace OEIS_A285594_Proof

private def q2 : Bool → List ℕ → Bool
  | b, [] => b
  | _, x :: xs => q2 (decide (x ≠ 0)) xs

private def q1 : Bool → List ℕ → List ℕ
  | _, [] => []
  | false, x :: xs =>
      if x = 0 then 1 :: q1 false xs
      else 0 :: 1 :: q1 true xs
  | true, x :: xs =>
      0 :: 1 :: q1 (decide (x ≠ 0)) xs

private def q29 (b : Bool) (w : List ℕ) : List ℕ :=
  q1 b w ++ if q2 b w then [0] else []

private lemma q8 (b : Bool) (u v : List ℕ) :
    q2 b (u ++ v) = q2 (q2 b u) v := by
  induction u generalizing b with
  | nil => rfl
  | cons x xs ih => exact ih (decide (x ≠ 0))

private lemma q14 (b : Bool) (u v : List ℕ) :
    q1 b (u ++ v) = q1 b u ++ q1 (q2 b u) v := by
  induction u generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | false =>
      by_cases hx : x = 0
      · subst hx
        simp [q1, q2, ih]
      · simp [q1, q2, hx, ih]
    | true =>
      simp [q1, q2, ih]

private lemma q27 (w : List ℕ) :
    reduce (sigma w) = q29 false w ∧ reduce (0 :: sigma w) = q29 true w := by
  induction w with
  | nil =>
    simp [sigma, reduce, q29, q1, q2]
  | cons x xs ih =>
    rcases ih with ⟨ih0, ih1⟩
    by_cases hx : x = 0
    · subst hx
      constructor
      · simp [sigma, reduce, q29, q1, q2] at ih0 ⊢
        exact ih0
      · simp [sigma, reduce, q29, q1, q2] at ih0 ⊢
        exact ih0
    · constructor
      · simp [sigma, reduce, q29, q1, q2, hx] at ih1 ⊢
        exact ih1
      · simp [sigma, reduce, q29, q1, q2, hx] at ih1 ⊢
        exact ih1

private lemma q4 (x : ℕ) (w : List ℕ) :
    onePositions (x :: w) =
      (if x = 1 then [1] else []) ++ (onePositions w).map (· + 1) := by
  unfold onePositions
  rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
  have h1 : (List.filter (fun i => (x :: w).getD i 0 = 1) (List.map (· + 1) (List.range w.length))) =
      (List.filter (fun i => w.getD i 0 = 1) (List.range w.length)).map (· + 1) := by
    rw [List.filter_map]
    rfl
  rw [h1]
  by_cases hx : x = 1
  · subst hx
    simp [List.map_map, Function.comp_def]
  · simp [hx, List.map_map, Function.comp_def]

private lemma q6 : onePositions [] = [] := rfl

private lemma q13 (u v : List ℕ) :
    onePositions (u ++ v) = onePositions u ++ (onePositions v).map (· + u.length) := by
  induction u with
  | nil => simp [q6]
  | cons x xs ih =>
    rw [List.cons_append, q4, q4, ih, List.map_append,
      List.map_map, List.append_assoc]
    congr 2

private lemma q16 (u : List ℕ) :
    onePositions (u ++ [0]) = onePositions u := by
  rw [q13]
  have : onePositions [0] = [] := by
    rw [q4, q6]
    simp
  simp [this]

private lemma q21 (b : Bool) (w : List ℕ) :
    onePositions (q29 b w) = onePositions (q1 b w) := by
  unfold q29
  cases q2 b w
  · simp
  · simpa using q16 (q1 b w)

private lemma q3 (b : Bool) (w : List ℕ) :
    (onePositions (q1 b w)).length = w.length := by
  induction w generalizing b with
  | nil => simp [q1, q6]
  | cons x xs ih =>
    cases b with
    | false =>
      by_cases hx : x = 0
      · subst hx
        simp [q1, q4, ih]
      · simp [q1, q4, hx, ih]
    | true =>
      simp [q1, q4, ih]

private lemma q11 (w : List ℕ) :
    onePositions (1 :: w) = 1 :: (onePositions w).map (· + 1) := by
  rw [q4]; simp

private lemma q5 (w : List ℕ) :
    onePositions (0 :: 1 :: w) = 2 :: (onePositions w).map (· + 2) := by
  rw [q4, q11]
  simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, List.nil_append, List.map_cons, List.map_map]
  congr 1

private lemma q12 (b : Bool) (w : List ℕ) (hw : w ≠ []) :
    (onePositions (q1 b w)).getD (w.length - 1) 0 = (q1 b w).length := by
  have hmap : ∀ (L : List ℕ) (k c : ℕ), k < L.length →
      (L.map (· + c)).getD k 0 = L.getD k 0 + c := by
    intro L k c hk
    simp [List.getD_eq_getElem?_getD, hk]
  induction w generalizing b with
  | nil => exact absurd rfl hw
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | false =>
        by_cases hx : x = 0
        · subst hx; decide
        · simp [q1, hx, q5, q6]
      | true =>
        simp [q1, q5, q6]
    | cons y ys =>
      have hne : y :: ys ≠ [] := List.cons_ne_nil _ _
      cases b with
      | false =>
        by_cases hx : x = 0
        · subst hx
          change (onePositions (1 :: q1 false (y :: ys))).getD (y :: ys).length 0 =
            (1 :: q1 false (y :: ys)).length
          rw [q11, show (y :: ys).length = ((y :: ys).length - 1) + 1 by simp,
            List.getD_cons_succ, hmap]
          · rw [ih false hne]; simp
          · rw [q3]; simp
        · change (onePositions (if x = 0 then 1 :: q1 false (y :: ys)
            else 0 :: 1 :: q1 true (y :: ys))).getD (y :: ys).length 0 =
            (if x = 0 then 1 :: q1 false (y :: ys)
            else 0 :: 1 :: q1 true (y :: ys)).length
          rw [if_neg hx, q5,
            show (y :: ys).length = ((y :: ys).length - 1) + 1 by simp,
            List.getD_cons_succ, hmap]
          · rw [ih true hne]; simp
          · rw [q3]; simp
      | true =>
        change (onePositions (0 :: 1 :: q1 (decide (x ≠ 0)) (y :: ys))).getD (y :: ys).length 0 =
          (0 :: 1 :: q1 (decide (x ≠ 0)) (y :: ys)).length
        rw [q5,
          show (y :: ys).length = ((y :: ys).length - 1) + 1 by simp,
          List.getD_cons_succ, hmap]
        · rw [ih (decide (x ≠ 0)) hne]; simp
        · rw [q3]; simp

private def q7 (b : Bool) (w : List ℕ) : ℕ :=
  (q1 b w).length

private lemma q20 (b : Bool) (u v : List ℕ) :
    q7 b (u ++ v) = q7 b u + q7 (q2 b u) v := by
  simp [q7, q14]

private lemma q18 (w : List ℕ) (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ w.length) :
    (onePositions (q29 false w)).getD (n - 1) 0 = q7 false (w.take n) := by
  rw [q21]
  have hw : w = w.take n ++ w.drop n := (List.take_append_drop n w).symm
  conv_lhs => rw [hw]
  rw [q14, q13]
  have hlen : (onePositions (q1 false (w.take n))).length = n := by
    rw [q3, List.length_take, Nat.min_eq_left hn2]
  have hlt : n - 1 < (onePositions (q1 false (w.take n))).length := by omega
  have hget : ∀ (L₁ L₂ : List ℕ) (k : ℕ), k < L₁.length →
      (L₁ ++ L₂).getD k 0 = L₁.getD k 0 := by
    intro L₁ L₂ k hk
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  rw [hget _ _ _ hlt]
  have hne : w.take n ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take, Nat.min_eq_left hn2] at this
    omega
  have htake_len : (w.take n).length = n := by
    rw [List.length_take, Nat.min_eq_left hn2]
  simpa [htake_len, q7] using q12 false (w.take n) hne

-- Block words A_k = sigma^[2k] [0], B_k = sigma^[2k] [1]
private def A (k : ℕ) : List ℕ := sigma^[2 * k] [0]
private def B (k : ℕ) : List ℕ := sigma^[2 * k] [1]

private lemma q35 (u v : List ℕ) : sigma (u ++ v) = sigma u ++ sigma v := by
  simp [sigma, List.flatMap_append]

private lemma q17 (m : ℕ) (u v : List ℕ) :
    sigma^[m] (u ++ v) = sigma^[m] u ++ sigma^[m] v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, q35]

private lemma q31 (k : ℕ) :
    A (k + 1) = A k ++ B k ++ B k ++ A k ++ A k ++ B k ++ B k ++ A k := by
  unfold A B
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, Function.iterate_add_apply]
  have h2 : sigma^[2] [0] = [0] ++ [1] ++ [1] ++ [0] ++ [0] ++ [1] ++ [1] ++ [0] := by
    decide
  rw [h2]
  simp only [q17]

private lemma q36 (k : ℕ) :
    B (k + 1) =
      B k ++ B k ++ A k ++ B k ++ B k ++ A k ++ A k ++ B k ++ B k ++ A k ++ B k ++ B k := by
  unfold A B
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, Function.iterate_add_apply]
  have h2 : sigma^[2] [1] =
      [1] ++ [1] ++ [0] ++ [1] ++ [1] ++ [0] ++ [0] ++ [1] ++ [1] ++ [0] ++ [1] ++ [1] := by
    decide
  rw [h2]
  simp only [q17]

private lemma q33 (k : ℕ) : A k <+: A (k + 1) := by
  rw [q31]
  simp only [List.append_assoc]
  exact List.prefix_append _ _

private lemma q30 {k m : ℕ} (h : k ≤ m) : A k <+: A m := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (q33 _)

private lemma q24 (k : ℕ) (b : Bool) : q2 b (A k) = false := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [q31]
    simp only [q8, ih]

private lemma q25 (k : ℕ) (b : Bool) : q2 b (B k) = true := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [q36]
    simp only [q8, ih]

private lemma q38 (k : ℕ) : ∃ t, A k = 0 :: t := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    rw [q31, ht]
    simp only [List.append_assoc, List.cons_append]
    exact ⟨_, rfl⟩

private lemma q41 (k : ℕ) : ∃ t, B k = 1 :: t := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    rw [q36, ht]
    simp only [List.append_assoc, List.cons_append]
    exact ⟨_, rfl⟩

private lemma q10 (k : ℕ) : q7 true (A k) = q7 false (A k) + 1 := by
  rcases q38 k with ⟨t, ht⟩
  rw [ht]
  simp [q7, q1]

private lemma q15 (k : ℕ) : q7 true (B k) = q7 false (B k) := by
  rcases q41 k with ⟨t, ht⟩
  rw [ht]
  simp [q7, q1]

private lemma q22 (k : ℕ) :
    (A (k + 1)).length = 4 * (A k).length + 4 * (B k).length := by
  rw [q31]
  simp only [List.length_append]
  omega

private lemma q23 (k : ℕ) :
    (B (k + 1)).length = 4 * (A k).length + 8 * (B k).length := by
  rw [q36]
  simp only [List.length_append]
  omega

private lemma q9 (k : ℕ) : 8 ^ k ≤ (A k).length ∧ 8 ^ k ≤ (B k).length := by
  induction k with
  | zero => simp [A, B]
  | succ k ih =>
    rcases ih with ⟨hA, hB⟩
    rw [q22, q23, pow_succ]
    constructor <;> omega

private lemma q28 (k : ℕ) : (A k).length ≤ 12 ^ k ∧ (B k).length ≤ 12 ^ k := by
  induction k with
  | zero => simp [A, B]
  | succ k ih =>
    rcases ih with ⟨hA, hB⟩
    rw [q22, q23, pow_succ]
    constructor <;> omega

private lemma q32 (k : ℕ) : 1 ≤ q7 true (A k) := by
  rw [q10]; omega

private lemma q39 (k : ℕ) :
    q7 true (A (k + 1)) = 4 * q7 true (A k) + 4 * q7 true (B k) - 1 := by
  rw [q31]
  simp only [q20, q8, q24, q25, q15]
  have hA := q10 k
  omega

private lemma q40 (k : ℕ) :
    q7 true (B (k + 1)) = 4 * q7 true (A k) + 8 * q7 true (B k) - 1 := by
  rw [q36]
  simp only [q20, q8, q24, q25, q15]
  have hA := q10 k
  omega

-- Spectral analysis of (q7 true (A k), q7 true (B k)) vs α * (len A k, len B k)
private noncomputable def α : ℝ := 1 + Real.sqrt (4 / 5)

private lemma α_eq : α = 1 + 2 * Real.sqrt 5 / 5 := by
  unfold α
  have hsq : Real.sqrt (4 / 5 : ℝ) = 2 * Real.sqrt 5 / 5 := by
    have h1 : (4 / 5 : ℝ) = (2 * Real.sqrt 5 / 5) ^ 2 := by
      have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      ring_nf
      rw [hs]
      norm_num
    rw [h1, Real.sqrt_sq (by positivity)]
  rw [hsq]

private noncomputable def dA (k : ℕ) : ℝ :=
  (q7 true (A k) : ℝ) - 3 / 5 - α * ((A k).length : ℝ)

private noncomputable def dB (k : ℕ) : ℝ :=
  (q7 true (B k) : ℝ) + 1 / 5 - α * ((B k).length : ℝ)

private lemma q34 (k : ℕ) :
    dA k = (6 - 2 * Real.sqrt 5) ^ k * dA 0 ∧
    dB k = (6 - 2 * Real.sqrt 5) ^ k * dB 0 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hdA0 : dA 0 = (2 - 2 * Real.sqrt 5) / 5 := by
    unfold dA
    have hp : q7 true (A 0) = 2 := rfl
    have hl : (A 0).length = 1 := rfl
    rw [hp, hl, α_eq]
    push_cast
    ring
  have hdB0 : dB 0 = (6 - 2 * Real.sqrt 5) / 5 := by
    unfold dB
    have hp : q7 true (B 0) = 2 := rfl
    have hl : (B 0).length = 1 := rfl
    rw [hp, hl, α_eq]
    push_cast
    ring
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ihA, ihB⟩
    have hA1 : 1 ≤ 4 * q7 true (A k) + 4 * q7 true (B k) := by
      have := q32 k; omega
    have hB1 : 1 ≤ 4 * q7 true (A k) + 8 * q7 true (B k) := by
      have := q32 k; omega
    have hpA : (q7 true (A (k + 1)) : ℝ) =
        4 * (q7 true (A k) : ℝ) + 4 * (q7 true (B k) : ℝ) - 1 := by
      rw [q39, Nat.cast_sub hA1]
      push_cast
      ring
    have hpB : (q7 true (B (k + 1)) : ℝ) =
        4 * (q7 true (A k) : ℝ) + 8 * (q7 true (B k) : ℝ) - 1 := by
      rw [q40, Nat.cast_sub hB1]
      push_cast
      ring
    have hlA : ((A (k + 1)).length : ℝ) =
        4 * ((A k).length : ℝ) + 4 * ((B k).length : ℝ) := by
      rw [q22]; push_cast; ring
    have hlB : ((B (k + 1)).length : ℝ) =
        4 * ((A k).length : ℝ) + 8 * ((B k).length : ℝ) := by
      rw [q23]; push_cast; ring
    have hrecA : dA (k + 1) = 4 * dA k + 4 * dB k := by
      unfold dA dB; rw [hpA, hlA]; ring
    have hrecB : dB (k + 1) = 4 * dA k + 8 * dB k := by
      unfold dA dB; rw [hpB, hlB]; ring
    constructor
    · rw [hrecA, ihA, ihB, pow_succ]
      have heig : 4 * dA 0 + 4 * dB 0 = dA 0 * (6 - 2 * Real.sqrt 5) := by
        rw [hdA0, hdB0]
        nlinarith [hs5]
      calc
        4 * ((6 - 2 * Real.sqrt 5) ^ k * dA 0) + 4 * ((6 - 2 * Real.sqrt 5) ^ k * dB 0)
            = (6 - 2 * Real.sqrt 5) ^ k * (4 * dA 0 + 4 * dB 0) := by ring
        _ = (6 - 2 * Real.sqrt 5) ^ k * (dA 0 * (6 - 2 * Real.sqrt 5)) := by rw [heig]
        _ = (6 - 2 * Real.sqrt 5) ^ k * (6 - 2 * Real.sqrt 5) * dA 0 := by ring
    · rw [hrecB, ihA, ihB, pow_succ]
      have heig : 4 * dA 0 + 8 * dB 0 = dB 0 * (6 - 2 * Real.sqrt 5) := by
        rw [hdA0, hdB0]
        nlinarith [hs5]
      calc
        4 * ((6 - 2 * Real.sqrt 5) ^ k * dA 0) + 8 * ((6 - 2 * Real.sqrt 5) ^ k * dB 0)
            = (6 - 2 * Real.sqrt 5) ^ k * (4 * dA 0 + 8 * dB 0) := by ring
        _ = (6 - 2 * Real.sqrt 5) ^ k * (dB 0 * (6 - 2 * Real.sqrt 5)) := by rw [heig]
        _ = (6 - 2 * Real.sqrt 5) ^ k * (6 - 2 * Real.sqrt 5) * dB 0 := by ring

private lemma q26 : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor
  · rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma q37 (k : ℕ) (b : Bool) :
    |(q7 b (A k) : ℝ) - α * ((A k).length : ℝ)| ≤ 2 + (2 : ℝ) ^ k ∧
    |(q7 b (B k) : ℝ) - α * ((B k).length : ℝ)| ≤ 2 + (2 : ℝ) ^ k := by
  have ⟨hs_gt, hs_lt⟩ := q26
  have hμ_pos : 0 < 6 - 2 * Real.sqrt 5 := by linarith
  have hμ_lt2 : 6 - 2 * Real.sqrt 5 ≤ 2 := by linarith
  have hμ_pow : (6 - 2 * Real.sqrt 5) ^ k ≤ (2 : ℝ) ^ k :=
    pow_le_pow_left₀ (le_of_lt hμ_pos) hμ_lt2 k
  have hdA0_le : |dA 0| ≤ 1 := by
    have : dA 0 = (2 - 2 * Real.sqrt 5) / 5 := by
      unfold dA
      have hp : q7 true (A 0) = 2 := rfl
      have hl : (A 0).length = 1 := rfl
      rw [hp, hl, α_eq]; push_cast; ring
    rw [this, abs_le]; constructor <;> linarith
  have hdB0_le : |dB 0| ≤ 1 := by
    have : dB 0 = (6 - 2 * Real.sqrt 5) / 5 := by
      unfold dB
      have hp : q7 true (B 0) = 2 := rfl
      have hl : (B 0).length = 1 := rfl
      rw [hp, hl, α_eq]; push_cast; ring
    rw [this, abs_le]; constructor <;> linarith
  have ⟨hdA, hdB⟩ := q34 k
  have habsA : |dA k| ≤ (2 : ℝ) ^ k := by
    rw [hdA, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hμ_pos) k)]
    nlinarith [pow_nonneg (le_of_lt hμ_pos) k]
  have habsB : |dB k| ≤ (2 : ℝ) ^ k := by
    rw [hdB, abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hμ_pos) k)]
    nlinarith [pow_nonneg (le_of_lt hμ_pos) k]
  constructor
  · have hdiff : |(q7 b (A k) : ℝ) - (q7 true (A k) : ℝ)| ≤ 1 := by
      cases b
      · have hA := q10 k
        have : (q7 true (A k) : ℝ) = (q7 false (A k) : ℝ) + 1 := by exact_mod_cast hA
        rw [this, abs_le]; constructor <;> linarith
      · simp
    have hdecomp : (q7 b (A k) : ℝ) - α * ((A k).length : ℝ) =
        ((q7 b (A k) : ℝ) - (q7 true (A k) : ℝ)) + 3 / 5 + dA k := by
      unfold dA; ring
    rw [hdecomp]
    calc
      |((q7 b (A k) : ℝ) - (q7 true (A k) : ℝ)) + 3 / 5 + dA k|
          ≤ |((q7 b (A k) : ℝ) - (q7 true (A k) : ℝ)) + 3 / 5| + |dA k| := abs_add_le _ _
      _ ≤ |(q7 b (A k) : ℝ) - (q7 true (A k) : ℝ)| + |(3 / 5 : ℝ)| + |dA k| := by
            linarith [abs_add_le ((q7 b (A k) : ℝ) - (q7 true (A k) : ℝ)) (3 / 5)]
      _ ≤ 1 + 3 / 5 + (2 : ℝ) ^ k := by
            have : |(3 / 5 : ℝ)| = 3 / 5 := abs_of_pos (by norm_num)
            linarith
      _ ≤ 2 + (2 : ℝ) ^ k := by linarith
  · have hBeq : (q7 b (B k) : ℝ) = (q7 true (B k) : ℝ) := by
      cases b
      · exact_mod_cast (q15 k).symm
      · rfl
    have hdecomp : (q7 b (B k) : ℝ) - α * ((B k).length : ℝ) = dB k - 1 / 5 := by
      rw [hBeq]; unfold dB; ring
    rw [hdecomp]
    calc
      |dB k - 1 / 5| ≤ |dB k| + |(1 / 5 : ℝ)| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ k + 1 / 5 := by
            have : |(1 / 5 : ℝ)| = 1 / 5 := abs_of_pos (by norm_num)
            linarith
      _ ≤ 2 + (2 : ℝ) ^ k := by linarith

private lemma q19 (k : ℕ)
    (ih : ∀ (b : Bool) (u : List ℕ), (u = A k ∨ u = B k) →
      ∀ n ≤ u.length, |(q7 b (u.take n) : ℝ) - α * n| ≤ 36 * (2 : ℝ) ^ k)
    (ws : List (List ℕ)) (hws : ∀ u ∈ ws, u = A k ∨ u = B k)
    (b : Bool) (n : ℕ) (hn : n ≤ ws.flatten.length) :
    |(q7 b (ws.flatten.take n) : ℝ) - α * n| ≤
      (ws.length : ℝ) * (2 + (2 : ℝ) ^ k) + 36 * (2 : ℝ) ^ k := by
  induction ws generalizing b n with
  | nil =>
    simp only [List.flatten_nil, List.length_nil, Nat.le_zero] at hn
    subst hn
    simp only [List.flatten_nil, List.take_nil, q7, q1, List.length_nil,
      Nat.cast_zero, mul_zero, sub_self, abs_zero]
    positivity
  | cons u us ih_us =>
    have hu : u = A k ∨ u = B k := hws u (List.mem_cons_self ..)
    have hus : ∀ v ∈ us, v = A k ∨ v = B k := fun v hv => hws v (List.mem_cons_of_mem _ hv)
    simp only [List.flatten_cons] at hn ⊢
    by_cases hle : n ≤ u.length
    · rw [List.take_append_of_le_length hle]
      have h1 := ih b u hu n hle
      have h2 : (0 : ℝ) ≤ ((u :: us).length : ℝ) * (2 + (2 : ℝ) ^ k) := by positivity
      linarith
    · push Not at hle
      rw [List.take_append, List.take_of_length_le (le_of_lt hle), q20]
      have hn' : n - u.length ≤ us.flatten.length := by
        rw [List.length_append] at hn; omega
      have h_rest := ih_us hus (q2 b u) (n - u.length) hn'
      have h_blk : |(q7 b u : ℝ) - α * (u.length : ℝ)| ≤ 2 + (2 : ℝ) ^ k := by
        rcases hu with rfl | rfl
        · exact (q37 k b).1
        · exact (q37 k b).2
      have hncast : (n : ℝ) = (u.length : ℝ) + ((n - u.length : ℕ) : ℝ) := by
        have : n = u.length + (n - u.length) := by omega
        exact_mod_cast this
      have hsplit :
          ((q7 b u + q7 (q2 b u) (us.flatten.take (n - u.length)) : ℕ) : ℝ) - α * (n : ℝ) =
          ((q7 b u : ℝ) - α * (u.length : ℝ)) +
          ((q7 (q2 b u) (us.flatten.take (n - u.length)) : ℝ) - α * ((n - u.length : ℕ) : ℝ)) := by
        rw [Nat.cast_add, hncast]; ring
      rw [hsplit]
      have hlen_cons : ((u :: us).length : ℝ) = (us.length : ℝ) + 1 := by simp
      rw [hlen_cons]
      linarith [abs_add_le ((q7 b u : ℝ) - α * (u.length : ℝ))
        ((q7 (q2 b u) (us.flatten.take (n - u.length)) : ℝ) - α * ((n - u.length : ℕ) : ℝ))]

private lemma q42 (k : ℕ) :
    ∀ (b : Bool) (u : List ℕ), (u = A k ∨ u = B k) →
      ∀ n ≤ u.length, |(q7 b (u.take n) : ℝ) - α * n| ≤ 36 * (2 : ℝ) ^ k := by
  induction k with
  | zero =>
    intro b u hu n hn
    have ⟨hs_gt, hs_lt⟩ := q26
    have hα_lo : 1 ≤ α := by rw [α_eq]; linarith
    have hα_hi : α ≤ 3 := by rw [α_eq]; linarith
    rcases hu with rfl | rfl
    · have hlen : (A 0).length = 1 := rfl
      have hcases : n = 0 ∨ n = 1 := by omega
      rcases hcases with rfl | rfl
      · simp [q7, q1]
      · cases b <;>
        · simp [A, q7, q1, abs_le]; constructor <;> linarith
    · have hlen : (B 0).length = 1 := rfl
      have hcases : n = 0 ∨ n = 1 := by omega
      rcases hcases with rfl | rfl
      · simp [q7, q1]
      · cases b <;>
        · simp [B, q7, q1, abs_le]; constructor <;> linarith
  | succ k ih =>
    intro b u hu n hn
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rcases hu with rfl | rfl
    · let ws := [A k, B k, B k, A k, A k, B k, B k, A k]
      have hflat : ws.flatten = A (k + 1) := by
        simp [ws, q31, List.append_assoc]
      have hws : ∀ v ∈ ws, v = A k ∨ v = B k := by
        intro v hv; simp [ws] at hv; tauto
      rw [← hflat] at hn ⊢
      have h := q19 k ih ws hws b n hn
      have hlen : (ws.length : ℝ) = 8 := by norm_num [ws]
      rw [hlen] at h
      rw [pow_succ]
      linarith
    · let ws := [B k, B k, A k, B k, B k, A k, A k, B k, B k, A k, B k, B k]
      have hflat : ws.flatten = B (k + 1) := by
        simp [ws, q36, List.append_assoc]
      have hws : ∀ v ∈ ws, v = A k ∨ v = B k := by
        intro v hv; simp [ws] at hv; tauto
      rw [← hflat] at hn ⊢
      have h := q19 k ih ws hws b n hn
      have hlen : (ws.length : ℝ) = 12 := by norm_num [ws]
      rw [hlen] at h
      rw [pow_succ]
      linarith

private lemma q43 (n : ℕ) (hn : 1 ≤ n) :
    a n = q7 false ((A n).take n) := by
  unfold a
  have hsig : sigma^[2 * n + 1] [0] = sigma (A n) := by
    unfold A
    rw [Function.iterate_succ_apply']
  rw [hsig, (q27 (A n)).1]
  have hn_le : n ≤ (A n).length := by
    have h1 : n ≤ 8 ^ n := le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left (by norm_num) n)
    exact le_trans h1 (q9 n).1
  exact q18 (A n) n hn hn_le

private lemma main_proof :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop
      (nhds (1 + Real.sqrt (4 / 5))) := by
  change Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds α)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hquarter : Filter.Tendsto (fun K : ℕ => (72 : ℝ) * (1 / 4 : ℝ) ^ K) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun K : ℕ => (1 / 4 : ℝ) ^ K) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.const_mul (72 : ℝ)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hquarter) ε hε
  have hKε : (72 : ℝ) * (1 / 4 : ℝ) ^ K < ε := by
    have h := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
    exact h
  refine ⟨max 2 (12 ^ K + 1), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnK : 12 ^ K < n := by
    have := le_trans (le_max_right _ _) hn; omega
  have hex : ∃ k, n ≤ (A k).length := by
    refine ⟨n, ?_⟩
    have h1 : n ≤ 8 ^ n := le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left (by norm_num) n)
    exact le_trans h1 (q9 n).1
  classical
  let k := Nat.find hex
  have hk_le : n ≤ (A k).length := Nat.find_spec hex
  have hk_min : ∀ j < k, (A j).length < n := fun j hj => not_le.mp (Nat.find_min hex hj)
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_le
    have : (A 0).length = 1 := rfl
    omega
  have hk_le_n : k ≤ n := by
    apply Nat.find_min'
    have h1 : n ≤ 8 ^ n := le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left (by norm_num) n)
    exact le_trans h1 (q9 n).1
  have htake : (A n).take n = (A k).take n := by
    rcases q30 hk_le_n with ⟨t, ht⟩
    rw [← ht, List.take_append_of_le_length hk_le]
  have ha : a n = q7 false ((A k).take n) := by
    rw [q43 n (by omega), htake]
  have herr : |(a n : ℝ) - α * n| ≤ 36 * (2 : ℝ) ^ k := by
    rw [ha]
    exact q42 k false (A k) (Or.inl rfl) n hk_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.dist_eq]
  have hdiv : |(a n : ℝ) / n - α| = |(a n : ℝ) - α * n| / n := by
    rw [show (a n : ℝ) / n - α = ((a n : ℝ) - α * n) / n by field_simp,
      abs_div, abs_of_pos hn_pos]
  rw [hdiv]
  have h8lt : (8 : ℝ) ^ (k - 1) < (n : ℝ) := by
    have h1 : 8 ^ (k - 1) ≤ (A (k - 1)).length := (q9 (k - 1)).1
    have h2 : (A (k - 1)).length < n := hk_min (k - 1) (by omega)
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hK_le : K ≤ k - 1 := by
    have h1 : n ≤ 12 ^ k := le_trans hk_le (q28 k).1
    have h2 : 12 ^ K < 12 ^ k := lt_of_lt_of_le hnK h1
    have h3 : K < k := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 12)).mp h2
    omega
  have hpow_step : (36 : ℝ) * (2 : ℝ) ^ k / (n : ℝ) ≤ (72 : ℝ) * (1 / 4 : ℝ) ^ (k - 1) := by
    have hk_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    rw [hk_eq]
    have h1 : (36 : ℝ) * (2 * (2 : ℝ) ^ (k - 1)) / (n : ℝ) ≤
        (36 : ℝ) * (2 * (2 : ℝ) ^ (k - 1)) / (8 : ℝ) ^ (k - 1) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) (le_of_lt h8lt)
    have h2 : (36 : ℝ) * (2 * (2 : ℝ) ^ (k - 1)) / (8 : ℝ) ^ (k - 1) =
        (72 : ℝ) * (1 / 4 : ℝ) ^ (k - 1) := by
      rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow, one_div, inv_pow]
      field_simp
      ring
    linarith
  have hmono : (72 : ℝ) * (1 / 4 : ℝ) ^ (k - 1) ≤ (72 : ℝ) * (1 / 4 : ℝ) ^ K := by
    have hle : (1 / 4 : ℝ) ^ (k - 1) ≤ (1 / 4 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hK_le
    linarith
  have hbound : |(a n : ℝ) - α * n| / (n : ℝ) ≤ (36 : ℝ) * (2 : ℝ) ^ k / (n : ℝ) :=
    div_le_div_of_nonneg_right herr (le_of_lt hn_pos)
  linarith

end OEIS_A285594_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a285594.main :=
  OEIS_A285594_Proof.main_proof
