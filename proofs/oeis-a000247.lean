import OMAStatements.S_oeis_a000247

open scoped BigOperators Matrix

namespace OMA.S_oeis_a000247

/-- The number of signed walks that reach the boundary within the allotted steps,
including all possible tails after the first visit. The second argument is the
initial distance to the boundary. -/
private def hit : ℕ → ℕ → ℕ
  | k, 0 => 2 ^ k
  | 0, _ + 1 => 0
  | k + 1, d + 1 => hit k d + hit k (d + 2)

private theorem hit_step (k d : ℕ) (hd : 0 < d) :
    hit (k + 1) d = hit k (d - 1) + hit k (d + 1) := by
  cases d with
  | zero => omega
  | succ d => rfl

private theorem hit_zero_of_lt (k d : ℕ) (h : k < d) : hit k d = 0 := by
  induction k generalizing d with
  | zero => cases d with
    | zero => omega
    | succ d => rfl
  | succ k ih =>
    rw [hit_step k d (by omega), ih (d - 1) (by omega), ih (d + 1) (by omega)]

private theorem hit_at_distance (d : ℕ) : hit d d = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change hit d d + hit d (d + 2) = 1
    rw [ih, hit_zero_of_lt d (d + 2) (by omega)]

private theorem hit_two_extra_steps (d : ℕ) : hit (d + 2) d = d + 4 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change hit (d + 2) d + hit (d + 2) (d + 2) = d + 1 + 4
    rw [ih, hit_at_distance]

private def walks (n k : ℕ) : Fin n → ℕ :=
  (unitPrimitiveMatrix n ^ k) *ᵥ (fun _ => 1)

private theorem walks_step (n k : ℕ) :
    walks n (k + 1) = unitPrimitiveMatrix n *ᵥ walks n k := by
  change (unitPrimitiveMatrix n ^ (k + 1)) *ᵥ (fun _ => 1) =
    unitPrimitiveMatrix n *ᵥ ((unitPrimitiveMatrix n ^ k) *ᵥ (fun _ => 1))
  rw [pow_succ', Matrix.mulVec_mulVec]

private theorem row_one {n : ℕ} (v : Fin n → ℕ) (i r : Fin n)
    (hr : ∀ j : Fin n,
      (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i = j ∧ i.val + 1 = n)) ↔ j = r) :
    (unitPrimitiveMatrix n *ᵥ v) i = v r := by
  simp [Matrix.mulVec, dotProduct, unitPrimitiveMatrix, hr, ite_mul]

private theorem row_two {n : ℕ} (v : Fin n → ℕ) (i l r : Fin n) (hlr : l ≠ r)
    (hr : ∀ j : Fin n,
      (i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i = j ∧ i.val + 1 = n)) ↔
        j = l ∨ j = r) :
    (unitPrimitiveMatrix n *ᵥ v) i = v l + v r := by
  simp only [Matrix.mulVec, dotProduct, unitPrimitiveMatrix, Matrix.of_apply, hr, ite_mul,
    one_mul, zero_mul]
  calc
    ∑ j, (if j = l ∨ j = r then v j else 0) =
        ∑ j, ((if j = l then v j else 0) + (if j = r then v j else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hjl : j = l
      · subst j
        simp [hlr]
      · by_cases hjr : j = r
        · subst j
          simp [hjl]
        · simp [hjl, hjr]
    _ = v l + v r := by simp [Finset.sum_add_distrib]

/-- The missing walks are exactly those that reach the site immediately to the
left of the path. A walk that uses the right loop needs more than n steps to
reach that site. -/
private theorem walks_add_hit (n : ℕ) (hn : 2 < n) (k : ℕ) (hk : k ≤ n) (i : Fin n) :
    walks n k i + hit k (i.val + 1) = 2 ^ k := by
  induction k generalizing i with
  | zero => simp [walks, hit]
  | succ k ih =>
    have hk' : k ≤ n := by omega
    rcases i with ⟨i, hi⟩
    change walks n (k + 1) ⟨i, hi⟩ + hit (k + 1) (i + 1) = 2 ^ (k + 1)
    rw [walks_step, hit_step k (i + 1) (by omega), pow_succ]
    by_cases h0 : i = 0
    · subst i
      let r : Fin n := ⟨1, by omega⟩
      have hr := ih hk' r
      change walks n k r + hit k 2 = 2 ^ k at hr
      rw [row_one (walks n k) ⟨0, hi⟩ r]
      · change walks n k r + (hit k 0 + hit k 2) = 2 ^ k * 2
        rw [show hit k 0 = 2 ^ k by cases k <;> rfl]
        omega
      · intro j
        simp only [Fin.ext_iff]
        change (0 + 1 = j.val ∨ j.val + 1 = 0 ∨ (0 = j.val ∧ 0 + 1 = n)) ↔ j.val = 1
        omega
    · let l : Fin n := ⟨i - 1, by omega⟩
      have hl := ih hk' l
      change walks n k l + hit k (i - 1 + 1) = 2 ^ k at hl
      rw [show i - 1 + 1 = i by omega] at hl
      rw [show i + 1 - 1 = i by omega]
      by_cases hlast : i + 1 = n
      · have hr := ih hk' (⟨i, hi⟩ : Fin n)
        change walks n k ⟨i, hi⟩ + hit k (i + 1) = 2 ^ k at hr
        rw [hit_zero_of_lt k (i + 1) (by omega), add_zero] at hr
        rw [row_two (walks n k) ⟨i, hi⟩ l ⟨i, hi⟩]
        · rw [hit_zero_of_lt k (i + 1 + 1) (by omega)]
          omega
        · rw [ne_eq, Fin.ext_iff]
          change ¬(i - 1 = i)
          omega
        · intro j
          simp only [hlast, and_true, Fin.ext_iff]
          change (n = j.val ∨ j.val + 1 = i ∨ i = j.val) ↔ j.val = i - 1 ∨ j.val = i
          have hj := j.isLt
          omega
      · let r : Fin n := ⟨i + 1, by omega⟩
        have hr := ih hk' r
        change walks n k r + hit k (i + 1 + 1) = 2 ^ k at hr
        rw [row_two (walks n k) ⟨i, hi⟩ l r]
        · omega
        · rw [ne_eq, Fin.ext_iff]
          change ¬(i - 1 = i + 1)
          omega
        · intro j
          simp only [hlast, and_false, or_false, Fin.ext_iff]
          change (i + 1 = j.val ∨ j.val + 1 = i) ↔ j.val = i - 1 ∨ j.val = i + 1
          omega

end OMA.S_oeis_a000247

open OMA.S_oeis_a000247 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000247.main := by
  refine ⟨rfl, ?_⟩
  intro n hn
  change walks n n ⟨n - 3, by omega⟩ = 2 ^ n - n - 2
  have h := walks_add_hit n hn n le_rfl ⟨n - 3, by omega⟩
  change walks n n ⟨n - 3, by omega⟩ + hit n (n - 3 + 1) = 2 ^ n at h
  rw [show n - 3 + 1 = n - 2 by omega] at h
  have hhit := hit_two_extra_steps (n - 2)
  rw [show n - 2 + 2 = n by omega] at hhit
  omega
