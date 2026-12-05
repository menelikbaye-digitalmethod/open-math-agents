import OMAReductions.R_mo_94765_R1

/-!
# Equal-length inputs with matching shifted decimal probes

The two multipliers `tQ + 1` and `tQ - 1`, for `Q = 10^k`, expose a carry
or a borrow at the units digit. Their tests depend only on the endpoint digits
and the already available digit sums at multiplier `t`. Unless the two inputs
have the same endpoint digits, the shifted probes eliminate 3383 of the 3564
distinct endpoint quadruples with positive endpoints and ordered leading digits.

The remaining cases are identical endpoints (H1) and distinct endpoints with
the same carry and borrow signatures (H2).
-/

namespace OMA.R_mo_94765_R1_H1_R3

open OMA.S_mo_94765 OMA.R_mo_94765_R1

/-- Adding at most ten preserves the naive digit-sum increment exactly when
the sum fits in the units digit. -/
private theorem digitSum_add_iff (x d : ℕ) (hd : d ≤ 10) :
    digitSum (x + d) = digitSum x + d ↔ x % 10 + d < 10 := by
  by_cases h : x % 10 + d < 10
  · have hquot : (x + d) / 10 = x / 10 := by omega
    have hrem : (x + d) % 10 = x % 10 + d := by omega
    rw [ds_split (x + d), ds_split x, hquot, hrem]
    omega
  · have decrease : digitSum (x + d) < digitSum x + d := by
      by_cases he : d < 10
      · exact ds_carry x d he (by omega)
      · have e : d = 10 := by omega
        subst d
        rw [ds_split (x + 10), ds_split x,
          show (x + 10) / 10 = x / 10 + 1 by omega,
          show (x + 10) % 10 = x % 10 by omega]
        have := ds_succ_le (x / 10)
        omega
    omega

private theorem digitSum_sub_iff (x d : ℕ) (hd : d ≤ 10) (hx : d ≤ x) :
    digitSum (x - d) + d = digitSum x ↔ d ≤ x % 10 := by
  have h := digitSum_add_iff (x - d) d hd
  rw [Nat.sub_add_cancel hx] at h
  rw [eq_comm, h]
  omega

/-- The two-shift multiplier tQ+1 detects a units carry using only
the first and last digits of the original input. -/
theorem plus_shift_detect_carry (k a d u t : ℕ)
    (ha : a = d * 10 ^ k + u) (hd : d < 10) (hu : u < 10 ^ k) :
    digitSum ((t * 10 ^ k + 1) * a) = digitSum (t * a) + digitSum a ↔
      (t * a) % 10 + d < 10 := by
  have prod : (t * 10 ^ k + 1) * a = 10 ^ k * (t * a + d) + u := by
    calc
      _ = 10 ^ k * (t * a) + a := by ring
      _ = 10 ^ k * (t * a) + (d * 10 ^ k + u) := congrArg (10 ^ k * (t * a) + ·) ha
      _ = _ := by ring
  have sum_a : digitSum a = d + digitSum u := by
    rw [ha, mul_comm d, ds_block k _ _ hu, ds_small d hd]
  rw [prod, ds_block k _ _ hu, sum_a, ← add_assoc, Nat.add_right_cancel_iff]
  exact digitSum_add_iff _ _ hd.le

/-- The multiplier tQ−1 detects a units borrow. Its test has a common
right side for equal-digit-sum inputs with equal digit sums at multiplier t. -/
theorem minus_shift_detect_borrow (k a d u t : ℕ)
    (ha : a = d * 10 ^ k + u) (hd : d < 10) (hu : u < 10 ^ k)
    (hup : 0 < u) (hu10 : u % 10 ≠ 0) (hbig : d + 1 ≤ t * a) :
    digitSum ((t * 10 ^ k - 1) * a) + digitSum a = digitSum (t * a) + 9 * k ↔
      d < (t * a) % 10 := by
  let Q := 10 ^ k
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have ha' : a = d * Q + u := ha
  have ht : 0 < t := by by_contra! ht; interval_cases t; simp at hbig
  have htQ : 1 ≤ t * Q := Nat.mul_pos ht hQ
  have prod : (t * Q - 1) * a = Q * (t * a - (d + 1)) + (Q - u) := by
    have mult : (t * Q - 1) * a + a = Q * (t * a) := by
      calc
        _ = (t * Q - 1 + 1) * a := by ring
        _ = (t * Q) * a := by rw [Nat.sub_add_cancel htQ]
        _ = _ := by ring
    have high : Q * (t * a - (d + 1)) + Q * (d + 1) = Q * (t * a) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hbig]
    have middle : Q * (d + 1) = d * Q + Q := by ring
    omega
  have sum_a : digitSum a = d + digitSum u := by
    rw [ha, mul_comm d, ds_block k _ _ hu, ds_small d hd]
  have low := ds_complement k (u - 1) (show u - 1 < 10 ^ k by omega)
  have low' : digitSum (Q - u) + digitSum (u - 1) = 9 * k := by
    rw [show 10 ^ k - 1 - (u - 1) = Q - u by change Q - 1 - (u - 1) = Q - u; omega] at low
    exact low
  change digitSum ((t * Q - 1) * a) + digitSum a = digitSum (t * a) + 9 * k ↔ _
  rw [prod, ds_block k _ _ (show Q - u < Q by omega), sum_a]
  have succ : digitSum u = digitSum (u - 1) + 1 :=
    (digitSum_sub_iff u 1 (by decide) (by omega)).mpr (by omega) |>.symm
  have hcrit := digitSum_sub_iff (t * a) (d + 1) (by omega) hbig
  omega

/-- Inputs with the same leading and trailing digits. -/
def H1 : Prop :=
  ∀ k a b : ℕ, 10 ^ k ≤ a → a < b → b < 10 ^ k * 10 →
    a % 10 ≠ 0 → b % 10 ≠ 0 → digitSum a = digitSum b →
    a / 10 ^ k = b / 10 ^ k → a % 10 = b % 10 →
    ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n * a) ≠ digitSum (n * b)

/-- Inputs with distinct endpoints that agree on all shifted-probe tests. -/
def H2 : Prop :=
  ∀ k a b : ℕ, 10 ^ k ≤ a → a < b → b < 10 ^ k * 10 →
    a % 10 ≠ 0 → b % 10 ≠ 0 → digitSum a = digitSum b →
    (a / 10 ^ k ≠ b / 10 ^ k ∨ a % 10 ≠ b % 10) →
    (∀ t : ℕ, 0 < t → t < b / 10 ^ k →
      ((t * a) % 10 + a / 10 ^ k < 10 ↔ (t * b) % 10 + b / 10 ^ k < 10)) →
    (∀ t : ℕ, 0 < t → t ≤ b / 10 ^ k →
      (a / 10 ^ k < (t * a) % 10 ↔ b / 10 ^ k < (t * b) % 10)) →
    ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n * a) ≠ digitSum (n * b)

theorem main : H1 → H2 → OMA.R_mo_94765_R1.H1 := by
  intro h1 h2 k a b ha hab hb ha10 hb10 hsum
  by_cases hk : k = 0
  · subst k
    norm_num at ha hb
    rw [ds_small a (by omega), ds_small b (by omega)] at hsum
    omega
  by_cases same : a / 10 ^ k = b / 10 ^ k ∧ a % 10 = b % 10
  · exact h1 k a b ha hab hb ha10 hb10 hsum same.1 same.2
  by_cases witness : ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n * a) ≠ digitSum (n * b)
  · exact witness
  let Q := 10 ^ k
  let d := a / Q
  let e := b / Q
  let u := a % Q
  let v := b % Q
  have hQ : 10 ≤ Q := by
    simpa [Q] using Nat.pow_le_pow_right (show 0 < 10 by decide) (show 1 ≤ k by omega)
  have Qpos : 0 < Q := by omega
  have Qdvd : 10 ∣ Q := dvd_pow_self 10 hk
  have da : a = d * Q + u := (Nat.div_add_mod' a Q).symm
  have db : b = e * Q + v := (Nat.div_add_mod' b Q).symm
  have du : u < Q := Nat.mod_lt _ Qpos
  have dv : v < Q := Nat.mod_lt _ Qpos
  have du10 : u % 10 ≠ 0 := by
    change a % Q % 10 ≠ 0
    rwa [Nat.mod_mod_of_dvd _ Qdvd]
  have dv10 : v % 10 ≠ 0 := by
    change b % Q % 10 ≠ 0
    rwa [Nat.mod_mod_of_dvd _ Qdvd]
  have up : 0 < u := Nat.pos_of_ne_zero (fun h => du10 (by simp [h]))
  have vp : 0 < v := Nat.pos_of_ne_zero (fun h => dv10 (by simp [h]))
  have hd : d < 10 := Nat.div_lt_of_lt_mul (by omega)
  have he : e < 10 := Nat.div_lt_of_lt_mul hb
  have eb : e < b := by
    have z : e ≤ e * Q := by simpa using Nat.mul_le_mul_left e (show 1 ≤ Q by omega)
    omega
  have equal (n : ℕ) (hn : 0 < n) (hlt : n < b) :
      digitSum (n * a) = digitSum (n * b) := by
    by_contra h
    exact witness ⟨n, hn, hlt, h⟩
  have different : a / 10 ^ k ≠ b / 10 ^ k ∨ a % 10 ≠ b % 10 := by
    by_cases head : a / 10 ^ k = b / 10 ^ k
    · exact Or.inr (fun tail => same ⟨head, tail⟩)
    · exact Or.inl head
  apply h2 k a b ha hab hb ha10 hb10 hsum different
  · intro t ht hte
    change t < e at hte
    have htQ : t * Q + Q ≤ e * Q := by
      simpa only [Nat.add_mul, one_mul] using Nat.mul_le_mul_right Q (show t + 1 ≤ e by omega)
    have orig := equal t ht (by omega)
    have shift := equal (t * Q + 1) (by omega) (by omega)
    have al := plus_shift_detect_carry k a d u t da hd du
    have bl := plus_shift_detect_carry k b e v t db he dv
    change digitSum ((t * Q + 1) * a) = _ ↔ _ at al
    change digitSum ((t * Q + 1) * b) = _ ↔ _ at bl
    rw [shift, orig, hsum] at al
    exact al.symm.trans bl
  · intro t ht hte
    change t ≤ e at hte
    have htQ : t * Q ≤ e * Q := Nat.mul_le_mul_right Q hte
    have htQa : Q ≤ t * Q := by simpa using Nat.mul_le_mul_right Q (show 1 ≤ t by omega)
    have td : d + 1 ≤ t * a := by
      have dQ : d ≤ d * Q := by simpa using Nat.mul_le_mul_left d (show 1 ≤ Q by omega)
      have hmul : a ≤ t * a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ t by omega)
      omega
    have te : e + 1 ≤ t * b := by
      have hmul : b ≤ t * b := by simpa using Nat.mul_le_mul_right b (show 1 ≤ t by omega)
      omega
    have orig := equal t ht (by omega)
    have shift := equal (t * Q - 1) (by omega) (by omega)
    have al := minus_shift_detect_borrow k a d u t da hd du up du10 td
    have bl := minus_shift_detect_borrow k b e v t db he dv vp dv10 te
    change digitSum ((t * Q - 1) * a) + _ = _ ↔ _ at al
    change digitSum ((t * Q - 1) * b) + _ = _ ↔ _ at bl
    rw [shift, orig, hsum] at al
    exact al.symm.trans bl

end OMA.R_mo_94765_R1_H1_R3
