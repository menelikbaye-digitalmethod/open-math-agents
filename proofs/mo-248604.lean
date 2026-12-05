import OMAStatements.S_mo_248604
import Mathlib

/-!
# OEIS A276175 is integer-only (MathOverflow 248604)

`a 0 = a 1 = a 2 = a 3 = 1`, `a (n+4) = (a (n+3)+1) (a (n+2)+1) (a (n+1)+1) / a n`.

Two independent parts.

* Odd primes. With `b (n+4) b n = b (n+1) b (n+2) b (n+3) + 1`, `b 0 .. b 3 = 1/2, 4, 1/2, 1/2`
  one has `a n = b n * b (n+1) * b (n+2)`, and `b` satisfies a recurrence of order 8 that is a
  polynomial with integer coefficients (`poly8`). Hence `b n` and `a n` lie in `ℤ[1/2]`.
* The prime 2. Call a rational 2-integral if its denominator is odd. The set of windows
  `(x0, x1, x2, x3)` with `x0, x3` 2-adic units and `x1 ≡ x2 ≡ 1 (mod 4)` is mapped into itself by
  11 steps of the recurrence, and the 7 terms in between are 2-integral (`step11`). This is a
  purely algebraic computation with explicit witnesses; no case analysis and no computation.

A rational that is in `ℤ[1/2]` and has odd denominator is an integer.
-/

open OMA.S_mo_248604

/-- 2-integral rationals: odd denominator. -/
private def IsR (x : ℚ) : Prop := ∃ m d : ℤ, Odd d ∧ x * d = m

/-- 2-adic units: odd numerator and odd denominator. -/
private def IsU (x : ℚ) : Prop := ∃ m d : ℤ, Odd m ∧ Odd d ∧ x * d = m

/-- 2-integral and congruent to 1 modulo 4. -/
private def IsM (x : ℚ) : Prop := ∃ p : ℚ, IsR p ∧ x = 1 + 4 * p

/-- Elements of `ℤ[1/2]`. -/
private def IsZ (x : ℚ) : Prop := ∃ (m : ℤ) (k : ℕ), x * 2 ^ k = m

private theorem IsR_zero : IsR 0 := ⟨0, 1, odd_one, by simp⟩
private theorem IsR_one : IsR 1 := ⟨1, 1, odd_one, by simp⟩
private theorem IsR_two : IsR 2 := ⟨2, 1, odd_one, by norm_num⟩
private theorem IsR_four : IsR 4 := ⟨4, 1, odd_one, by norm_num⟩
private theorem IsR_eight : IsR 8 := ⟨8, 1, odd_one, by norm_num⟩

private theorem IsR_add {x y : ℚ} (hx : IsR x) (hy : IsR y) : IsR (x + y) := by
  obtain ⟨m, d, hd, h1⟩ := hx
  obtain ⟨n, e, he, h2⟩ := hy
  refine ⟨m * e + n * d, d * e, hd.mul he, ?_⟩
  push_cast
  linear_combination (e : ℚ) * h1 + (d : ℚ) * h2

private theorem IsR_mul {x y : ℚ} (hx : IsR x) (hy : IsR y) : IsR (x * y) := by
  obtain ⟨m, d, hd, h1⟩ := hx
  obtain ⟨n, e, he, h2⟩ := hy
  refine ⟨m * n, d * e, hd.mul he, ?_⟩
  push_cast
  linear_combination (y * e) * h1 + (m : ℚ) * h2

private theorem IsR_neg {x : ℚ} (hx : IsR x) : IsR (-x) := by
  obtain ⟨m, d, hd, h1⟩ := hx
  refine ⟨-m, d, hd, ?_⟩
  push_cast
  linear_combination (-1 : ℚ) * h1

private theorem IsR_sub {x y : ℚ} (hx : IsR x) (hy : IsR y) : IsR (x - y) := by
  rw [sub_eq_add_neg]
  exact IsR_add hx (IsR_neg hy)

private theorem IsU_R {x : ℚ} (h : IsU x) : IsR x := by
  obtain ⟨m, d, _, hd, h1⟩ := h
  exact ⟨m, d, hd, h1⟩

private theorem IsU_of_eq {x y : ℚ} (h : IsU x) (e : x = y) : IsU y := e ▸ h

private theorem IsU_one : IsU 1 := ⟨1, 1, odd_one, odd_one, by simp⟩

private theorem IsU_mul {x y : ℚ} (hx : IsU x) (hy : IsU y) : IsU (x * y) := by
  obtain ⟨m, d, hm, hd, h1⟩ := hx
  obtain ⟨n, e, hn, he, h2⟩ := hy
  refine ⟨m * n, d * e, hm.mul hn, hd.mul he, ?_⟩
  push_cast
  linear_combination (y * e) * h1 + (m : ℚ) * h2

private theorem IsU_inv {x : ℚ} (hx : IsU x) : ∃ t : ℚ, IsU t ∧ x * t = 1 := by
  obtain ⟨m, d, hm, hd, h1⟩ := hx
  have hm' : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm'
  refine ⟨d / m, ⟨d, m, hd, hm, div_mul_cancel₀ _ hm0⟩, ?_⟩
  rw [← mul_div_assoc, h1, div_self hm0]

private theorem IsU_add_two {x y : ℚ} (hx : IsU x) (hy : IsR y) : IsU (x + 2 * y) := by
  obtain ⟨m, d, hm, hd, h1⟩ := hx
  obtain ⟨n, e, he, h2⟩ := hy
  refine ⟨m * e + 2 * (n * d), d * e, (hm.mul he).add_even (even_two_mul _), hd.mul he, ?_⟩
  push_cast
  linear_combination (e : ℚ) * h1 + 2 * (d : ℚ) * h2

private theorem IsU_sub_one {x : ℚ} (hx : IsU x) : ∃ r : ℚ, IsR r ∧ x = 1 + 2 * r := by
  obtain ⟨m, d, hm, hd, h1⟩ := hx
  obtain ⟨j, hj⟩ := hm.sub_odd hd
  refine ⟨(x - 1) / 2, ⟨j, d, hd, ?_⟩, by ring⟩
  have h3 : (m : ℚ) - d = j + j := by exact_mod_cast hj
  linear_combination (1 / 2 : ℚ) * h1 + (1 / 2 : ℚ) * h3

private theorem IsU_add_one {x : ℚ} (hx : IsU x) : ∃ s : ℚ, IsR s ∧ x = 2 * s - 1 := by
  obtain ⟨r, hr, e⟩ := IsU_sub_one hx
  exact ⟨r + 1, IsR_add hr IsR_one, by rw [e]; ring⟩

private theorem IsU_add_U {x y : ℚ} (hx : IsU x) (hy : IsU y) : ∃ r : ℚ, IsR r ∧ x + y = 2 * r := by
  obtain ⟨m, d, hm, hd, h1⟩ := hx
  obtain ⟨n, e, hn, he, h2⟩ := hy
  obtain ⟨j, hj⟩ := (hm.mul he).add_odd (hn.mul hd)
  refine ⟨(x + y) / 2, ⟨j, d * e, hd.mul he, ?_⟩, by ring⟩
  have h3 : (m : ℚ) * e + n * d = j + j := by exact_mod_cast hj
  push_cast
  linear_combination (e / 2 : ℚ) * h1 + (d / 2 : ℚ) * h2 + (1 / 2 : ℚ) * h3

private theorem IsM_R {x : ℚ} (h : IsM x) : IsR x := by
  obtain ⟨p, hp, rfl⟩ := h
  exact IsR_add IsR_one (IsR_mul IsR_four hp)

private theorem IsZ_add {x y : ℚ} (hx : IsZ x) (hy : IsZ y) : IsZ (x + y) := by
  obtain ⟨m, j, h1⟩ := hx
  obtain ⟨n, k, h2⟩ := hy
  refine ⟨m * 2 ^ k + n * 2 ^ j, j + k, ?_⟩
  push_cast
  linear_combination (2 : ℚ) ^ k * h1 + (2 : ℚ) ^ j * h2

private theorem IsZ_mul {x y : ℚ} (hx : IsZ x) (hy : IsZ y) : IsZ (x * y) := by
  obtain ⟨m, j, h1⟩ := hx
  obtain ⟨n, k, h2⟩ := hy
  refine ⟨m * n, j + k, ?_⟩
  push_cast
  linear_combination (y * (2 : ℚ) ^ k) * h1 + (m : ℚ) * h2

private theorem IsZ_sub {x y : ℚ} (hx : IsZ x) (hy : IsZ y) : IsZ (x - y) := by
  obtain ⟨m, j, h1⟩ := hx
  obtain ⟨n, k, h2⟩ := hy
  refine ⟨m * 2 ^ k - n * 2 ^ j, j + k, ?_⟩
  push_cast
  linear_combination (2 : ℚ) ^ k * h1 - (2 : ℚ) ^ j * h2

/-- `ℤ[1/2] ∩ ℤ_(2) = ℤ`. -/
private theorem int_of_R_Z {x : ℚ} (hr : IsR x) (hz : IsZ x) : ∃ k : ℤ, x = k := by
  obtain ⟨m, d, hd, h1⟩ := hr
  obtain ⟨n, k, h2⟩ := hz
  have hc : IsCoprime d ((2 : ℤ) ^ k) := by
    apply IsCoprime.pow_right
    obtain ⟨j, rfl⟩ := hd
    exact ⟨1, -j, by ring⟩
  obtain ⟨α, β, hαβ⟩ := hc
  have h3 : (α : ℚ) * d + β * 2 ^ k = 1 := by exact_mod_cast hαβ
  refine ⟨α * m + β * n, ?_⟩
  push_cast
  linear_combination (-x) * h3 + (α : ℚ) * h1 + (β : ℚ) * h2

/-! ## The auxiliary sequence and the odd primes -/

private def bq : ℕ → ℚ
  | 0 => 1 / 2
  | 1 => 4
  | 2 => 1 / 2
  | 3 => 1 / 2
  | n + 4 => (bq (n + 3) * bq (n + 2) * bq (n + 1) + 1) / bq n

private theorem bq_pos4 (n : ℕ) : 0 < bq n ∧ 0 < bq (n + 1) ∧ 0 < bq (n + 2) ∧ 0 < bq (n + 3) := by
  induction n with
  | zero => norm_num [bq]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨h1, h2, h3, ?_⟩
    have h : bq (n + 4) = (bq (n + 3) * bq (n + 2) * bq (n + 1) + 1) / bq n := rfl
    show 0 < bq (n + 4)
    rw [h]
    positivity

private theorem bq_pos (n : ℕ) : 0 < bq n := (bq_pos4 n).1

private theorem bq_rel (n : ℕ) :
    bq (n + 4) * bq n = bq (n + 1) * bq (n + 2) * bq (n + 3) + 1 := by
  have h : bq (n + 4) = (bq (n + 3) * bq (n + 2) * bq (n + 1) + 1) / bq n := rfl
  rw [h, div_mul_cancel₀ _ (bq_pos n).ne']
  ring

private theorem a_pos4 (n : ℕ) : 0 < a n ∧ 0 < a (n + 1) ∧ 0 < a (n + 2) ∧ 0 < a (n + 3) := by
  induction n with
  | zero => norm_num [a]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨h1, h2, h3, ?_⟩
    have h : a (n + 4) = (a (n + 3) + 1) * (a (n + 2) + 1) * (a (n + 1) + 1) / a n := rfl
    show 0 < a (n + 4)
    rw [h]
    positivity

private theorem a_pos (n : ℕ) : 0 < a n := (a_pos4 n).1

private theorem a_rel (n : ℕ) :
    a (n + 4) * a n = (a (n + 1) + 1) * (a (n + 2) + 1) * (a (n + 3) + 1) := by
  have h : a (n + 4) = (a (n + 3) + 1) * (a (n + 2) + 1) * (a (n + 1) + 1) / a n := rfl
  rw [h, div_mul_cancel₀ _ (a_pos n).ne']
  ring

private theorem a_eq4 (n : ℕ) :
    a n = bq n * bq (n + 1) * bq (n + 2) ∧ a (n + 1) = bq (n + 1) * bq (n + 2) * bq (n + 3) ∧
      a (n + 2) = bq (n + 2) * bq (n + 3) * bq (n + 4) ∧
      a (n + 3) = bq (n + 3) * bq (n + 4) * bq (n + 5) := by
  induction n with
  | zero => norm_num [a, bq]
  | succ n ih =>
    obtain ⟨e0, e1, e2, e3⟩ := ih
    refine ⟨e1, e2, e3, ?_⟩
    show a (n + 4) = bq (n + 4) * bq (n + 5) * bq (n + 6)
    have h := a_rel n
    rw [e0, e1, e2, e3] at h
    have r0 := bq_rel n
    have r1 : bq (n + 5) * bq (n + 1) = bq (n + 2) * bq (n + 3) * bq (n + 4) + 1 := bq_rel (n + 1)
    have r2 : bq (n + 6) * bq (n + 2) = bq (n + 3) * bq (n + 4) * bq (n + 5) + 1 := bq_rel (n + 2)
    have hne : bq n * bq (n + 1) * bq (n + 2) ≠ 0 :=
      (mul_pos (mul_pos (bq_pos n) (bq_pos (n + 1))) (bq_pos (n + 2))).ne'
    have key : (a (n + 4) - bq (n + 4) * bq (n + 5) * bq (n + 6)) *
        (bq n * bq (n + 1) * bq (n + 2)) = 0 := by
      linear_combination h
        - ((bq (n + 2) * bq (n + 3) * bq (n + 4) + 1) * (bq (n + 3) * bq (n + 4) * bq (n + 5) + 1)) * r0
        - ((bq (n + 4) * bq n) * (bq (n + 3) * bq (n + 4) * bq (n + 5) + 1)) * r1
        - ((bq (n + 4) * bq n) * (bq (n + 5) * bq (n + 1))) * r2
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hne)

private theorem a_eq (n : ℕ) : a n = bq n * bq (n + 1) * bq (n + 2) := (a_eq4 n).1

/-- The order 4 rational recurrence implies a polynomial recurrence of order 8. -/
private theorem poly8 (ym4 ym3 ym2 ym1 y0 y1 y2 y3 y4 : ℚ) (hy0 : y0 ≠ 0)
    (hm4 : y0 * ym4 = ym3 * ym2 * ym1 + 1) (hm3 : y1 * ym3 = ym2 * ym1 * y0 + 1)
    (hm2 : y2 * ym2 = ym1 * y0 * y1 + 1) (hm1 : y3 * ym1 = y0 * y1 * y2 + 1)
    (h0 : y4 * y0 = y1 * y2 * y3 + 1) :
    y4 = ym4 * (y1 * y2 * y3) - (ym2 * ym1 + ym1 * y1 + y1 * y2
      + y0 * ((ym2 * ym1) * (ym1 * y1) + (ym2 * ym1) * (y1 * y2) + (ym1 * y1) * (y1 * y2))
      + y0 * y0 * ((ym2 * ym1) * (ym1 * y1) * (y1 * y2))) := by
  apply mul_left_cancel₀ hy0
  linear_combination h0 - (y1 * y2 * y3) * hm4 - ((y2 * ym2) * (y3 * ym1)) * hm3
    - ((ym2 * ym1 * y0 + 1) * (y3 * ym1)) * hm2
    - ((ym2 * ym1 * y0 + 1) * (ym1 * y0 * y1 + 1)) * hm1

private theorem bq_Z (n : ℕ) : IsZ (bq n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 8 with h | h
    · have v : bq 0 = 1 / 2 ∧ bq 1 = 4 ∧ bq 2 = 1 / 2 ∧ bq 3 = 1 / 2 ∧ bq 4 = 4 ∧ bq 5 = 1 / 2 ∧
          bq 6 = 4 ∧ bq 7 = 18 := by norm_num [bq]
      obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := v
      have half : IsZ (1 / 2) := ⟨1, 1, by norm_num⟩
      have four : IsZ 4 := ⟨4, 0, by norm_num⟩
      interval_cases n
      · rw [v0]; exact half
      · rw [v1]; exact four
      · rw [v2]; exact half
      · rw [v3]; exact half
      · rw [v4]; exact four
      · rw [v5]; exact half
      · rw [v6]; exact four
      · rw [v7]; exact ⟨18, 0, by norm_num⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      have e : bq (m + 8) = _ := poly8 (bq m) (bq (m + 1)) (bq (m + 2)) (bq (m + 3)) (bq (m + 4))
        (bq (m + 5)) (bq (m + 6)) (bq (m + 7)) (bq (m + 8)) (bq_pos (m + 4)).ne'
        (bq_rel m) (bq_rel (m + 1)) (bq_rel (m + 2)) (bq_rel (m + 3)) (bq_rel (m + 4))
      have z0 : IsZ (bq m) := ih m (by omega)
      have z2 : IsZ (bq (m + 2)) := ih _ (by omega)
      have z3 : IsZ (bq (m + 3)) := ih _ (by omega)
      have z4 : IsZ (bq (m + 4)) := ih _ (by omega)
      have z5 : IsZ (bq (m + 5)) := ih _ (by omega)
      have z6 : IsZ (bq (m + 6)) := ih _ (by omega)
      have z7 : IsZ (bq (m + 7)) := ih _ (by omega)
      rw [e]
      repeat' (first | assumption | apply IsZ_sub | apply IsZ_add | apply IsZ_mul)

private theorem a_Z (n : ℕ) : IsZ (a n) := by
  rw [a_eq]
  exact IsZ_mul (IsZ_mul (bq_Z n) (bq_Z (n + 1))) (bq_Z (n + 2))

/-! ## The prime 2 -/

/-- Eleven steps of the recurrence preserve the 2-adic shape `(unit, 1 mod 4, 1 mod 4, unit)`,
and everything in between has odd denominator. -/
private theorem step11 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : ℚ)
    (hne : x7 + 1 ≠ 0)
    (h4 : x4 * x0 = (x1 + 1) * (x2 + 1) * (x3 + 1))
    (h5 : x5 * x1 = (x2 + 1) * (x3 + 1) * (x4 + 1))
    (h6 : x6 * x2 = (x3 + 1) * (x4 + 1) * (x5 + 1))
    (h7 : x7 * x3 = (x4 + 1) * (x5 + 1) * (x6 + 1))
    (h8 : x8 * x4 = (x5 + 1) * (x6 + 1) * (x7 + 1))
    (h9 : x9 * x5 = (x6 + 1) * (x7 + 1) * (x8 + 1))
    (h10 : x10 * x6 = (x7 + 1) * (x8 + 1) * (x9 + 1))
    (h11 : x11 * x7 = (x8 + 1) * (x9 + 1) * (x10 + 1))
    (h12 : x12 * x8 = (x9 + 1) * (x10 + 1) * (x11 + 1))
    (h13 : x13 * x9 = (x10 + 1) * (x11 + 1) * (x12 + 1))
    (h14 : x14 * x10 = (x11 + 1) * (x12 + 1) * (x13 + 1))
    (u0 : IsU x0) (m1 : IsM x1) (m2 : IsM x2) (u3 : IsU x3) :
    (IsR x4 ∧ IsR x5 ∧ IsR x6 ∧ IsR x7 ∧ IsR x8 ∧ IsR x9 ∧ IsR x10) ∧
      IsU x11 ∧ IsM x12 ∧ IsM x13 ∧ IsU x14 := by
  obtain ⟨p, hp, rfl⟩ := m1
  obtain ⟨q, hq, rfl⟩ := m2
  obtain ⟨s, hs, e3⟩ := IsU_add_one u3
  subst e3
  obtain ⟨t0, ut0, ht0⟩ := IsU_inv u0
  have ue1 : IsU (1 + 2 * p) := IsU_add_two IsU_one hp
  have ue2 : IsU (1 + 2 * q) := IsU_add_two IsU_one hq
  have ux1 : IsU (1 + 4 * p) := IsU_of_eq (IsU_add_two IsU_one (IsR_mul IsR_two hp)) (by ring)
  have ux2 : IsU (1 + 4 * q) := IsU_of_eq (IsU_add_two IsU_one (IsR_mul IsR_two hq)) (by ring)
  obtain ⟨t1, ut1, ht1⟩ := IsU_inv ux1
  obtain ⟨t2, ut2, ht2⟩ := IsU_inv ux2
  obtain ⟨t3, ut3, ht3⟩ := IsU_inv u3
  -- x4 = 8 s w4
  obtain ⟨w4, hw4⟩ : ∃ w : ℚ, w = (1 + 2 * p) * (1 + 2 * q) * t0 := ⟨_, rfl⟩
  have uw4 : IsU w4 := by rw [hw4]; exact IsU_mul (IsU_mul ue1 ue2) ut0
  have e4 : x4 = 8 * s * w4 := by linear_combination t0 * h4 - x4 * ht0 - 8 * s * hw4
  subst e4
  have ux4 : IsU (8 * s * w4 + 1) :=
    IsU_of_eq (IsU_add_two IsU_one (IsR_mul (IsR_mul IsR_four hs) (IsU_R uw4))) (by ring)
  -- x5 = 4 s w5
  obtain ⟨w5, hw5⟩ : ∃ w : ℚ, w = (1 + 2 * q) * (8 * s * w4 + 1) * t1 := ⟨_, rfl⟩
  have uw5 : IsU w5 := by rw [hw5]; exact IsU_mul (IsU_mul ue2 ux4) ut1
  have e5 : x5 = 4 * s * w5 := by linear_combination t1 * h5 - x5 * ht1 - 4 * s * hw5
  subst e5
  have ux5 : IsU (4 * s * w5 + 1) :=
    IsU_of_eq (IsU_add_two IsU_one (IsR_mul (IsR_mul IsR_two hs) (IsU_R uw5))) (by ring)
  -- x6 = 2 s w6
  obtain ⟨w6, hw6⟩ : ∃ w : ℚ, w = (8 * s * w4 + 1) * (4 * s * w5 + 1) * t2 := ⟨_, rfl⟩
  have uw6 : IsU w6 := by rw [hw6]; exact IsU_mul (IsU_mul ux4 ux5) ut2
  have e6 : x6 = 2 * s * w6 := by linear_combination t2 * h6 - x6 * ht2 - 2 * s * hw6
  subst e6
  have ux6 : IsU (2 * s * w6 + 1) :=
    IsU_of_eq (IsU_add_two IsU_one (IsR_mul hs (IsU_R uw6))) (by ring)
  -- x7 is a unit
  have e7 : x7 = (8 * s * w4 + 1) * (4 * s * w5 + 1) * (2 * s * w6 + 1) * t3 := by
    linear_combination t3 * h7 - x7 * ht3
  have u7 : IsU x7 := by rw [e7]; exact IsU_mul (IsU_mul (IsU_mul ux4 ux5) ux6) ut3
  obtain ⟨t7, ut7, ht7⟩ := IsU_inv u7
  -- the key congruence: x7 + 1 = 16 s g t3
  obtain ⟨r4, hr4, ew4⟩ := IsU_sub_one uw4
  obtain ⟨r6, hr6, ew6⟩ := IsU_sub_one uw6
  obtain ⟨r56, hr56, ew56⟩ := IsU_sub_one (IsU_mul uw5 uw6)
  have m5 : w5 * (1 + 4 * p) = (1 + 2 * q) * (8 * s * w4 + 1) := by
    linear_combination (1 + 4 * p) * hw5 + (1 + 2 * q) * (8 * s * w4 + 1) * ht1
  have m6 : w6 * (1 + 4 * q) = (8 * s * w4 + 1) * (4 * s * w5 + 1) := by
    linear_combination (1 + 4 * q) * hw6 + (8 * s * w4 + 1) * (4 * s * w5 + 1) * ht2
  obtain ⟨g, hg⟩ : ∃ g : ℚ, g = 1 + s + r4 + (2 * s * w4 * (1 + 2 * q) - p * w5)
      + (s * q + 2 * s * (2 * s * w4 * (1 + 2 * q) - p * w5) + s * w4 * (4 * s * w5 + 1) - q * r6)
      + 2 * s * w4 * w5 + s * w4 * w6 + s * r56 + 4 * s * s * w4 * w5 * w6 := ⟨_, rfl⟩
  have rg : IsR g := by
    rw [hg]
    repeat' (first | assumption | exact IsR_one | exact IsR_two | exact IsR_four | exact IsR_eight | exact IsU_R (by assumption) | apply IsR_add | apply IsR_sub | apply IsR_mul)
  have hG : (x7 + 1) * (2 * s - 1) = 16 * s * g := by
    linear_combination h7
      + 2 * s * (4 * ew4 + (2 + 4 * s) * m5 + m6 - 4 * q * ew6 + 4 * s * ew56) - 16 * s * hg
  have e7' : x7 + 1 = 16 * s * g * t3 := by linear_combination t3 * hG - (x7 + 1) * ht3
  have hs0 : s ≠ 0 := fun h => hne (by rw [e7', h]; ring)
  have hg0 : g ≠ 0 := fun h => hne (by rw [e7', h]; ring)
  obtain ⟨t4, ut4, ht4⟩ := IsU_inv uw4
  obtain ⟨t5, ut5, ht5⟩ := IsU_inv uw5
  obtain ⟨t6, ut6, ht6⟩ := IsU_inv uw6
  -- x8 = 2 g w8
  obtain ⟨w8, hw8⟩ : ∃ w : ℚ, w = (4 * s * w5 + 1) * (2 * s * w6 + 1) * t3 * t4 := ⟨_, rfl⟩
  have uw8 : IsU w8 := by rw [hw8]; exact IsU_mul (IsU_mul (IsU_mul ux5 ux6) ut3) ut4
  have e8 : x8 = 2 * g * w8 := by
    have h : 8 * s * (x8 - 2 * g * w8) = 0 := by
      linear_combination t4 * h8 + (4 * s * w5 + 1) * (2 * s * w6 + 1) * t4 * e7'
        - 8 * s * x8 * ht4 - 16 * s * g * hw8
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hs0))
  subst e8
  have ux8 : IsU (2 * g * w8 + 1) :=
    IsU_of_eq (IsU_add_two IsU_one (IsR_mul rg (IsU_R uw8))) (by ring)
  -- x9 = 4 g w9
  obtain ⟨w9, hw9⟩ : ∃ w : ℚ, w = (2 * s * w6 + 1) * (2 * g * w8 + 1) * t3 * t5 := ⟨_, rfl⟩
  have uw9 : IsU w9 := by rw [hw9]; exact IsU_mul (IsU_mul (IsU_mul ux6 ux8) ut3) ut5
  have e9 : x9 = 4 * g * w9 := by
    have h : 4 * s * (x9 - 4 * g * w9) = 0 := by
      linear_combination t5 * h9 + (2 * s * w6 + 1) * (2 * g * w8 + 1) * t5 * e7'
        - 4 * s * x9 * ht5 - 16 * s * g * hw9
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hs0))
  subst e9
  have ux9 : IsU (4 * g * w9 + 1) :=
    IsU_of_eq (IsU_add_two IsU_one (IsR_mul (IsR_mul IsR_two rg) (IsU_R uw9))) (by ring)
  -- x10 = 8 g w10
  obtain ⟨w10, hw10⟩ : ∃ w : ℚ, w = (2 * g * w8 + 1) * (4 * g * w9 + 1) * t3 * t6 := ⟨_, rfl⟩
  have uw10 : IsU w10 := by rw [hw10]; exact IsU_mul (IsU_mul (IsU_mul ux8 ux9) ut3) ut6
  have e10 : x10 = 8 * g * w10 := by
    have h : 2 * s * (x10 - 8 * g * w10) = 0 := by
      linear_combination t6 * h10 + (2 * g * w8 + 1) * (4 * g * w9 + 1) * t6 * e7'
        - 2 * s * x10 * ht6 - 16 * s * g * hw10
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hs0))
  subst e10
  have ux10 : IsU (8 * g * w10 + 1) :=
    IsU_of_eq (IsU_add_two IsU_one (IsR_mul (IsR_mul IsR_four rg) (IsU_R uw10))) (by ring)
  -- x11 is a unit, and x11 + 1 = 2 g H / x7 with H a unit
  have e11 : x11 = (2 * g * w8 + 1) * (4 * g * w9 + 1) * (8 * g * w10 + 1) * t7 := by
    linear_combination t7 * h11 - x11 * ht7
  have u11 : IsU x11 := by rw [e11]; exact IsU_mul (IsU_mul (IsU_mul ux8 ux9) ux10) ut7
  obtain ⟨h', hh⟩ : ∃ h : ℚ, h = w10 + g * w8 * w9 + 2 * g * w8 * w10 + 4 * g * w9 * w10
      + 8 * g * g * w8 * w9 * w10 + 2 * s * t3 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℚ, H = w8 + 2 * w9 + 4 * h' := ⟨_, rfl⟩
  have rh : IsR h' := by
    rw [hh]
    repeat' (first | assumption | exact IsR_one | exact IsR_two | exact IsR_four | exact IsR_eight | exact IsU_R (by assumption) | apply IsR_add | apply IsR_sub | apply IsR_mul)
  have uH : IsU H := by
    rw [hH]
    exact IsU_of_eq (IsU_add_two uw8 (IsR_add (IsU_R uw9) (IsR_mul IsR_two rh))) (by ring)
  have k11 : (x11 + 1) * x7 = 2 * g * H := by
    linear_combination h11 + e7' - 2 * g * hH - 8 * g * hh
  obtain ⟨t8, ut8, ht8⟩ := IsU_inv uw8
  obtain ⟨t9, ut9, ht9⟩ := IsU_inv uw9
  obtain ⟨t10, ut10, ht10⟩ := IsU_inv uw10
  -- x12 = 1 + 4 p'
  have m12 : x12 * w8 * x7 = (4 * g * w9 + 1) * (8 * g * w10 + 1) * H := by
    have h : 2 * g * (x12 * w8 * x7 - (4 * g * w9 + 1) * (8 * g * w10 + 1) * H) = 0 := by
      linear_combination x7 * h12 + (4 * g * w9 + 1) * (8 * g * w10 + 1) * k11
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hg0))
  have e12 : x12 = (4 * g * w9 + 1) * (8 * g * w10 + 1) * H * t8 * t7 := by
    linear_combination (t8 * t7) * m12 - x12 * x7 * t7 * ht8 - x12 * ht7
  have r12 : IsR x12 := by
    rw [e12]
    repeat' (first | assumption | exact IsR_one | exact IsR_two | exact IsR_four | exact IsR_eight | exact IsU_R (by assumption) | apply IsR_add | apply IsR_sub | apply IsR_mul)
  obtain ⟨r98, hr98, e98⟩ := IsU_sub_one (IsU_mul uw9 ut8)
  obtain ⟨K, hK⟩ : ∃ K : ℚ, K = h' + g * (w9 + 2 * w10 + 8 * g * w9 * w10) * H
      - 4 * s * g * t3 * x12 * w8 := ⟨_, rfl⟩
  have uK : IsU K := by
    have e : K = w10 + 2 * (g * w9 * (w8 + w9 + 2 * h') + g * w8 * w10 + 2 * g * w9 * w10
        + 4 * g * g * w8 * w9 * w10 + s * t3 + g * (w10 + 4 * g * w9 * w10) * H
        - 2 * s * g * t3 * x12 * w8) := by
      linear_combination hK + hh + g * w9 * hH
    rw [e]
    apply IsU_add_two uw10
    repeat' (first | assumption | exact IsR_one | exact IsR_two | exact IsR_four | exact IsR_eight | exact IsU_R (by assumption) | apply IsR_add | apply IsR_sub | apply IsR_mul)
  obtain ⟨p', hp'⟩ : ∃ p' : ℚ, p' = -1 - r98 - t8 * K := ⟨_, rfl⟩
  have rp' : IsR p' := by
    rw [hp']
    repeat' (first | assumption | exact IsR_one | exact IsR_two | exact IsR_four | exact IsR_eight | exact IsU_R (by assumption) | apply IsR_add | apply IsR_sub | apply IsR_mul | apply IsR_neg)
  have ex12 : x12 = 1 + 4 * p' := by
    linear_combination -t8 * m12 + t8 * x12 * w8 * e7' - t8 * hH - (x12 + 1) * ht8 - 2 * e98
      + 4 * t8 * hK - 4 * hp'
  subst ex12
  have ee12 : 1 + 2 * p' = -t8 * (w9 + 2 * K) := by linear_combination 2 * hp' + e98
  have ue12 : IsU (1 + 2 * p') := IsU_add_two IsU_one rp'
  -- x13 = 1 + 4 q'
  have m13 : x13 * w9 * x7 = (8 * g * w10 + 1) * H * (1 + 2 * p') := by
    have h : 4 * g * (x13 * w9 * x7 - (8 * g * w10 + 1) * H * (1 + 2 * p')) = 0 := by
      linear_combination x7 * h13 + (8 * g * w10 + 1) * (1 + 4 * p' + 1) * k11
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hg0))
  have s1 : x13 * w9 = -(H * (1 + 2 * p')) - 8 * g * w10 * H * (1 + 2 * p')
      + x13 * w9 * (16 * s * g * t3) := by
    linear_combination (-1 : ℚ) * m13 + x13 * w9 * e7'
  have s2 : H * (1 + 2 * p') = -(w9 + 2 * K) - 2 * w9 * w9 * t8
      - 4 * t8 * (w9 * K + h' * (w9 + 2 * K)) := by
    linear_combination H * ee12 - t8 * (w9 + 2 * K) * hH - (w9 + 2 * K) * ht8
  have e13 : x13 = (8 * g * w10 + 1) * H * (1 + 2 * p') * t9 * t7 := by
    linear_combination (t9 * t7) * m13 - x13 * x7 * t7 * ht9 - x13 * ht7
  have r13 : IsR x13 := by
    rw [e13]
    repeat' (first | assumption | exact IsR_one | exact IsR_two | exact IsR_four | exact IsR_eight | exact IsU_R (by assumption) | apply IsR_add | apply IsR_sub | apply IsR_mul)
  obtain ⟨r, hr, er⟩ := IsU_add_U (IsU_mul uK ut9) (IsU_mul uw9 ut8)
  obtain ⟨q', hq'⟩ : ∃ q' : ℚ, q' = r + t9 * (t8 * (w9 * K + h' * (w9 + 2 * K))
      - 2 * g * w10 * H * (1 + 2 * p') + 4 * s * g * t3 * x13 * w9) := ⟨_, rfl⟩
  have rq' : IsR q' := by
    rw [hq']
    repeat' (first | assumption | exact IsR_one | exact IsR_two | exact IsR_four | exact IsR_eight | exact IsU_R (by assumption) | apply IsR_add | apply IsR_sub | apply IsR_mul)
  have ex13 : x13 = 1 + 4 * q' := by
    linear_combination t9 * s1 - t9 * s2 + (1 + 2 * w9 * t8 - x13) * ht9 + 2 * er - 4 * hq'
  subst ex13
  have ue13 : IsU (1 + 2 * q') := IsU_add_two IsU_one rq'
  -- x14 is a unit
  have m14 : x14 * w10 * x7 = H * (1 + 2 * p') * (1 + 2 * q') := by
    have h : 8 * g * (x14 * w10 * x7 - H * (1 + 2 * p') * (1 + 2 * q')) = 0 := by
      linear_combination x7 * h14 + (1 + 4 * p' + 1) * (1 + 4 * q' + 1) * k11
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hg0))
  have e14 : x14 = H * (1 + 2 * p') * (1 + 2 * q') * t10 * t7 := by
    linear_combination (t10 * t7) * m14 - x14 * x7 * t7 * ht10 - x14 * ht7
  have u14 : IsU x14 := by
    rw [e14]
    exact IsU_mul (IsU_mul (IsU_mul (IsU_mul uH ue12) ue13) ut10) ut7
  refine ⟨⟨?_, ?_, ?_, IsU_R u7, ?_, ?_, ?_⟩, u11, ⟨p', rp', rfl⟩, ⟨q', rq', rfl⟩, u14⟩
  all_goals
    repeat' (first | assumption | exact IsR_one | exact IsR_two | exact IsR_four | exact IsR_eight | exact IsU_R (by assumption) | apply IsR_add | apply IsR_sub | apply IsR_mul)

private theorem step_a (k : ℕ) (u0 : IsU (a (11 * k))) (m1 : IsM (a (11 * k + 1)))
    (m2 : IsM (a (11 * k + 2))) (u3 : IsU (a (11 * k + 3))) :
    (IsR (a (11 * k + 4)) ∧ IsR (a (11 * k + 5)) ∧ IsR (a (11 * k + 6)) ∧ IsR (a (11 * k + 7)) ∧
      IsR (a (11 * k + 8)) ∧ IsR (a (11 * k + 9)) ∧ IsR (a (11 * k + 10))) ∧
      IsU (a (11 * k + 11)) ∧ IsM (a (11 * k + 12)) ∧ IsM (a (11 * k + 13)) ∧
      IsU (a (11 * k + 14)) :=
  step11 (a (11 * k)) (a (11 * k + 1)) (a (11 * k + 2)) (a (11 * k + 3)) (a (11 * k + 4))
    (a (11 * k + 5)) (a (11 * k + 6)) (a (11 * k + 7)) (a (11 * k + 8)) (a (11 * k + 9))
    (a (11 * k + 10)) (a (11 * k + 11)) (a (11 * k + 12)) (a (11 * k + 13)) (a (11 * k + 14))
    (add_pos (a_pos _) one_pos).ne'
    (a_rel (11 * k)) (a_rel (11 * k + 1)) (a_rel (11 * k + 2)) (a_rel (11 * k + 3))
    (a_rel (11 * k + 4)) (a_rel (11 * k + 5)) (a_rel (11 * k + 6)) (a_rel (11 * k + 7))
    (a_rel (11 * k + 8)) (a_rel (11 * k + 9)) (a_rel (11 * k + 10)) u0 m1 m2 u3

private theorem block (k : ℕ) :
    IsU (a (11 * k)) ∧ IsM (a (11 * k + 1)) ∧ IsM (a (11 * k + 2)) ∧ IsU (a (11 * k + 3)) := by
  induction k with
  | zero =>
    have h0 : a 0 = 1 := rfl
    have h1 : a 1 = 1 := rfl
    have h2 : a 2 = 1 := rfl
    have h3 : a 3 = 1 := rfl
    have one : IsM 1 := ⟨0, IsR_zero, by norm_num⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show IsU (a 0)
      rw [h0]; exact IsU_one
    · show IsM (a 1)
      rw [h1]; exact one
    · show IsM (a 2)
      rw [h2]; exact one
    · show IsU (a 3)
      rw [h3]; exact IsU_one
  | succ k ih =>
    obtain ⟨u0, m1, m2, u3⟩ := ih
    have key := step_a k u0 m1 m2 u3
    have e : 11 * (k + 1) = 11 * k + 11 := by ring
    rw [e]
    exact ⟨key.2.1, key.2.2.1, key.2.2.2.1, key.2.2.2.2⟩

private theorem a_R (n : ℕ) : IsR (a n) := by
  obtain ⟨k, i, hi, rfl⟩ : ∃ k i, i < 11 ∧ n = 11 * k + i :=
    ⟨n / 11, n % 11, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 11).symm⟩
  obtain ⟨u0, m1, m2, u3⟩ := block k
  obtain ⟨⟨r4, r5, r6, r7, r8, r9, r10⟩, -⟩ := step_a k u0 m1 m2 u3
  interval_cases i
  · exact IsU_R u0
  · exact IsM_R m1
  · exact IsM_R m2
  · exact IsU_R u3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r10

theorem OMA.solution : type_of% @OMA.S_mo_248604.main := by
  intro n
  exact int_of_R_Z (a_R n) (a_Z n)
