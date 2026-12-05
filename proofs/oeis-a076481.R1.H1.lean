import OMAReductions.R_oeis_a076481_R1

-- Step oeis-a076481.R1.H1: hypothesis H1 of reduction oeis-a076481.R1
-- Credit: @7fff-zip
--
-- H1 is the two-prime case: with x = 3^(a+1) and primes x < q < r < x^2, the equation
--   (x - 1) * sigma(q^b) * sigma(r^c) + 1 = x * q^b * r^c
-- has no solution.  The proof below uses only 3 | x, the size conditions and the primality
-- of q and r; the hypotheses m % 3 = 1, (x - 1) | m - 1 and the primality of (3^a m - 1)/2
-- are not needed.
--
-- Method.  Put Q = q - x, R = r - x, U = 1 + q + ... + q^(b-1), V = 1 + r + ... + r^(c-1)
-- and N = x(x-1) - QR.  The equation is equivalent to  N * U * V = Q * U + R * V  (theorem key).
--   b = c = 1:        (Q+1)(R+1) = x^2 - x + 1, whose divisors are all 1 mod 3, so 3 | q.
--   b = 1, c >= 2:    V divides Q, but V > r > Q.
--   b = 2, c = 1:     impossible modulo 3.
--   b >= 3, c = 1:    U divides R, but U > x^2 > R.
--   b = 2, c >= 3:    V divides Q(q+1) < V.
--   b >= 3, c >= 2:   N = 1 and (U-R)(V-Q) = QR < x^2, impossible by size.
--   b = c = 2:        theorem case22, via the factorisation (N(q+1)-R)(N(r+1)-Q) = QR
--                     and a discriminant squeezed between consecutive squares.

namespace OMA.A076481H1

open Finset

/-- A prime divisor of `x^2 - x + 1`, where `3 ∣ x`, is `1` modulo `3`:
the residue of `x` has multiplicative order `6`. -/
theorem prime_mod_three (p : ℕ) (hp : p.Prime) (x : ℤ) (h3 : (3 : ℤ) ∣ x)
    (hd : (p : ℤ) ∣ x ^ 2 - x + 1) : p % 3 = 1 := by
  have := Fact.mk hp
  have hp3 : p ≠ 3 := by
    rintro rfl
    have h1 : (3 : ℤ) ∣ x ^ 2 - x := Dvd.dvd.sub (dvd_pow h3 two_ne_zero) h3
    have h2 : (3 : ℤ) ∣ 1 := (Int.dvd_add_right h1).mp (by simpa using hd)
    norm_num at h2
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h1 : (x ^ 2 - x + 1) % 2 = 1 := by
      rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩ <;> ring_nf <;> omega
    have h2 : (x ^ 2 - x + 1) % 2 = 0 := Int.emod_eq_zero_of_dvd (by simpa using hd)
    omega
  have hz : ((x : ZMod p)) ^ 2 - (x : ZMod p) + 1 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 - x + 1) p).mpr hd
    push_cast at this
    exact this
  generalize (x : ZMod p) = z at hz
  have h3' : (3 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h')
  have h2' : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hc3 : z ^ 3 = -1 := by linear_combination (z + 1) * hz
  have h6 : z ^ 6 = 1 := by linear_combination (z ^ 3 - 1) * (z + 1) * hz
  have hn3 : z ^ 3 ≠ 1 := by
    intro h
    apply h2'
    linear_combination hc3 - h
  have hn2 : z ^ 2 ≠ 1 := by
    intro h
    apply h3'
    linear_combination (z + 2) * hz + (-z - 1) * h
  have hn1 : z ^ 1 ≠ 1 := by
    intro h
    apply hn2
    rw [pow_one] at h
    rw [h]; ring
  have hdiv : orderOf z ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have hpow : z ^ orderOf z = 1 := pow_orderOf_eq_one z
  have hdvdp : orderOf z ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hz0
  obtain ⟨o, ho⟩ : ∃ o, orderOf z = o := ⟨_, rfl⟩
  rw [ho] at hdiv hpow hdvdp
  have hle : o ≤ 6 := Nat.le_of_dvd (by norm_num) hdiv
  have h2le := hp.two_le
  interval_cases o
  · norm_num at hdiv
  · exact absurd hpow hn1
  · exact absurd hpow hn2
  · exact absurd hpow hn3
  · norm_num at hdiv
  · norm_num at hdiv
  · omega

/-- Every natural divisor of `x^2 - x + 1`, where `3 ∣ x`, is `1` modulo `3`. -/
theorem dvd_mod_three (x : ℤ) (h3 : (3 : ℤ) ∣ x) :
    ∀ d : ℕ, (d : ℤ) ∣ x ^ 2 - x + 1 → d % 3 = 1 := by
  intro d
  induction d using Nat.recOnMul with
  | zero =>
    intro h
    have h0 : x ^ 2 - x + 1 = 0 := by simpa using h
    have h1 : (3 : ℤ) ∣ x ^ 2 - x := Dvd.dvd.sub (dvd_pow h3 two_ne_zero) h3
    have h2 : (3 : ℤ) ∣ 1 := (Int.dvd_add_right h1).mp (by rw [h0]; exact dvd_zero _)
    norm_num at h2
  | one => intro _; rfl
  | prime p hp => exact prime_mod_three p hp x h3
  | mul a b iha ihb =>
    intro h
    push_cast at h
    have ha := iha (dvd_of_mul_right_dvd h)
    have hb := ihb (dvd_of_mul_left_dvd h)
    rw [Nat.mul_mod, ha, hb]

set_option maxHeartbeats 400000 in
/-- The case of two squares: no integer solutions at all. -/
theorem case22 (y Q R N : ℤ) (hy : 10 ≤ y) (hQ : 0 < Q) (hQR : Q < R)
    (hN : N = (y - 1) * (y - 2) - Q * R)
    (hE : N * ((Q + y) * (R + y)) = Q * (Q + y) + R * (R + y)) : False := by
  have hR : 0 < R := by linarith
  have hP : 0 < (Q + y) * (R + y) := by positivity
  have hS : 0 < Q * (Q + y) + R * (R + y) := by positivity
  have hN1 : 1 ≤ N := by
    by_contra h
    push Not at h
    have : N ≤ 0 := by omega
    nlinarith
  have hQRlt : Q * R < y ^ 2 := by nlinarith
  have hQy : Q < y := by
    by_contra h
    push Not at h
    nlinarith
  -- the factorisation
  have hAB : (N * (Q + y) - R) * (N * (R + y) - Q) = Q * R := by
    linear_combination N * hE
  have hB : R < N * (R + y) - Q := by nlinarith
  have hQRpos : 0 < Q * R := by positivity
  have hA0 : 0 < N * (Q + y) - R := by
    by_contra h
    push Not at h
    nlinarith
  have hAQ : N * (Q + y) - R < Q := by
    by_contra h
    push Not at h
    nlinarith
  have hD : (N * (Q + y) - R) * N < Q := by
    have hid : R * (Q - (N * (Q + y) - R) * N) = (N * (Q + y) - R) * (N * y - Q) := by
      linear_combination -1 * hAB
    have h1 : 0 < N * y - Q := by nlinarith
    have h2 : 0 < (N * (Q + y) - R) * (N * y - Q) := mul_pos hA0 h1
    rw [← hid] at h2
    have h3 : 0 < Q - (N * (Q + y) - R) * N := by
      by_contra h
      push Not at h
      nlinarith
    linarith
  have hNQ : N < Q := by
    have h1 : 1 * N ≤ (N * (Q + y) - R) * N :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    linarith
  have hRN : N * y < R := by
    have h1 : 1 * Q ≤ N * Q := mul_le_mul_of_nonneg_right hN1 hQ.le
    linarith
  have hNy : N ^ 2 < y := by
    have h2 : 0 < N * y := by positivity
    have h3 : N * (N * y) < Q * (N * y) := mul_lt_mul_of_pos_right hNQ h2
    have h4 : Q * (N * y) < Q * R := mul_lt_mul_of_pos_left hRN hQ
    by_contra h
    push Not at h
    have h5 : y * y ≤ N ^ 2 * y := mul_le_mul_of_nonneg_right h (by linarith)
    nlinarith
  -- the discriminant
  have ht : (2 * (Q + R) - y * (N - 1)) ^ 2
      = (y * (N + 3)) ^ 2 - 12 * (N + 2) * y - 4 * N ^ 2 + 16 := by
    have hp : Q * R = (y - 1) * (y - 2) - N := by linarith
    have h1 : (2 * (Q + R) - y * (N - 1)) ^ 2 = 4 * (N + 2) * (Q * R) + y ^ 2 * (N + 1) ^ 2 := by
      linear_combination (-4 : ℤ) * hE
    rw [h1, hp]; ring
  set t := 2 * (Q + R) - y * (N - 1) with htdef
  set T := y * (N + 3) with hTdef
  have hT : 40 ≤ T := by nlinarith
  have hup : t ^ 2 < (T - 4) ^ 2 := by nlinarith
  have hlo : (T - 6) ^ 2 < t ^ 2 := by nlinarith
  rw [sq_lt_sq] at hup hlo
  rw [abs_of_pos (by linarith : (0 : ℤ) < T - 4)] at hup
  rw [abs_of_pos (by linarith : (0 : ℤ) < T - 6)] at hlo
  have habs : |t| = T - 5 := by omega
  have hsq : t ^ 2 = (T - 5) ^ 2 := by rw [← habs, sq_abs]
  have hfin : 2 * (2 * N ^ 2 + N * y - 3 * y) = -9 := by
    rw [ht] at hsq
    rw [hTdef] at hsq
    linear_combination (-1 : ℤ) * hsq
  generalize 2 * N ^ 2 + N * y - 3 * y = w at hfin
  omega

/-- The equation rewritten with `U = 1 + q + ... + q^(b-1)` and `V = 1 + r + ... + r^(c-1)`. -/
theorem key (x q r U V u v : ℤ) (hu : u = (q - 1) * U + 1) (hv : v = (r - 1) * V + 1)
    (h : (x - 1) * ((U + u) * (V + v)) + 1 = x * (u * v)) :
    U * V * (x * (x - 1) - (q - x) * (r - x)) = (q - x) * U + (r - x) * V := by
  subst hu hv
  linear_combination h

theorem pos_factor (V k Q : ℤ) (hV : 0 < V) (hQ : 0 < Q) (h : V * k = Q) : 1 ≤ k ∧ V ≤ Q := by
  have hk : 0 < k := by
    by_contra hk
    push Not at hk
    have := mul_nonneg hV.le (by linarith : (0 : ℤ) ≤ -k)
    nlinarith
  refine ⟨hk, ?_⟩
  have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ k from hk) hV.le
  linarith

theorem geo_ge2 (q : ℤ) (hq : 0 ≤ q) (b : ℕ) (hb : 2 ≤ b) :
    1 + q ≤ ∑ i ∈ range b, q ^ i := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hb)
    (fun i _ _ => pow_nonneg hq i)
  simpa [Finset.sum_range_succ] using h

theorem geo_ge3 (q : ℤ) (hq : 0 ≤ q) (b : ℕ) (hb : 3 ≤ b) :
    1 + q + q ^ 2 ≤ ∑ i ∈ range b, q ^ i := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hb)
    (fun i _ _ => pow_nonneg hq i)
  simpa [Finset.sum_range_succ] using h

/-- `b = 1`, `c ≥ 2`. -/
theorem caseA (x q r V : ℤ) (hx : 9 ≤ x) (hq : x < q) (hqr : q < r) (hV : 1 + r ≤ V)
    (hk : 1 * V * (x * (x - 1) - (q - x) * (r - x)) = (q - x) * 1 + (r - x) * V) : False := by
  have h1 : V * ((x * (x - 1) - (q - x) * (r - x)) - (r - x)) = q - x := by
    linear_combination hk
  have := (pos_factor V _ (q - x) (by linarith) (by linarith) h1).2
  linarith

/-- `b ≥ 3`, `c = 1`. -/
theorem caseB3 (x q r U : ℤ) (hx : 9 ≤ x) (hq : x < q) (hqr : q < r) (hr : r < x ^ 2)
    (hU : 1 + q + q ^ 2 ≤ U)
    (hk : U * 1 * (x * (x - 1) - (q - x) * (r - x)) = (q - x) * U + (r - x) * 1) : False := by
  have h1 : U * ((x * (x - 1) - (q - x) * (r - x)) - (q - x)) = r - x := by
    linear_combination hk
  have hq2 : x ^ 2 < q ^ 2 := by nlinarith
  have := (pos_factor U _ (r - x) (by nlinarith) (by linarith) h1).2
  linarith

/-- `b = 2`, `c = 1`: impossible modulo `3`. -/
theorem caseB2 (x q r : ℤ) (h3 : (3 : ℤ) ∣ x) (hq : ¬ (3 : ℤ) ∣ q) (hr : ¬ (3 : ℤ) ∣ r)
    (hk : (1 + q) * 1 * (x * (x - 1) - (q - x) * (r - x)) = (q - x) * (1 + q) + (r - x) * 1) :
    False := by
  have hx0 : ((x : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mpr h3
  have hq0 : ((q : ℤ) : ZMod 3) ≠ 0 := fun h => hq ((ZMod.intCast_zmod_eq_zero_iff_dvd q 3).mp h)
  have hr0 : ((r : ℤ) : ZMod 3) ≠ 0 := fun h => hr ((ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp h)
  have hc := congrArg (Int.cast : ℤ → ZMod 3) hk
  push_cast at hc
  rw [hx0] at hc
  have hdec : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
      (1 + a) * 1 * (0 * (0 - 1) - (a - 0) * (b - 0)) ≠ (a - 0) * (1 + a) + (b - 0) * 1 := by
    decide
  exact hdec _ _ hq0 hr0 hc

/-- `b ≥ 3`, `c ≥ 2`. -/
theorem caseC (x q r U V : ℤ) (hx : 9 ≤ x) (hq : x < q) (hqr : q < r) (hr : r < x ^ 2)
    (hU : 1 + q + q ^ 2 ≤ U) (hV : 1 + r ≤ V)
    (hk : U * V * (x * (x - 1) - (q - x) * (r - x)) = (q - x) * U + (r - x) * V) : False := by
  have hq2 : x ^ 2 < q ^ 2 := by nlinarith
  have hUpos : 0 < U := by nlinarith
  have hVpos : 0 < V := by linarith
  have hQV : q - x < V := by linarith
  have hRU : r - x < U := by linarith
  have hUV : 0 < U * V := mul_pos hUpos hVpos
  have hrhs : 0 < (q - x) * U + (r - x) * V := by
    have h1 : 0 < (q - x) * U := mul_pos (by linarith) hUpos
    have h2 : 0 < (r - x) * V := mul_pos (by linarith) hVpos
    linarith
  have hN1 := (pos_factor (U * V) _ _ hUV hrhs hk).1
  have hlt : (q - x) * U + (r - x) * V < U * V * 2 := by
    have h1 : (q - x) * U < V * U := mul_lt_mul_of_pos_right hQV hUpos
    have h2 : (r - x) * V < U * V := mul_lt_mul_of_pos_right hRU hVpos
    linarith [mul_comm U V]
  have hN2 : x * (x - 1) - (q - x) * (r - x) < 2 := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_left h hUV.le
    linarith
  have hN : x * (x - 1) - (q - x) * (r - x) = 1 := by omega
  rw [hN] at hk
  have hfac : (U - (r - x)) * (V - (q - x)) = (q - x) * (r - x) := by
    linear_combination hk
  have h1 : x + 1 ≤ U - (r - x) := by linarith
  have h2 : x + 1 ≤ V - (q - x) := by linarith
  have h3 := mul_le_mul h1 h2 (by linarith) (by linarith)
  nlinarith

/-- `b = 2`, `c ≥ 3`. -/
theorem caseD (x q r V : ℤ) (hx : 9 ≤ x) (hq : x < q) (hqr : q < r)
    (hV : 1 + r + r ^ 2 ≤ V)
    (hk : (1 + q) * V * (x * (x - 1) - (q - x) * (r - x)) = (q - x) * (1 + q) + (r - x) * V) :
    False := by
  have h1 : V * ((1 + q) * (x * (x - 1) - (q - x) * (r - x)) - (r - x)) = (q - x) * (1 + q) := by
    linear_combination hk
  have hVpos : 0 < V := by nlinarith
  have hpos : 0 < (q - x) * (1 + q) := mul_pos (by linarith) (by linarith)
  have h2 := (pos_factor V _ _ hVpos hpos h1).2
  have h3 : (q - x) * (1 + q) < r * (1 + r) :=
    mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith

/-- The two-prime case of the reduction: the equation has no solutions.  Only `3 ∣ x`,
`x < q < r < x^2` and the primality of `q` and `r` are used. -/
theorem main_aux (a q r b c : ℕ) (ha : 0 < a) (hq : q.Prime) (hr : r.Prime) (hqr : q < r)
    (hb : 0 < b) (hc : 0 < c) (hxq : 3 ^ (a + 1) < q) (hrx : r < (3 ^ (a + 1)) ^ 2)
    (heq : (3 ^ (a + 1) - 1) *
        ((∑ i ∈ Finset.range (b + 1), q ^ i) * (∑ i ∈ Finset.range (c + 1), r ^ i)) + 1
      = 3 ^ (a + 1) * (q ^ b * r ^ c)) : False := by
  have hx9N : 9 ≤ 3 ^ (a + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ, pow_succ]
    omega
  have h3xN : 3 ∣ 3 ^ (a + 1) := dvd_pow_self 3 (by omega)
  have hq3 : ¬ 3 ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
    omega
  have hr3 : ¬ 3 ∣ r := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h
    omega
  -- the equation over the integers
  have hZ : ((3 : ℤ) ^ (a + 1) - 1) *
      ((∑ i ∈ range (b + 1), (q : ℤ) ^ i) * (∑ i ∈ range (c + 1), (r : ℤ) ^ i)) + 1
      = (3 : ℤ) ^ (a + 1) * ((q : ℤ) ^ b * (r : ℤ) ^ c) := by
    have h1 : 1 ≤ 3 ^ (a + 1) := by omega
    have := congrArg (Nat.cast : ℕ → ℤ) heq
    push_cast [Nat.cast_sub h1] at this
    exact this
  have hX9 : (9 : ℤ) ≤ (3 : ℤ) ^ (a + 1) := by exact_mod_cast hx9N
  have h3X : (3 : ℤ) ∣ (3 : ℤ) ^ (a + 1) := dvd_pow_self 3 (by omega)
  have hxq' : (3 : ℤ) ^ (a + 1) < (q : ℤ) := by exact_mod_cast hxq
  have hrx' : (r : ℤ) < ((3 : ℤ) ^ (a + 1)) ^ 2 := by exact_mod_cast hrx
  have hqr' : (q : ℤ) < (r : ℤ) := by exact_mod_cast hqr
  have hq3' : ¬ (3 : ℤ) ∣ (q : ℤ) := by
    intro h
    exact hq3 (by exact_mod_cast h)
  have hr3' : ¬ (3 : ℤ) ∣ (r : ℤ) := by
    intro h
    exact hr3 (by exact_mod_cast h)
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := by positivity
  have hr0 : (0 : ℤ) ≤ (r : ℤ) := by positivity
  -- the shape of the two geometric sums
  have hU1 : b = 1 → (∑ i ∈ range b, (q : ℤ) ^ i) = 1 := by
    rintro rfl
    simp
  have hU2 : b = 2 → (∑ i ∈ range b, (q : ℤ) ^ i) = 1 + (q : ℤ) := by
    rintro rfl
    simp [Finset.sum_range_succ]
  have hU3 : 3 ≤ b → 1 + (q : ℤ) + (q : ℤ) ^ 2 ≤ ∑ i ∈ range b, (q : ℤ) ^ i :=
    geo_ge3 _ hq0 b
  have hV1 : c = 1 → (∑ i ∈ range c, (r : ℤ) ^ i) = 1 := by
    rintro rfl
    simp
  have hV2 : c = 2 → (∑ i ∈ range c, (r : ℤ) ^ i) = 1 + (r : ℤ) := by
    rintro rfl
    simp [Finset.sum_range_succ]
  have hV2' : 2 ≤ c → 1 + (r : ℤ) ≤ ∑ i ∈ range c, (r : ℤ) ^ i := geo_ge2 _ hr0 c
  have hV3 : 3 ≤ c → 1 + (r : ℤ) + (r : ℤ) ^ 2 ≤ ∑ i ∈ range c, (r : ℤ) ^ i :=
    geo_ge3 _ hr0 c
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hZ
  have hu := geom_sum_mul (q : ℤ) b
  have hv := geom_sum_mul (r : ℤ) c
  have hkey := key ((3 : ℤ) ^ (a + 1)) (q : ℤ) (r : ℤ) _ _ ((q : ℤ) ^ b) ((r : ℤ) ^ c)
    (by linear_combination (-1 : ℤ) * hu) (by linear_combination (-1 : ℤ) * hv) hZ
  clear hZ hu hv
  have hbcase : b = 1 ∨ b = 2 ∨ 3 ≤ b := by omega
  have hccase : c = 1 ∨ c = 2 ∨ 3 ≤ c := by omega
  generalize (∑ i ∈ range b, (q : ℤ) ^ i) = U at *
  generalize (∑ i ∈ range c, (r : ℤ) ^ i) = V at *
  rcases hbcase with hb1 | hb2 | hb3 <;> rcases hccase with hc1 | hc2 | hc3
  · -- (1, 1)
    rw [hU1 hb1, hV1 hc1] at hkey
    have hfac : (((q - 3 ^ (a + 1) + 1 : ℕ) : ℤ)) ∣
        ((3 : ℤ) ^ (a + 1)) ^ 2 - (3 : ℤ) ^ (a + 1) + 1 := by
      refine ⟨(r : ℤ) - (3 : ℤ) ^ (a + 1) + 1, ?_⟩
      push_cast [Nat.cast_sub hxq.le]
      linear_combination hkey
    have hmod := dvd_mod_three _ h3X _ hfac
    omega
  · -- (1, 2)
    rw [hU1 hb1] at hkey
    exact caseA _ _ _ V hX9 hxq' hqr' (hV2' (by omega)) hkey
  · -- (1, ≥ 3)
    rw [hU1 hb1] at hkey
    exact caseA _ _ _ V hX9 hxq' hqr' (hV2' (by omega)) hkey
  · -- (2, 1)
    rw [hU2 hb2, hV1 hc1] at hkey
    exact caseB2 _ _ _ h3X hq3' hr3' hkey
  · -- (2, 2)
    rw [hU2 hb2, hV2 hc2] at hkey
    refine case22 ((3 : ℤ) ^ (a + 1) + 1) ((q : ℤ) - (3 : ℤ) ^ (a + 1))
      ((r : ℤ) - (3 : ℤ) ^ (a + 1))
      ((3 : ℤ) ^ (a + 1) * ((3 : ℤ) ^ (a + 1) - 1)
        - ((q : ℤ) - (3 : ℤ) ^ (a + 1)) * ((r : ℤ) - (3 : ℤ) ^ (a + 1)))
      (by linarith) (by linarith) (by linarith) (by ring) ?_
    linear_combination hkey
  · -- (2, ≥ 3)
    rw [hU2 hb2] at hkey
    exact caseD _ _ _ V hX9 hxq' hqr' (hV3 hc3) hkey
  · -- (≥ 3, 1)
    rw [hV1 hc1] at hkey
    exact caseB3 _ _ _ U hX9 hxq' hqr' hrx' (hU3 hb3) hkey
  · -- (≥ 3, 2)
    exact caseC _ _ _ U V hX9 hxq' hqr' hrx' (hU3 hb3) (hV2' (by omega)) hkey
  · -- (≥ 3, ≥ 3)
    exact caseC _ _ _ U V hX9 hxq' hqr' hrx' (hU3 hb3) (hV2' (by omega)) hkey

end OMA.A076481H1

theorem OMA.solution : OMA.R_oeis_a076481_R1.H1 := by
  intro a q r b c ha hq hr hqr hb hc x m hxq hrx _ _ _ heq
  exact OMA.A076481H1.main_aux a q r b c ha hq hr hqr hb hc hxq hrx heq
