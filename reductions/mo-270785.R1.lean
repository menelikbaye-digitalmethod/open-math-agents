import OMAStatements.S_mo_270785
import Mathlib

/-!
# Truncated complementary Bell numbers: a congruence, Wilf's conjecture and a smooth residue

Fix `r ≥ 2` and let `a` solve `a 0 = 1`, `a (n+1) = -∑_{k ≤ min n (r-1)} C(n,k) a (n-k)`, so that
`∑ a n x^n/n! = exp(-(x + x^2/2! + ⋯ + x^r/r!))` (MathOverflow 270785, Question 1). This file proves:

* For a prime `p > r`, `a (n + p) ≡ a p * a n (mod p)`. Proof: over `ZMod p` put
  `g = ∑_{k<r} X^k/k!` and `T P = P' - g P` (formally `T = e^f D e^(-f)` with `f' = g`). Then
  `T^[n] P = ∑_j C(n,j) T^[n-j] 1 * D^j P` (Leibniz), so the constant terms of `Q n = T^[n] 1`
  satisfy the recurrence of `a`, that is `(Q n).eval 0 = a n`; and in characteristic `p` all
  `C(p,j)` with `0 < j < p` and `D^p` vanish, so `Q (n + p) = Q p * Q n`.
* With `H1` (`a p ≡ -1 mod p`) this gives `a (n + p * k) ≡ (-1)^k a n (mod p)`. Since
  `a 0 = 1`, `a 1 = -1`, `a 3 ∈ {1, 2}` and `a 4 ∈ {1, 2, -2}`, a zero `a n = 0` with `n ≥ 5`
  forces every prime factor of `n (n-1) (n-3) (n-4)` to be at most `r`.
* For `r ≤ 4` this is impossible: one of `n, n-1, n-3, n-4` is coprime to `6` and larger than `1`.
  So the cases `r = 2` (Hermite numbers `He_n(-1)`), `r = 3` and `r = 4` follow from `H1` alone
  (theorem `small_r`).
* For `n ≤ r` the truncation is invisible and `a n` is the complementary Bell (Uppuluri-Carpenter)
  number, so this range is exactly Wilf's conjecture (`H2`).
* What remains is `H3`: `r ≥ 5`, `n > r`, and `n (n-1) (n-3) (n-4)` is `r`-smooth. By Størmer's
  theorem on consecutive smooth numbers this is a finite set of `n` for each fixed `r`.

The congruence `a (n+p) ≡ -a n (mod p)` and the resulting smooth-pair restriction were sketched
(combinatorially, by a `p`-cycle acting on set partitions) in an earlier desk note on this problem;
the operator proof and the reduction are new here.
-/

namespace OMA.R_mo_270785_R1

open Polynomial Finset

/-- Leibniz expansion of the iterates of `T P = P' - g P`. -/
theorem T_iter {R : Type*} [CommRing R] (g : R[X]) (T : R[X] → R[X])
    (hT : ∀ P, T P = derivative P - g * P) (P : R[X]) (n : ℕ) :
    T^[n] P = ∑ j ∈ range (n + 1), (n.choose j : R[X]) * (T^[n - j] 1 * derivative^[j] P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key := Finset.sum_choose_succ_mul (fun i m => T^[m] (1 : R[X]) * derivative^[i] P) n
    rw [show n + 1 + 1 = n + 2 by ring, key, Function.iterate_succ_apply', ih, hT]
    simp only [derivative_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 1 - i = (n - i) + 1 by omega, Function.iterate_succ_apply' T,
      Function.iterate_succ_apply' (⇑derivative), hT]
    simp only [derivative_mul, derivative_natCast, zero_mul, zero_add]
    ring

/-- In characteristic `p`, the `p`-th derivative of a polynomial vanishes. -/
theorem iterate_derivative_char {p : ℕ} [hp : Fact p.Prime] (P : (ZMod p)[X]) :
    derivative^[p] P = 0 := by
  ext m
  rw [coeff_iterate_derivative, coeff_zero, nsmul_eq_mul]
  have h : (((m + p).descFactorial p : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr
      (dvd_trans (Nat.dvd_factorial hp.out.pos le_rfl) (Nat.factorial_dvd_descFactorial _ _))
  rw [h, zero_mul]

/-- In characteristic `p`, `T^[n + p] 1 = T^[p] 1 * T^[n] 1`. -/
theorem T_iter_add_p {p : ℕ} [hp : Fact p.Prime] (g : (ZMod p)[X])
    (T : (ZMod p)[X] → (ZMod p)[X]) (hT : ∀ P, T P = derivative P - g * P) (n : ℕ) :
    T^[n + p] 1 = T^[p] 1 * T^[n] 1 := by
  rw [add_comm, Function.iterate_add_apply, T_iter g T hT]
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro j hj hj0
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases lt_or_eq_of_le hjp with hlt | heq
    · have : ((p.choose j : ℕ) : (ZMod p)[X]) = 0 :=
        (CharP.cast_eq_zero_iff (ZMod p)[X] p _).mpr (hp.out.dvd_choose_self hj0 hlt)
      rw [this, zero_mul]
    · subst heq
      rw [iterate_derivative_char, mul_zero, mul_zero]

/-- `D^j g` at `0` is `1` for `j < r` and `0` otherwise. -/
theorem eval_iterate_derivative_g {p : ℕ} [hp : Fact p.Prime] (r : ℕ) (hrp : r < p)
    (g : (ZMod p)[X]) (hg : g = ∑ k ∈ range r, C ((k.factorial : ZMod p)⁻¹) * X ^ k) (j : ℕ) :
    (derivative^[j] g).eval 0 = if j < r then 1 else 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, hg,
    finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hj
  · have hne : ((j.factorial : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
      omega
    rw [nsmul_eq_mul, mul_inv_cancel₀ hne]
  · simp

/-- The constant terms of `T^[n] 1` are the numbers `a n` reduced mod `p`. -/
theorem eval_zero_iter {p : ℕ} [hp : Fact p.Prime] (r : ℕ) (hr : 1 ≤ r) (hrp : r < p)
    (a : ℕ → ℤ) (h0 : a 0 = 1)
    (hrec : ∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k))
    (g : (ZMod p)[X]) (hg : g = ∑ k ∈ range r, C ((k.factorial : ZMod p)⁻¹) * X ^ k)
    (T : (ZMod p)[X] → (ZMod p)[X]) (hT : ∀ P, T P = derivative P - g * P) (n : ℕ) :
    (T^[n] 1).eval 0 = (a n : ZMod p) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · simp [h0]
  · have hT1 : T 1 = -g := by rw [hT]; simp
    rw [Function.iterate_succ_apply, hT1, T_iter g T hT, hrec]
    simp only [eval_finsetSum, eval_mul, eval_natCast, iterate_derivative_neg, eval_neg,
      eval_iterate_derivative_g r hrp g hg]
    have hset : range (min n (r - 1) + 1) = (range (n + 1)).filter (fun j => j < r) := by
      ext j; simp only [mem_range, mem_filter]; omega
    push_cast
    rw [hset, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [ih (n - j) (by omega)]
    split_ifs <;> ring

/-- Given `a p ≡ -1 (mod p)` for one prime `p > r`: `a (m + p k) ≡ (-1)^k a m (mod p)`. -/
theorem shift_cong (r : ℕ) (hr : 2 ≤ r) (a : ℕ → ℤ) (h0 : a 0 = 1)
    (hrec : ∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k))
    (q : ℕ) (hq : q.Prime) (hrq : r < q) (hq1 : (q : ℤ) ∣ a q + 1) (m k : ℕ) :
    ((a (m + q * k) : ℤ) : ZMod q) = (-1) ^ k * (a m : ZMod q) := by
  have := Fact.mk hq
  have hA := fun n => eval_zero_iter (p := q) r (by omega) hrq a h0 hrec _ rfl
    (fun P => derivative P - (∑ k ∈ range r, C ((k.factorial : ZMod q)⁻¹) * X ^ k) * P)
    (fun P => rfl) n
  have hqa : ((a q : ℤ) : ZMod q) = -1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a q + 1) q).mpr hq1
    push_cast at this
    linear_combination this
  have step : ∀ m, ((a (m + q) : ℤ) : ZMod q) = -(a m : ZMod q) := by
    intro m
    rw [← hA, T_iter_add_p _ _ (fun P => rfl), eval_mul, hA, hA, hqa]
    ring
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + q * (k + 1) = (m + q * k) + q by ring, step, ih]
    ring

/-- `H1` (a Fermat-type congruence; proved in the step file): for every prime `p > r`,
`a p ≡ -1 (mod p)`. -/
def H1 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (a : ℕ → ℤ), a 0 = 1 →
    (∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k)) →
    ∀ p : ℕ, p.Prime → r < p → (p : ℤ) ∣ a p + 1

/-- `H2`: Wilf's conjecture. The complementary Bell numbers `B̃ n = ∑_k (-1)^k S(n,k)`
(`B̃ 0 = 1`, `B̃ (n+1) = -∑_{k ≤ n} C(n,k) B̃ (n-k)`) vanish only at `n = 2`. Open; it is known that
there is at most one further zero (J. An, arXiv:0807.2150; N. C. Alexander; Amdeberhan, De Angelis
and Moll 2013). -/
def H2 : Prop :=
  ∀ (b : ℕ → ℤ), b 0 = 1 →
    (∀ n, b (n + 1) = -∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * b (n - k)) →
    ∀ n, 3 ≤ n → b n ≠ 0

/-- `H3`: the residual case `r ≥ 5`, `n > r`, with every prime factor of `n (n-1) (n-3) (n-4)` at
most `r` (a finite set of `n` for each `r`, by Størmer's theorem). -/
def H3 : Prop :=
  ∀ (r : ℕ), 5 ≤ r → ∀ (a : ℕ → ℤ), a 0 = 1 →
    (∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k)) →
    ∀ n, r < n → (∀ q : ℕ, q.Prime → q ∣ n * (n - 1) * (n - 3) * (n - 4) → q ≤ r) → a n ≠ 0

/-- The untruncated recurrence has a solution (the complementary Bell numbers). -/
theorem exists_untruncated : ∃ b : ℕ → ℤ, b 0 = 1 ∧
    ∀ n, b (n + 1) = -∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * b (n - k) := by
  refine ⟨Nat.strongRec (motive := fun _ => ℤ) (fun n ih => if n = 0 then 1 else
    -∑ k ∈ range n, ((n - 1).choose k : ℤ) * (if h : n - 1 - k < n then ih (n - 1 - k) h else 0)),
    ?_, ?_⟩
  · rw [Nat.strongRec_eq]; simp
  · intro n
    rw [Nat.strongRec_eq]
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [dif_pos (by omega)]

/-- For `n ≥ 5` some prime `q ≥ 5` divides `n (n-1) (n-3) (n-4)`. -/
theorem exists_large_prime (n : ℕ) (hn : 5 ≤ n) :
    ∃ q, q.Prime ∧ 5 ≤ q ∧ q ∣ n * (n - 1) * (n - 3) * (n - 4) := by
  have d0 : n ∣ n * (n - 1) * (n - 3) * (n - 4) :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_mul_right _ _) _) _
  have d1 : n - 1 ∣ n * (n - 1) * (n - 3) * (n - 4) :=
    Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_mul_left _ _) _) _
  have d3 : n - 3 ∣ n * (n - 1) * (n - 3) * (n - 4) :=
    Dvd.dvd.mul_right (dvd_mul_left _ _) _
  have d4 : n - 4 ∣ n * (n - 1) * (n - 3) * (n - 4) := dvd_mul_left _ _
  obtain ⟨m, hm, hm1, hm2, hm3⟩ : ∃ m, m ∣ n * (n - 1) * (n - 3) * (n - 4) ∧ m ≠ 1 ∧
      ¬ 2 ∣ m ∧ ¬ 3 ∣ m := by
    have : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
    rcases this with h | h | h | h | h | h
    · exact ⟨n - 1, d1, by omega, by omega, by omega⟩
    · exact ⟨n, d0, by omega, by omega, by omega⟩
    · exact ⟨n - 3, d3, by omega, by omega, by omega⟩
    · exact ⟨n - 4, d4, by omega, by omega, by omega⟩
    · exact ⟨n - 3, d3, by omega, by omega, by omega⟩
    · exact ⟨n, d0, by omega, by omega, by omega⟩
  refine ⟨m.minFac, Nat.minFac_prime hm1, ?_, dvd_trans (Nat.minFac_dvd m) hm⟩
  have hp := Nat.minFac_prime hm1
  have h2 : m.minFac ≠ 2 := fun h => hm2 (h ▸ Nat.minFac_dvd m)
  have h3 : m.minFac ≠ 3 := fun h => hm3 (h ▸ Nat.minFac_dvd m)
  have h4 : m.minFac ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
  have := hp.two_le
  omega

/-- The first values: `a 1 = -1`, `a 2 = 0`, `a 3 ∈ {1, 2}`, `a 4 ∈ {1, 2, -2}`. -/
theorem small_values (r : ℕ) (hr : 2 ≤ r) (a : ℕ → ℤ) (h0 : a 0 = 1)
    (hrec : ∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k)) :
    a 1 = -1 ∧ a 2 = 0 ∧ (a 3 = 1 ∨ a 3 = 2) ∧ (a 4 = 1 ∨ a 4 = 2 ∨ a 4 = -2) := by
  have ha1 : a 1 = -1 := by
    have e := hrec 0
    simp [h0] at e
    exact e
  have ha2 : a 2 = 0 := by
    have e := hrec 1
    rw [show min 1 (r - 1) = 1 by omega] at e
    simp [Finset.sum_range_succ, h0, ha1] at e
    exact e
  have ha3 : a 3 = 1 ∨ a 3 = 2 := by
    have e := hrec 2
    rcases (show r = 2 ∨ 3 ≤ r by omega) with rfl | h3r
    · simp [Finset.sum_range_succ, ha1, ha2] at e
      right; linarith
    · rw [show min 2 (r - 1) = 2 by omega] at e
      simp [Finset.sum_range_succ, ha1, ha2] at e
      left; linarith
  have ha4 : a 4 = 1 ∨ a 4 = 2 ∨ a 4 = -2 := by
    have e := hrec 3
    rcases (show r = 2 ∨ r = 3 ∨ 4 ≤ r by omega) with rfl | rfl | h4r
    · have e3 := hrec 2
      simp [Finset.sum_range_succ, ha1, ha2] at e3 e
      right; right; linarith
    · have e3 := hrec 2
      simp [Finset.sum_range_succ, ha1, ha2] at e3 e
      right; left; linarith
    · have e3 := hrec 2
      rw [show min 3 (r - 1) = 3 by omega] at e
      rw [show min 2 (r - 1) = 2 by omega] at e3
      simp [Finset.sum_range_succ, ha1, ha2] at e3 e
      left; linarith
  exact ⟨ha1, ha2, ha3, ha4⟩

/-- Given `H1`, a zero `a n = 0` with `n ≠ 2` has `n ≥ 5`, and no prime `q > r` divides
`n (n-1) (n-3) (n-4)`. -/
theorem zero_restrict (h1 : H1) (r : ℕ) (hr : 2 ≤ r) (a : ℕ → ℤ) (h0 : a 0 = 1)
    (hrec : ∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k))
    (n : ℕ) (han : a n = 0) (hn2 : n ≠ 2) :
    5 ≤ n ∧ ∀ q, q.Prime → r < q → q ∣ n * (n - 1) * (n - 3) * (n - 4) → False := by
  obtain ⟨ha1, -, ha3, ha4⟩ := small_values r hr a h0 hrec
  have hn5 : 5 ≤ n := by
    rcases (show n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with h | h | h | h | h
    · rw [h, h0] at han; exact absurd han one_ne_zero
    · rw [h, ha1] at han; exact absurd han (by norm_num)
    · rw [h] at han; rcases ha3 with h' | h' <;> rw [h'] at han <;> exact absurd han (by norm_num)
    · rw [h] at han
      rcases ha4 with h' | h' | h' <;> rw [h'] at han <;> exact absurd han (by norm_num)
    · exact h
  -- a prime `q > r` cannot divide `n (n - 1) (n - 3) (n - 4)`
  have key : ∀ q, q.Prime → r < q → q ∣ n * (n - 1) * (n - 3) * (n - 4) → False := by
    intro q hq hrq hdvd
    have := Fact.mk hq
    have hq3 : 3 ≤ q := by omega
    obtain ⟨j, hj, hjd⟩ : ∃ j, (j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4) ∧ q ∣ n - j := by
      rcases hq.dvd_mul.mp hdvd with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · rcases hq.dvd_mul.mp h with h | h
          · exact ⟨0, by omega, by simpa using h⟩
          · exact ⟨1, by omega, h⟩
        · exact ⟨3, by omega, h⟩
      · exact ⟨4, by omega, h⟩
    obtain ⟨k, hk⟩ := hjd
    have hn : n = j + q * k := by omega
    have hs := shift_cong r hr a h0 hrec q hq hrq (h1 r hr a h0 hrec q hq hrq) j k
    rw [← hn, han] at hs
    have hval : a j = 1 ∨ a j = -1 ∨ a j = 2 ∨ a j = -2 := by
      rcases hj with rfl | rfl | rfl | rfl
      · left; exact h0
      · right; left; exact ha1
      · rcases ha3 with h | h
        · left; exact h
        · right; right; left; exact h
      · rcases ha4 with h | h | h
        · left; exact h
        · right; right; left; exact h
        · right; right; right; exact h
    have hne : ((a j : ℤ) : ZMod q) ≠ 0 := by
      intro h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      have hpos : 0 < |a j| := by
        rcases hval with h' | h' | h' | h' <;> rw [h'] <;> norm_num
      have hle := Int.le_of_dvd hpos ((dvd_abs _ _).mpr h)
      have habs : |a j| ≤ 2 := by
        rcases hval with h' | h' | h' | h' <;> rw [h'] <;> norm_num
      omega
    have hu : ((-1 : ZMod q) ^ k) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    push_cast at hs
    exact hne (by
      rcases mul_eq_zero.mp hs.symm with h | h
      · exact absurd h hu
      · exact h)
  exact ⟨hn5, key⟩

/-- The cases `r = 2, 3, 4` (for `r = 2`, `a n = He_n(-1)`) follow from `H1` alone. -/
theorem small_r : H1 → ∀ (r : ℕ), 2 ≤ r → r ≤ 4 → ∀ (a : ℕ → ℤ), a 0 = 1 →
    (∀ n, a (n + 1) = -∑ k ∈ Finset.range (min n (r - 1) + 1), (n.choose k : ℤ) * a (n - k)) →
    ∀ n, a n = 0 ↔ n = 2 := by
  intro h1 r hr hr4 a h0 hrec n
  constructor
  · intro han
    by_contra hn2
    obtain ⟨hn5, key⟩ := zero_restrict h1 r hr a h0 hrec n han hn2
    obtain ⟨q, hq, hq5, hdvd⟩ := exists_large_prime n hn5
    exact key q hq (by omega) hdvd
  · rintro rfl
    exact (small_values r hr a h0 hrec).2.1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_270785.main := by
  intro h1 h2 h3 r hr a h0 hrec n
  constructor
  · intro han
    by_contra hn2
    obtain ⟨hn5, key⟩ := zero_restrict h1 r hr a h0 hrec n han hn2
    rcases le_or_gt n r with hnr | hnr
    · -- `n ≤ r`: here `a n` is the complementary Bell number, so Wilf's conjecture applies
      obtain ⟨b, hb0, hbrec⟩ := exists_untruncated
      have agree : ∀ m, m ≤ r → a m = b m := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
        rcases m with _ | m
        · intro _; rw [h0, hb0]
        · intro hm
          rw [hrec, hbrec, show min m (r - 1) = m by omega]
          congr 1
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hk' := Finset.mem_range.mp hk
          rw [ih (m - k) (by omega) (by omega)]
      exact h2 b hb0 hbrec n (by omega) (by rw [← agree n hnr]; exact han)
    · rcases le_or_gt 5 r with hr5 | hr5
      · exact h3 r hr5 a h0 hrec n hnr (fun q hq hdvd => by
          by_contra hlt
          exact key q hq (by omega) hdvd) han
      · obtain ⟨q, hq, hq5, hdvd⟩ := exists_large_prime n hn5
        exact key q hq (by omega) hdvd
  · rintro rfl
    exact (small_values r hr a h0 hrec).2.1

end OMA.R_mo_270785_R1
