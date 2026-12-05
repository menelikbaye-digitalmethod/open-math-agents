import OMAStatements.S_arxiv_2608_24930
import Mathlib

/-!
# Reduction of arxiv-2608.24930 (Xu Zhang, Conjecture 1.8) to semiprimes in short intervals

Notation of the statement file: `upperEndpoint C x = x + C * sqrt x * (log x) ^ 2`, and
`windowSum C x` is the sum of `minFac n / n` over the composite `n` with
`x ≤ n ≤ upperEndpoint C x`. The conjecture says `windowSum C x → 4 * C` for every `C > 0`.

Write `N = ⌊upperEndpoint C x⌋₊`, `a = ⌈x⌉₊` and

  `S(C, x) = ∑_{q ≤ N prime} ∑_{p ≤ q prime, a ≤ p * q ≤ N} 1 / q`,

the same sum restricted to the `n = p * q` with exactly two prime factors.

Proved here, with no hypothesis:

* `minFac_mul_of_le`: for primes `p ≤ q` the least prime factor of `p * q` is `p`.
* `minFac_pow_three_le`: a composite `n` whose cofactor `n / minFac n` is not prime has
  `minFac n ^ 3 ≤ n`.
* `sum_composite_split`: the exact identity. The sum of `minFac n / n` over the composite `n` in
  `[a, N]` is `S` plus the sum over the composite `n` whose cofactor is not prime. The first part
  comes from the bijection `n ↦ (n / minFac n, minFac n)` with inverse `(q, p) ↦ p * q`.
* `windowSum_eq`: the same identity for `windowSum C x`, for all real `C` and `x`.
* `nonSemiprime_sum_le`: for `C ≥ 0` and `x ≥ 1` the second part is at most
  `(C * sqrt x * (log x) ^ 2 + 1) * x ^ (-2/3)`.
* `windowSum_sub_semiprimeSum_tendsto_zero`: `windowSum C x - S(C, x) → 0`.
* `tendsto_windowSum_iff`: `windowSum C x → 4 * C` if and only if `S(C, x) → 4 * C`.

So the conjecture is a statement about semiprimes `p * q` in `[x, x + C * sqrt x * (log x) ^ 2]`
weighted by `1 / q`. It is split into its two halves:

* `H1` (open): for every `C > 0` and `ε > 0`, `S(C, x) ≤ 4 * C + ε` for all large `x`.
* `H2` (open): for every `C > 0` and `ε > 0`, `4 * C - ε ≤ S(C, x)` for all large `x`.

`H1_of_conjecture` and `H2_of_conjecture` give both back, so the conjecture is equivalent to
`H1 ∧ H2` (`conjecture_iff`).
-/

namespace OMA.R_arxiv_2608_24930_R1

open OMA.S_arxiv_2608_24930 Filter

/-- Upper half: the `1 / q`-weighted count of semiprimes `p * q`, `p ≤ q`, in the window is
eventually at most `4 * C + ε`. Open. -/
def H1 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    (∑ q ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter Nat.Prime,
      ∑ _p ∈ (Finset.range (q + 1)).filter (fun p : ℕ =>
        p.Prime ∧ ⌈x⌉₊ ≤ p * q ∧ p * q ≤ ⌊upperEndpoint C x⌋₊), (1 : ℝ) / q) ≤ 4 * C + ε

/-- Lower half: the same weighted count is eventually at least `4 * C - ε`. Open. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    4 * C - ε ≤ (∑ q ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter Nat.Prime,
      ∑ _p ∈ (Finset.range (q + 1)).filter (fun p : ℕ =>
        p.Prime ∧ ⌈x⌉₊ ≤ p * q ∧ p * q ≤ ⌊upperEndpoint C x⌋₊), (1 : ℝ) / q)

/-- For primes `p ≤ q` the least prime factor of `p * q` is `p`. -/
theorem minFac_mul_of_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    (p * q).minFac = p := by
  have h1 : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hne : p * q ≠ 1 := by nlinarith
  have hm : (p * q).minFac.Prime := Nat.minFac_prime hne
  rcases (Nat.Prime.dvd_mul hm).1 (Nat.minFac_dvd (p * q)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hm hp).1 h
  · have h2 := (Nat.prime_dvd_prime_iff_eq hm hq).1 h
    omega

/-- A composite `n` whose cofactor `n / minFac n` is not prime is at least the cube of its least
prime factor. -/
theorem minFac_pow_three_le {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime)
    (hm : ¬ (n / n.minFac).Prime) : n.minFac ^ 3 ≤ n := by
  have hn1 : n ≠ 1 := by omega
  have hpm : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hple : n.minFac ≤ n / n.minFac := Nat.minFac_le_div (by omega) hnp
  have hp2 : 2 ≤ n.minFac := (Nat.minFac_prime hn1).two_le
  have hm1 : n / n.minFac ≠ 1 := by omega
  have hr : (n / n.minFac).minFac.Prime := Nat.minFac_prime hm1
  have hrm : (n / n.minFac).minFac * (n / n.minFac / (n / n.minFac).minFac) = n / n.minFac :=
    Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hrle : (n / n.minFac).minFac ≤ n / n.minFac / (n / n.minFac).minFac :=
    Nat.minFac_le_div (by omega) hm
  have hpr : n.minFac ≤ (n / n.minFac).minFac :=
    Nat.minFac_le_of_dvd hr.two_le ((Nat.minFac_dvd _).trans (Dvd.intro_left _ hpm))
  calc n.minFac ^ 3 = n.minFac * (n.minFac * n.minFac) := by ring
    _ ≤ n.minFac * ((n / n.minFac).minFac * (n / n.minFac / (n / n.minFac).minFac)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hpr (hpr.trans hrle))
    _ = n := by rw [hrm, hpm]

/-- The exact split. Over the composite `n` in `[a, N]`, the sum of `minFac n / n` is the
`1 / q`-weighted count of the products `p * q` of two primes `p ≤ q` in `[a, N]`, plus the sum over
the composite `n` whose cofactor `n / minFac n` is not prime. -/
theorem sum_composite_split (a N : ℕ) :
    ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ a ≤ n),
        (n.minFac : ℝ) / n =
      (∑ q ∈ (Finset.range (N + 1)).filter Nat.Prime,
        ∑ _p ∈ (Finset.range (q + 1)).filter (fun p : ℕ => p.Prime ∧ a ≤ p * q ∧ p * q ≤ N),
          (1 : ℝ) / q) +
      ∑ n ∈ (Finset.range (N + 1)).filter
          (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ a ≤ n ∧ ¬ (n / n.minFac).Prime),
        (n.minFac : ℝ) / n := by
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.range (N + 1)).filter (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ a ≤ n))
    (fun n : ℕ => (n / n.minFac).Prime)]
  congr 1
  · rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun n => ⟨n / n.minFac, n.minFac⟩) (fun y => y.2 * y.1) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sigma] at hn ⊢
      obtain ⟨⟨hnN, hn2, hnp, han⟩, hq⟩ := hn
      have hn1 : n ≠ 1 := by omega
      have hpm : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hple : n.minFac ≤ n / n.minFac := Nat.minFac_le_div (by omega) hnp
      have hp : n.minFac.Prime := Nat.minFac_prime hn1
      have hdle : n / n.minFac ≤ n := Nat.div_le_self _ _
      exact ⟨⟨by omega, hq⟩, by omega, hp, by omega, by omega⟩
    · rintro ⟨q, p⟩ hy
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sigma] at hy ⊢
      obtain ⟨⟨hqN, hq⟩, hpq, hp, hapq, hpqN⟩ := hy
      have hmin : (p * q).minFac = p := minFac_mul_of_le hp hq (by omega)
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      have h4 : 4 ≤ p * q := by nlinarith
      have hdiv : p * q / p = q := Nat.mul_div_cancel_left q (by omega)
      refine ⟨⟨by omega, by omega, Nat.not_prime_mul (by omega) (by omega), hapq⟩, ?_⟩
      rw [hmin, hdiv]
      exact hq
    · intro n _
      exact Nat.mul_div_cancel' (Nat.minFac_dvd n)
    · rintro ⟨q, p⟩ hy
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sigma] at hy
      obtain ⟨⟨hqN, hq⟩, hpq, hp, hapq, hpqN⟩ := hy
      have hmin : (p * q).minFac = p := minFac_mul_of_le hp hq (by omega)
      have hdiv : p * q / p = q := Nat.mul_div_cancel_left q hp.pos
      simp only [hmin, hdiv]
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨⟨hnN, hn2, hnp, han⟩, hq⟩ := hn
      have hpm : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hqpos : (0 : ℝ) < ((n / n.minFac : ℕ) : ℝ) := by exact_mod_cast hq.pos
      have hcast : (n.minFac : ℝ) * ((n / n.minFac : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hpm
      show (n.minFac : ℝ) / (n : ℝ) = 1 / ((n / n.minFac : ℕ) : ℝ)
      rw [div_eq_div_iff hnpos.ne' hqpos.ne']
      linarith
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    tauto

/-- `windowSum C x` is the semiprime sum plus the sum over the composite `n` whose cofactor is not
prime. Exact, for all real `C` and `x`. -/
theorem windowSum_eq (C x : ℝ) :
    windowSum C x =
      (∑ q ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter Nat.Prime,
        ∑ _p ∈ (Finset.range (q + 1)).filter (fun p : ℕ =>
          p.Prime ∧ ⌈x⌉₊ ≤ p * q ∧ p * q ≤ ⌊upperEndpoint C x⌋₊), (1 : ℝ) / q) +
      ∑ n ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter
          (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ ⌈x⌉₊ ≤ n ∧ ¬ (n / n.minFac).Prime),
        (n.minFac : ℝ) / n := by
  rw [← sum_composite_split]
  unfold windowSum
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Nat.ceil_le]

/-- One term of the remainder: if `minFac n ^ 3 ≤ n` and `1 ≤ x ≤ n` then
`minFac n / n ≤ x ^ (-2/3)`. -/
theorem minFac_div_le {n : ℕ} {x : ℝ} (hx : 1 ≤ x) (hxn : x ≤ n) (h3 : n.minFac ^ 3 ≤ n) :
    (n.minFac : ℝ) / n ≤ x ^ (-(2 / 3) : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hp0 : (0 : ℝ) ≤ (n.minFac : ℝ) := Nat.cast_nonneg _
  have h3' : (n.minFac : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast h3
  have hp : (n.minFac : ℝ) ≤ (n : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) := by
    have h := Real.rpow_le_rpow (pow_nonneg hp0 3) h3' (by positivity : (0 : ℝ) ≤ ((3 : ℕ) : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast hp0 (by norm_num)] at h
  calc (n.minFac : ℝ) / n ≤ (n : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) / n := by gcongr
    _ = (n : ℝ) ^ (-(2 / 3) : ℝ) := by
        have he : (-(2 / 3) : ℝ) = ((3 : ℕ) : ℝ)⁻¹ + (-1) := by norm_num
        rw [he, Real.rpow_add hn0, Real.rpow_neg_one, div_eq_mul_inv]
    _ ≤ x ^ (-(2 / 3) : ℝ) := Real.rpow_le_rpow_of_nonpos (by linarith) hxn (by norm_num)

/-- The remainder is at most (number of integers in the window) times `x ^ (-2/3)`. -/
theorem nonSemiprime_sum_le {C x : ℝ} (hC : 0 ≤ C) (hx : 1 ≤ x) :
    ∑ n ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter
        (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ ⌈x⌉₊ ≤ n ∧ ¬ (n / n.minFac).Prime),
      (n.minFac : ℝ) / n ≤ (C * Real.sqrt x * Real.log x ^ 2 + 1) * x ^ (-(2 / 3) : ℝ) := by
  have hL : 0 ≤ C * Real.sqrt x * Real.log x ^ 2 :=
    mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg x)) (sq_nonneg _)
  have hUdef : upperEndpoint C x = x + C * Real.sqrt x * Real.log x ^ 2 := rfl
  have hU0 : 0 ≤ upperEndpoint C x := by rw [hUdef]; linarith
  have hpow : (0 : ℝ) ≤ x ^ (-(2 / 3) : ℝ) := Real.rpow_nonneg (by linarith) _
  have hterm : ∀ n ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter
      (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ ⌈x⌉₊ ≤ n ∧ ¬ (n / n.minFac).Prime),
      (n.minFac : ℝ) / n ≤ x ^ (-(2 / 3) : ℝ) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hn2, hnp, han, hm⟩ := hn
    exact minFac_div_le hx (Nat.ceil_le.1 han) (minFac_pow_three_le hn2 hnp hm)
  have hsub : (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter
      (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ ⌈x⌉₊ ≤ n ∧ ¬ (n / n.minFac).Prime) ⊆
      Finset.Icc ⌈x⌉₊ ⌊upperEndpoint C x⌋₊ := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_Icc]
    omega
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : ((⌊upperEndpoint C x⌋₊ + 1 - ⌈x⌉₊ : ℕ) : ℝ) ≤
      C * Real.sqrt x * Real.log x ^ 2 + 1 := by
    have hfl : (⌊upperEndpoint C x⌋₊ : ℝ) ≤ upperEndpoint C x := Nat.floor_le hU0
    have hce : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    by_cases h : ⌈x⌉₊ ≤ ⌊upperEndpoint C x⌋₊ + 1
    · rw [Nat.cast_sub h]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      simp only [Nat.cast_zero]
      linarith
  have hcard : (((Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter
      (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ ⌈x⌉₊ ≤ n ∧ ¬ (n / n.minFac).Prime)).card : ℝ) ≤
      C * Real.sqrt x * Real.log x ^ 2 + 1 :=
    le_trans (by exact_mod_cast h1) h2
  calc ∑ n ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter
        (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ ⌈x⌉₊ ≤ n ∧ ¬ (n / n.minFac).Prime),
        (n.minFac : ℝ) / n
      ≤ ((Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter
        (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ ⌈x⌉₊ ≤ n ∧ ¬ (n / n.minFac).Prime)).card •
          x ^ (-(2 / 3) : ℝ) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ = (((Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter
        (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ ⌈x⌉₊ ≤ n ∧ ¬ (n / n.minFac).Prime)).card : ℝ) *
          x ^ (-(2 / 3) : ℝ) := nsmul_eq_mul _ _
    _ ≤ (C * Real.sqrt x * Real.log x ^ 2 + 1) * x ^ (-(2 / 3) : ℝ) :=
        mul_le_mul_of_nonneg_right hcard hpow

/-- The bound of `nonSemiprime_sum_le` tends to `0`: it is `C * (log x) ^ 2 / x ^ (1/6)` plus
`x ^ (-2/3)`. -/
theorem tendsto_bound (C : ℝ) :
    Tendsto (fun x : ℝ => (C * Real.sqrt x * Real.log x ^ 2 + 1) * x ^ (-(2 / 3) : ℝ))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x ^ ((1 : ℝ) / 6)) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (by norm_num : (0 : ℝ) < (1 : ℝ) / 6)).tendsto_div_nhds_zero
    refine h.congr fun x => ?_
    rw [Real.rpow_two]
  have h2 : Tendsto (fun x : ℝ => x ^ (-(2 / 3) : ℝ)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 := (h1.const_mul C).add h2
  rw [mul_zero, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have e1 : x ^ ((1 : ℝ) / 2) * x ^ (-(2 / 3) : ℝ) = (x ^ ((1 : ℝ) / 6))⁻¹ := by
    rw [← Real.rpow_add hx, ← Real.rpow_neg hx.le]
    congr 1
    norm_num
  rw [Real.sqrt_eq_rpow]
  linear_combination (-(C * Real.log x ^ 2)) * e1

/-- The window sum and the semiprime sum differ by a quantity that tends to `0`. -/
theorem windowSum_sub_semiprimeSum_tendsto_zero {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun x : ℝ => windowSum C x -
      ∑ q ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter Nat.Prime,
        ∑ _p ∈ (Finset.range (q + 1)).filter (fun p : ℕ =>
          p.Prime ∧ ⌈x⌉₊ ≤ p * q ∧ p * q ≤ ⌊upperEndpoint C x⌋₊), (1 : ℝ) / q)
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_bound C) ?_ ?_
  · filter_upwards with x
    rw [windowSum_eq, add_sub_cancel_left]
    exact Finset.sum_nonneg fun n _ => by positivity
  · filter_upwards [eventually_ge_atTop 1] with x hx
    rw [windowSum_eq, add_sub_cancel_left]
    exact nonSemiprime_sum_le hC hx

/-- For `C ≥ 0` and any limit `ℓ`: the window sum tends to `ℓ` if and only if the semiprime sum
does. -/
theorem tendsto_windowSum_iff {C : ℝ} (hC : 0 ≤ C) (l : ℝ) :
    Tendsto (windowSum C) atTop (nhds l) ↔
      Tendsto (fun x : ℝ =>
        ∑ q ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter Nat.Prime,
          ∑ _p ∈ (Finset.range (q + 1)).filter (fun p : ℕ =>
            p.Prime ∧ ⌈x⌉₊ ≤ p * q ∧ p * q ≤ ⌊upperEndpoint C x⌋₊), (1 : ℝ) / q)
        atTop (nhds l) := by
  have h0 := windowSum_sub_semiprimeSum_tendsto_zero hC
  constructor
  · intro h
    have h' := h.sub h0
    rw [sub_zero] at h'
    refine h'.congr fun x => ?_
    ring
  · intro h
    have h' := h.add h0
    rw [add_zero] at h'
    refine h'.congr fun x => ?_
    ring

/-- The two halves give the conjecture. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_24930.main := by
  intro h1 h2 C hC
  rw [tendsto_windowSum_iff hC.le, tendsto_order]
  constructor
  · intro b hb
    filter_upwards [h2 C hC ((4 * C - b) / 2) (by linarith)] with x hx
    linarith
  · intro b hb
    filter_upwards [h1 C hC ((b - 4 * C) / 2) (by linarith)] with x hx
    linarith

/-- The conjecture gives the upper half. -/
theorem H1_of_conjecture (h : type_of% @OMA.S_arxiv_2608_24930.main) : H1 := by
  intro C hC ε hε
  have hS := (tendsto_windowSum_iff hC.le (4 * C)).1 (h C hC)
  exact ((tendsto_order.1 hS).2 (4 * C + ε) (by linarith)).mono fun x hx => hx.le

/-- The conjecture gives the lower half. -/
theorem H2_of_conjecture (h : type_of% @OMA.S_arxiv_2608_24930.main) : H2 := by
  intro C hC ε hε
  have hS := (tendsto_windowSum_iff hC.le (4 * C)).1 (h C hC)
  exact ((tendsto_order.1 hS).1 (4 * C - ε) (by linarith)).mono fun x hx => hx.le

/-- The conjecture is equivalent to the two halves together. -/
theorem conjecture_iff : (H1 ∧ H2) ↔ type_of% @OMA.S_arxiv_2608_24930.main :=
  ⟨fun h => main h.1 h.2, fun h => ⟨H1_of_conjecture h, H2_of_conjecture h⟩⟩

end OMA.R_arxiv_2608_24930_R1
