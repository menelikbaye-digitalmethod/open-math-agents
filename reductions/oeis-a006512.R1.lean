import OMAStatements.S_oeis_a006512
import Mathlib

-- Reduction oeis-a006512.R1 of A006512: Greater of twin primes.
-- Credit: @hafidh561 (adapts the sieve framework of reductions/TwinPrimes.twin_primes.R1.lean, credit @bluesky314)

/-!
# A006512 via Selberg Divisor-Sieve Moments on `{0, 2}`

`OMA.S_oeis_a006512.main` says the set `S = {p | 3 ≤ p, p prime, p - 2 prime}` is infinite, i.e. the
Twin Prime Conjecture. This reduction is the analogue for A006512 of the merged reduction
`reductions/TwinPrimes.twin_primes.R1.lean` (credit `@bluesky314`), specialized to the admissible
shift pair `{0, 2}` of the Goldston–Pintz–Yıldırım / Selberg sieve framework:

* `H1` (Unconditional twin-tuple Selberg second moment): for every sieve exponent `0 < r < 1/4`
  and `l > 0` with level `R(N) = N^r`, the Hardy–Littlewood twin-prime singular series
  `S2 = ∏_p (1 - |{0, 2} mod p| / p) / (1 - 1 / p)^2 = 2 ∏_{p > 2} (1 - 1 / (p - 1)^2)` is strictly
  positive and governs the dyadic second moment `∑_{n ∈ (N, 2N]} w_N(n) ~ S2 · C(N)`.
  (This `H1` is already proved for `TwinPrimes.twin_primes.R1` in `proofs/TwinPrimes.twin_primes.R1.H1.lean`.)
* `H2` (Parity-breaking prime-weighted twin moment): for some `0 < r < 1/4`, `l > 0`, and `δ > 0`,
  the prime-weighted dyadic moment `∑_{n ∈ (N, 2N]} (θ₀(n) + θ₀(n + 2)) w_N(n)` exceeds the
  single-prime barrier `(S2 + δ) · C(N) · log N` infinitely often.

`main` proves that `H1` and `H2` force `(θ₀(n) + θ₀(n + 2) - log(3N)) w_N(n) > 0` for arbitrarily
large `n ∈ (N, 2N]`, whence both `n` and `n + 2` are simultaneously prime infinitely often; the
greater member `n + 2` then witnesses `S.Infinite`.  So the only genuinely open ingredient is `H2`,
the parity-breaking step.
-/

open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius

namespace OMA.R_oeis_a006512_R1

/-- Unconditional Selberg divisor-sieve second moment for `{0, 2}` with positive Hardy–Littlewood
twin-prime constant `S2`. -/
def H1 : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 / 4 → ∀ l : ℕ, 0 < l →
  let R (N : ℕ) : ℝ := (N : ℝ) ^ r
  let S : Finset ℕ := {0, 2}
  let w (N n : ℕ) : ℝ :=
    ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
        (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
  let C (N : ℕ) : ℝ := (N : ℝ) * (log (R N)) ^ (2 + 2 * l) *
    (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
  let S2 : ℝ := ∏' p : Nat.Primes,
    (1 - ((S.image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
  0 < S2 ∧ Tendsto (fun N => (∑ n ∈ Ioc N (2 * N), w N n) / C N) atTop (𝓝 S2)

/-- Parity-breaking prime-weighted `{0, 2}` Selberg moment lower bound exceeding the single-prime
threshold `S2`. -/
def H2 : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ l : ℕ, 0 < l ∧ ∃ δ : ℝ, 0 < δ ∧
  let R (N : ℕ) : ℝ := (N : ℝ) ^ r
  let S : Finset ℕ := {0, 2}
  let w (N n : ℕ) : ℝ :=
    ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
        (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
  let C (N : ℕ) : ℝ := (N : ℝ) * (log (R N)) ^ (2 + 2 * l) *
    (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
  let S2 : ℝ := ∏' p : Nat.Primes,
    (1 - ((S.image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
  ∃ᶠ N : ℕ in atTop,
    (S2 + δ) * C N * log (N : ℝ) ≤
      ∑ n ∈ Ioc N (2 * N),
        ((if n.Prime then log (n : ℝ) else 0) +
         (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) * w N n

lemma log_three_mul_ratio :
    Tendsto (fun N : ℕ => log (3 * (N : ℝ)) / log (N : ℝ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun N : ℕ => log 3 / log (N : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := log 3)).mul (tendsto_inv_atTop_zero.comp hlog)
  apply (by simpa using tendsto_const_nhds.add hs :
    Tendsto (fun N : ℕ => 1 + log 3 / log (N : ℝ)) atTop (𝓝 1)).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  rw [Real.log_mul (by norm_num) (by positivity), add_div, div_self (Real.log_pos hN').ne']
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006512.main := by
  classical
  intro hmass hprime
  obtain ⟨r, hr0, hr4, l, hl, δ, hδ, hfreq⟩ := hprime
  obtain ⟨hS2_pos, hA_lim⟩ := hmass r hr0 hr4 l hl
  let R (N : ℕ) : ℝ := (N : ℝ) ^ r
  let S : Finset ℕ := {0, 2}
  let w (N n : ℕ) : ℝ :=
    ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
        (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
  let C (N : ℕ) : ℝ := (N : ℝ) * (log (R N)) ^ (2 + 2 * l) *
    (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
  let S2 : ℝ := ∏' p : Nat.Primes,
    (1 - ((S.image (fun a => a % (p : ℕ))).card : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
  let A (N : ℕ) : ℝ := ∑ n ∈ Ioc N (2 * N), w N n
  let θ0 (m : ℕ) : ℝ := if m.Prime then log (m : ℝ) else 0
  let B (N : ℕ) : ℝ := ∑ n ∈ Ioc N (2 * N), (θ0 n + θ0 (n + 2)) * w N n
  have hprod : Tendsto (fun N : ℕ => (A N / C N) * (log (3 * (N : ℝ)) / log (N : ℝ)))
      atTop (𝓝 S2) := by
    simpa only [mul_one] using hA_lim.mul log_three_mul_ratio
  have hev_upper : ∀ᶠ N : ℕ in atTop,
      (A N / C N) * (log (3 * (N : ℝ)) / log (N : ℝ)) < S2 + δ :=
    hprod.eventually (Iio_mem_nhds (by linarith))
  rw [Set.infinite_iff_exists_gt]
  intro M
  have hev_M : ∀ᶠ N : ℕ in atTop, max M 2 ≤ N := eventually_ge_atTop (max M 2)
  obtain ⟨N, hfreqN, hltN, hMN⟩ := (hfreq.and_eventually (hev_upper.and hev_M)).exists
  have hN2 : 2 ≤ N := (le_max_right M 2).trans hMN
  have hMN' : M ≤ N := (le_max_left M 2).trans hMN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < log (N : ℝ) := Real.log_pos hN1
  have hR1 : 1 < R N := Real.one_lt_rpow hN1 hr0
  have hlogR : 0 < log (R N) := Real.log_pos hR1
  have hch : 0 < Nat.choose (2 * l) l := Nat.choose_pos (by omega)
  have hC_pos : 0 < C N := by dsimp only [C]; positivity
  have hnorm_pos : 0 < C N * log (N : ℝ) := mul_pos hC_pos hlogN
  have hA_bound : log (3 * (N : ℝ)) * A N < (S2 + δ) * C N * log (N : ℝ) := by
    have hdiv : (log (3 * (N : ℝ)) * A N) / (C N * log (N : ℝ)) < S2 + δ := by
      have heq : (log (3 * (N : ℝ)) * A N) / (C N * log (N : ℝ)) =
          (A N / C N) * (log (3 * (N : ℝ)) / log (N : ℝ)) := by
        rw [div_mul_div_comm, mul_comm (A N)]
      rwa [heq]
    have hmul := (div_lt_iff₀ hnorm_pos).mp hdiv
    linarith
  have hB_gt : log (3 * (N : ℝ)) * A N < B N := hA_bound.trans_le hfreqN
  have hdiff_pos : 0 < ∑ n ∈ Ioc N (2 * N), ((θ0 n + θ0 (n + 2)) - log (3 * (N : ℝ))) * w N n := by
    have hid : B N - log (3 * (N : ℝ)) * A N =
        ∑ n ∈ Ioc N (2 * N), ((θ0 n + θ0 (n + 2)) - log (3 * (N : ℝ))) * w N n := by
      dsimp only [A, B]
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      ring
    linarith
  obtain ⟨n, hn, hterm_pos⟩ := exists_lt_of_sum_lt (s := Ioc N (2 * N)) (f := fun _ => (0 : ℝ))
    (by simpa only [sum_const_zero] using hdiff_pos)
  have hn_gt_N : N < n := (mem_Ioc.mp hn).1
  have hn_le_2N : n ≤ 2 * N := (mem_Ioc.mp hn).2
  have hw_nn : 0 ≤ w N n := by dsimp only [w]; positivity
  have hθ_gt : log (3 * (N : ℝ)) < θ0 n + θ0 (n + 2) := by
    by_contra! hle
    have hnp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hw_nn
    exact (not_lt_of_ge hnp) hterm_pos
  have hθ_le_n : θ0 n ≤ log (3 * (N : ℝ)) := by
    dsimp only [θ0]
    split_ifs with hp
    · apply Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
      exact_mod_cast (show n ≤ 3 * N by omega)
    · exact Real.log_nonneg (by linarith)
  have hθ_le_n2 : θ0 (n + 2) ≤ log (3 * (N : ℝ)) := by
    dsimp only [θ0]
    split_ifs with hp
    · apply Real.log_le_log (by exact_mod_cast (show 0 < n + 2 by omega))
      exact_mod_cast (show n + 2 ≤ 3 * N by omega)
    · exact Real.log_nonneg (by linarith)
  have hn_prime : n.Prime := by
    by_contra hnp
    have h0 : θ0 n = 0 := if_neg hnp
    linarith
  have hn2_prime : (n + 2).Prime := by
    by_contra hnp
    have h0 : θ0 (n + 2) = 0 := if_neg hnp
    linarith
  have hthree : 3 ≤ n + 2 := by have := Nat.Prime.two_le hn_prime; omega
  have hsub : Nat.Prime (n + 2 - 2) := by simpa using hn_prime
  exact ⟨n + 2, ⟨hthree, hn2_prime, hsub⟩, by omega⟩

end OMA.R_oeis_a006512_R1
