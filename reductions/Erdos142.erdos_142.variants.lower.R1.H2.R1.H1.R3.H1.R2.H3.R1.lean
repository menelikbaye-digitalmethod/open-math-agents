import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2

/-!
# From the prime-field bound to the interval threshold (`k ≥ 5`, log-log form)

The target says that, for every `k ≥ 5`, every `S ⊆ [1, N]` with more than
`N * exp (-c * (log log N) ^ A)` elements contains a `k`-term progression, for all large `N`.
It follows from the same saving for `k`-AP-free subsets of `ZMod p`, `p` prime, by the usual
embedding:

1. `H1` (embedding): a `k`-AP-free subset of `[1, N]`, reduced modulo a prime `p > 2 N`, stays
   `k`-AP-free in `ZMod p`. Consecutive gaps of a progression modulo `p` through the image are
   congruent modulo `p` and differ by less than `p`, so they are equal integers. This is elementary.
2. `H2` (prime-field saving): for every `k ≥ 5` there are `A > 1` and `c > 0` such that, for
   all large primes `p`, every `k`-AP-free `E ⊆ ZMod p` has `|E| ≤ p * exp (-c * (log log p) ^ A)`.

Given a `k`-AP-free `S ⊆ [1, N]`, Bertrand's postulate gives a prime `p` with `2 N < p ≤ 4 N`.
`S` embeds into `ZMod p` (`H1`), so `H2` gives `|S| ≤ p * exp (-c * (log log p) ^ A)`, which is
at most `4 * N * exp (-c * (log log N) ^ A)` (`log log p ≥ log log N ≥ 0` for `N ≥ 3`). The factor `4`
is absorbed by halving `c` once `(log log N) ^ A ≥ 2 * log 4 / c`.
-/

-- Credit: @SulkBash

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2_H3_R1

open Filter

/-- Embedding: a `k`-AP-free subset of `[1, N]` stays `k`-AP-free modulo a prime `p > 2 N`. -/
def H1 : Prop :=
  ∀ k N p : ℕ, 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Super-polylogarithmic saving for `k`-AP-free subsets of `ZMod p` (`k ≥ 5`). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2.H3 := by
  intro h1 h2 k hk
  obtain ⟨A, c, hA, hc, hev⟩ := h2 k hk
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hev
  have hA0 : 0 < A := by linarith
  refine ⟨A, c / 2, hA, by positivity, ?_⟩
  have hLA : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ A) atTop atTop :=
    (tendsto_rpow_atTop hA0).comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop P₀, eventually_ge_atTop 3,
    hLA.eventually_ge_atTop (2 * Real.log 4 / c)] with N hNP hN3 hNL
  intro S hS hbig
  by_contra hno
  have hk2 : 2 ≤ k := by omega
  -- a prime `p` with `2 N < p ≤ 4 N`
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  obtain ⟨E, hEc, hEfree⟩ := h1 k N p hk2 hlt S hS hno
  have hbound := hP₀ p (by omega) hp E hEfree
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hP1 : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show N ≤ p by omega)
  have hP4 : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
    have he : Real.exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9
      have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hlog : Real.log (N : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hN0 hP1
  have hll : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (p : ℝ)) :=
    Real.log_le_log (by linarith) hlog
  have hll0 : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hlogN1
  set X := Real.log (Real.log (N : ℝ)) ^ A with hX
  have hrp : X ≤ Real.log (Real.log (p : ℝ)) ^ A := Real.rpow_le_rpow hll0 hll hA0.le
  have hexp : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ≤ Real.exp (-c * X) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hrp hc.le
    linarith
  have habs : 4 * Real.exp (-c * X) ≤ Real.exp (-(c / 2) * X) := by
    have h4 : (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
    rw [h4, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := (div_le_iff₀ hc).mp hNL
    nlinarith
  have hS' : (S.card : ℝ) ≤ (N : ℝ) * Real.exp (-(c / 2) * X) := by
    calc (S.card : ℝ) = (E.card : ℝ) := by rw [hEc]
      _ ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) := hbound
      _ ≤ (4 * (N : ℝ)) * Real.exp (-c * X) :=
          mul_le_mul hP4 hexp (Real.exp_nonneg _) (by positivity)
      _ = (N : ℝ) * (4 * Real.exp (-c * X)) := by ring
      _ ≤ (N : ℝ) * Real.exp (-(c / 2) * X) := mul_le_mul_of_nonneg_left habs hN0.le
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2_H3_R1
