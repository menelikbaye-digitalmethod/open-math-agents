import FormalConjectures.ErdosProblems.«695»
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Dyadic size budgets and finite sieves for prime chains. At search level N,
the divisibility tests inspect only primes at most N. A compactness argument
recovers primality at every coordinate by testing a prime divisor of the limit.
-/

namespace OMA.R_Erdos695_erdos_695_variants_upperBound_R2

open Filter Real Topology

/-- At finite depth, find an increasing chain of integers surviving a finite sieve.
Size tests are required only at powers of two. -/
def H1 : Prop :=
  ∃ b : ℕ → ℕ,
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, (b j : ℝ) ≤ (j : ℝ) ^ (1 + ε)) ∧
    ∀ N : ℕ, ∃ a : ℕ → ℕ, a 0 = 2 ∧
      (∀ i k, i < k → k ≤ 2 ^ N → a i < a k) ∧
      (∀ k < 2 ^ N, a (k + 1) % a k = 1) ∧
      (∀ k ≤ 2 ^ N, ∀ p ≤ N, Nat.Prime p → p ∣ a k → p = a k) ∧
      ∀ j ≤ N, a (2 ^ j) ≤ 2 ^ (2 ^ j * b j)

/-- Interpolate dyadic bit budgets for an arbitrary monotone sequence. -/
def H2 : Prop :=
  ∀ (b q : ℕ → ℕ), q 0 = 2 → Monotone q →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, (b j : ℝ) ≤ (j : ℝ) ^ (1 + ε)) →
    (∀ j, q (2 ^ j) ≤ 2 ^ (2 ^ j * b j)) →
    ∃ o : ℕ → ℝ, (o =o[atTop] (1 : ℕ → ℝ)) ∧
      ∀ k, (q k : ℝ) ≤ exp ((k + 1) * log (k + 1) ^ (1 + o k))

section Proof

/-- Choose a vanishing exponent from the eventual bounds and repair the finite
initial segment. At index zero the necessary exponent error is -1. -/
private theorem patchError (q : ℕ → ℕ) (h0 : q 0 = 2)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (q k : ℝ) ≤ exp ((k + 1) * log (k + 1) ^ (1 + ε))) :
    ∃ o : ℕ → ℝ, (o =o[atTop] (1 : ℕ → ℝ)) ∧
      ∀ k, (q k : ℝ) ≤ exp ((k + 1) * log (k + 1) ^ (1 + o k)) := by
  classical
  let B (k : ℕ) (x : ℝ) := exp ((k + 1) * log (k + 1) ^ (1 + x))
  have finiteValue (k : ℕ) : ∃ x : ℝ, (q k : ℝ) ≤ B k x := by
    by_cases hk : k = 0
    · subst k
      exact ⟨-1, by simpa [B, h0] using exp_one_gt_two.le⟩
    have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hpos : 0 < log ((k : ℝ) + 1) := log_pos (by linarith)
    have hne : log ((k : ℝ) + 1) ≠ 1 := by
      intro he
      have he' := congrArg exp he
      rw [exp_log (by positivity)] at he'
      by_cases hk₁ : k = 1
      · subst k
        norm_num at he'
        linarith [exp_one_gt_two]
      · have htwo : 2 ≤ k := by omega
        have hR : (2 : ℝ) ≤ k := by exact_mod_cast htwo
        linarith [exp_one_lt_three]
    let t := (q k : ℝ) + 1
    have ht : 0 < t := by dsimp [t]; positivity
    refine ⟨logb (log (k + 1)) t - 1, ?_⟩
    dsimp only [B]
    rw [show 1 + (logb (log (↑k + 1)) t - 1) = logb (log (↑k + 1)) t by ring,
      rpow_logb hpos hne ht]
    have he := Real.add_one_le_exp (((k : ℝ) + 1) * t)
    dsimp [t] at *
    nlinarith [mul_nonneg hk'.le (Nat.cast_nonneg (q k) : (0 : ℝ) ≤ q k)]
  choose fallback hf using finiteValue
  let d (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  let P (k m : ℕ) := (q k : ℝ) ≤ B k (d m)
  let r (k : ℕ) := Nat.findGreatest (P k) k
  have good (m : ℕ) : ∀ᶠ k in atTop, P k m := h _ (by dsimp [d]; positivity)
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop m, good m] with k hmk hp
    exact Nat.le_findGreatest hmk hp
  have hev : ∀ᶠ k in atTop, P k (r k) := by
    filter_upwards [good 0] with k hk
    exact Nat.findGreatest_spec (Nat.zero_le _) hk
  let o (k : ℕ) := if P k (r k) then d (r k) else fallback k
  refine ⟨o, (Asymptotics.isLittleO_one_iff ℝ).mpr ?_, ?_⟩
  · have ht : Tendsto (fun k => d (r k)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hr
    apply ht.congr'
    filter_upwards [hev] with k hk
    simp [o, hk]
  · intro k
    change (q k : ℝ) ≤ B k (o k)
    by_cases hk : P k (r k)
    · rw [show o k = d (r k) by simp [o, hk]]
      exact hk
    · simpa [o, hk] using hf k

private theorem dyadicEstimate (b q : ℕ → ℕ) (hq : Monotone q)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, (b j : ℝ) ≤ (j : ℝ) ^ (1 + ε))
    (hc : ∀ j, q (2 ^ j) ≤ 2 ^ (2 ^ j * b j))
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ k : ℕ in atTop,
      (q k : ℝ) ≤ exp ((k + 1) * log (k + 1) ^ (1 + ε)) := by
  let s (k : ℕ) := Nat.log 2 k + 1
  have hs : Tendsto s atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop (2 ^ m)] with k hk
    exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hk).trans (Nat.le_succ _)
  let L (k : ℕ) := log ((k : ℝ) + 1)
  have hL : Tendsto L atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let d := ε / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hbig := (tendsto_rpow_atTop hd |>.comp hL).eventually_ge_atTop (2 * 4 ^ (1 + d))
  filter_upwards [hs.eventually (hb d hd), hL.eventually_ge_atTop 1, hbig,
    eventually_ge_atTop 1] with k hbits hL1 hbig hk
  have hpow := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have hpowR : (2 : ℝ) ^ (Nat.log 2 k) ≤ (k : ℝ) := by exact_mod_cast hpow
  have hlog := log_le_log (by positivity) (hpowR.trans (by linarith : (k : ℝ) ≤ k + 1))
  rw [log_pow] at hlog
  change _ ≤ L k at hlog
  have hsL : (s k : ℝ) ≤ 4 * L k := by
    dsimp [s]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (Nat.log 2 k) : (0 : ℝ) ≤ Nat.log 2 k)
      (show 0 ≤ log 2 - 1/2 by linarith [log_two_gt_d9])]
  have hsb : (b (s k) : ℝ) ≤ 4 ^ (1 + d) * (L k) ^ (1 + d) := by
    rw [← mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by linarith : 0 ≤ L k)]
    exact hbits.trans (rpow_le_rpow (by positivity) hsL (by linarith))
  have hx : 2 ^ s k ≤ 2 * k := by
    dsimp [s]
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 hpow
  have hxR : ((2 ^ s k : ℕ) : ℝ) ≤ 2 * (k + 1) := by
    have : ((2 ^ s k : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast hx
    linarith
  let n := 2 ^ s k * b (s k)
  have hupper : q k ≤ 2 ^ n := (hq (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le).trans (hc _)
  calc
    (q k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hupper
    _ = exp ((n : ℝ) * log 2) := by rw [← log_pow, exp_log (by positivity)]
    _ ≤ exp ((k + 1) * log (k + 1) ^ (1 + ε)) := by
      apply exp_le_exp.mpr
      have hlog2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
      calc
        (n : ℝ) * log 2 ≤ n := mul_le_of_le_one_right (by positivity) hlog2
        _ = ((2 ^ s k : ℕ) : ℝ) * (b (s k) : ℝ) := Nat.cast_mul _ _
        _ ≤ (2 * (k + 1)) * (4 ^ (1 + d) * (L k) ^ (1 + d)) :=
          mul_le_mul hxR hsb (by positivity) (by positivity)
        _ = ((k + 1) * (L k) ^ (1 + d)) * (2 * 4 ^ (1 + d)) := by ring
        _ ≤ ((k + 1) * (L k) ^ (1 + d)) * (L k) ^ d := by
          exact mul_le_mul_of_nonneg_left hbig (mul_nonneg (by positivity)
            (rpow_nonneg (by linarith) _))
        _ = (k + 1) * log (k + 1) ^ (1 + ε) := by
          rw [mul_assoc, ← rpow_add (by linarith : 0 < L k)]
          have heq : 1 + d + d = 1 + ε := by dsimp [d]; ring
          rw [heq]

/-- The interpolation step is unconditional. -/
theorem dyadicInterpolation : H2 := by
  intro b q hzero hmono hb hc
  exact patchError q hzero (dyadicEstimate b q hmono hb hc)

theorem main : H1 → H2 → type_of% @Erdos695.erdos_695.variants.upperBound := by
  classical
  rintro ⟨b, hb, h⟩ interp
  choose a hzero hlt hmod hsieve hbits using h
  let cap (k : ℕ) := 2 ^ (2 ^ k * b k)
  let K : Set (ℕ → ℕ) := {f | ∀ k, f k ≤ cap k}
  have hK : IsCompact K := by
    simpa only [K, Set.pi, Set.mem_univ, forall_const, Set.mem_Iic] using
      isCompact_univ_pi (fun k => (Set.finite_Iic (cap k)).isCompact)
  let u (N k : ℕ) := min (a N k) (cap k)
  have hu (N : ℕ) : u N ∈ K := fun k => min_le_right _ _
  obtain ⟨q, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hu
  have stable (k : ℕ) : ∀ᶠ n in atTop, a (φ n) k = q k := by
    have hc := (tendsto_pi_nhds.mp hlim k).eventually
      (isOpen_discrete ({q k} : Set ℕ) |>.mem_nhds (Set.mem_singleton _))
    filter_upwards [hc, hφ.tendsto_atTop.eventually_ge_atTop k] with n hn hkn
    have hsmall := hlt (φ n) k (2 ^ k) k.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) hkn)
    have hcap := hsmall.le.trans (hbits (φ n) k hkn)
    change min (a (φ n) k) (cap k) = q k at hn
    rwa [min_eq_left hcap] at hn
  have hq0 : q 0 = 2 := by
    obtain ⟨n, hn⟩ := (stable 0).exists
    exact hn.symm.trans (hzero _)
  have steps (k : ℕ) : q k < q (k + 1) ∧ q (k + 1) % q k = 1 := by
    obtain ⟨n, hk, hk', hn⟩ := ((stable k).and ((stable (k + 1)).and
      (hφ.tendsto_atTop.eventually_ge_atTop k))).exists
    have hdepth := hn.trans_lt (φ n).lt_two_pow_self
    rw [← hk, ← hk']
    exact ⟨hlt _ _ _ k.lt_succ_self hdepth, hmod _ _ hdepth⟩
  have hmono := strictMono_nat_of_lt_succ (fun k => (steps k).1)
  have prime (k : ℕ) : (q k).Prime := by
    have htwo := hmono.monotone (Nat.zero_le k)
    rw [hq0] at htwo
    let p := (q k).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨n, hk, hn⟩ := ((stable k).and
      (hφ.tendsto_atTop.eventually_ge_atTop (max k p))).exists
    have hdepth := ((le_max_left k p).trans hn).trans (φ n).lt_two_pow_self.le
    have hd : p ∣ a (φ n) k := hk.symm ▸ Nat.minFac_dvd (q k)
    have he := hsieve _ k hdepth p ((le_max_right k p).trans hn) hp hd
    exact (he.trans hk) ▸ hp
  have budget (j : ℕ) : q (2 ^ j) ≤ 2 ^ (2 ^ j * b j) := by
    obtain ⟨n, hk, hn⟩ := ((stable (2 ^ j)).and
      (hφ.tendsto_atTop.eventually_ge_atTop j)).exists
    exact hk ▸ hbits _ j hn
  exact ⟨q, hmono, prime, fun k => (steps k).2, interp b q hq0 hmono.monotone hb budget⟩

end Proof

end OMA.R_Erdos695_erdos_695_variants_upperBound_R2
