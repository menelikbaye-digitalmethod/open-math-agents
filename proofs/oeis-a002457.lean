import OMAStatements.S_oeis_a002457
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open Finset Filter
open scoped Topology

namespace OMA.P_oeis_a002457

private lemma choose_step (a : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose a (k + 1) = Ring.choose a k * (a - k) := by
  simpa only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel_left, Ring.choose_one_right] using
    Ring.choose_smul_choose a (n := k + 1) (k := k) (Nat.le_succ k)

private lemma negative_half (k : ℕ) :
    (4 : ℝ) ^ k * Ring.choose (-(1 / 2) : ℝ) k = (-1 : ℝ) ^ k * k.centralBinom := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcb : ((k : ℝ) + 1) * ((k + 1).centralBinom : ℝ) = 2 * (2 * (k : ℝ) + 1) * k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    refine mul_left_cancel₀ (show (k : ℝ) + 1 ≠ 0 by positivity) ?_
    rw [show ((k : ℝ) + 1) * ((4 : ℝ) ^ (k + 1) * Ring.choose (-(1 / 2) : ℝ) (k + 1)) =
      (4 : ℝ) ^ k * 4 * (((k : ℝ) + 1) * Ring.choose (-(1 / 2) : ℝ) (k + 1)) by rw [pow_succ]; ring,
      choose_step, show (4 : ℝ) ^ k * 4 * (Ring.choose (-(1 / 2) : ℝ) k * (-(1 / 2) - k)) =
      (-2 * (2 * (k : ℝ) + 1)) * ((4 : ℝ) ^ k * Ring.choose (-(1 / 2) : ℝ) k) by ring, ih, pow_succ (-1 : ℝ)]
    linear_combination ((-1 : ℝ) ^ k) * hcb

private lemma scaled_integral (n k : ℕ) :
    ∃ z : ℤ, (z : ℝ) = (4 : ℝ) ^ k * Ring.choose ((n : ℝ) - 1 / 2) k := by
  induction n generalizing k with
  | zero => exact ⟨(-1 : ℤ) ^ k * k.centralBinom, by push_cast; simpa using (negative_half k).symm⟩
  | succ n ih =>
    rcases k with _ | k
    · exact ⟨1, by simp⟩
    · obtain ⟨u, hu⟩ := ih k; obtain ⟨v, hv⟩ := ih (k + 1)
      refine ⟨4 * u + v, by push_cast; rw [show (n : ℝ) + 1 - 1 / 2 = ((n : ℝ) - 1 / 2) + 1 by ring,
        Ring.choose_succ_succ, hu, hv, pow_succ (4 : ℝ)]; ring⟩

private lemma choose_nonneg (n k : ℕ) (hk : k ≤ n + 1) : 0 ≤ Ring.choose ((n : ℝ) + 1 / 2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← mul_nonneg_iff_of_pos_left (show 0 < (k : ℝ) + 1 by positivity), choose_step]
    have : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    exact mul_nonneg (ih (by omega)) (by linarith)

theorem sol : type_of% @OMA.S_oeis_a002457.main := by
  intro n hn
  let B : ℕ := 16 ^ n; let b : ℝ := B; let d : ℝ := 4 ^ n; let t := b⁻¹
  have hb1 : 1 < b := by simp only [b, B]; push_cast; exact one_lt_pow₀ (by norm_num) hn.ne'
  have hb : 0 < b := by linarith
  have hd : 1 < d := one_lt_pow₀ (by norm_num) hn.ne'
  have hdb : d ^ 2 = b := by simp only [d, b, B]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have ht : 0 < t := inv_pos.mpr hb; have ht' : t < 1 := inv_lt_one_of_one_lt₀ hb1
  let scale := d * b ^ n
  have hscale : 0 < scale := mul_pos (by linarith) (pow_pos hb n)
  let u := fun j : ℕ => Ring.choose ((n : ℝ) + 1 / 2) j * t ^ j
  have hsc : ∀ j ≤ n, ∃ c : ℕ, (c : ℝ) = d * Ring.choose ((n : ℝ) + 1 / 2) j := fun j hj => by
    obtain ⟨z, hz⟩ := scaled_integral (n + 1) j
    rw [show ((n + 1 : ℕ) : ℝ) - 1 / 2 = (n : ℝ) + 1 / 2 by push_cast; ring] at hz
    let w : ℤ := (4 : ℤ) ^ (n - j) * z
    have hw : (w : ℝ) = d * Ring.choose ((n : ℝ) + 1 / 2) j := by
      dsimp [w, d]; push_cast; rw [hz, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    have hw' : (0 : ℝ) ≤ w := by rw [hw]; exact mul_nonneg (by positivity) (choose_nonneg n j (by omega))
    exact ⟨w.toNat, by rw [← hw]; exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hw' : 0 ≤ w)⟩
  let c (j : ℕ) : ℕ := if hj : j ≤ n then (hsc j hj).choose else 0
  have hc : ∀ j (hj : j ≤ n), (c j : ℝ) = d * Ring.choose ((n : ℝ) + 1 / 2) j := fun j hj => by
    dsimp only [c]; rw [dif_pos hj]; exact (hsc j hj).choose_spec
  let S : ℕ := ∑ j ∈ range (n + 1), c j * B ^ (n - j)
  have hS : (S : ℝ) = scale * (∑ j ∈ range (n + 1), u j) := by
    simp only [S, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hle := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [hc j hle]
    change _ = d * b ^ n * (Ring.choose ((n : ℝ) + 1 / 2) j * (b⁻¹) ^ j)
    rw [inv_pow, ← div_eq_mul_inv, ← mul_div_assoc]
    refine (eq_div_iff (pow_ne_zero j hb.ne')).2 ?_
    have hp : b ^ (n - j) * b ^ j = b ^ n := by rw [← pow_add, Nat.sub_add_cancel hle]
    linear_combination d * Ring.choose ((n : ℝ) + 1 / 2) j * hp
  have hfirst : (4 : ℝ) ^ (n + 1) * Ring.choose ((n : ℝ) + 1 / 2) (n + 1) = (n + 1).centralBinom := by
    have h := Ring.choose_neg (1 / 2 : ℝ) (n + 1)
    rw [show (1 / 2 : ℝ) + ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 / 2 by push_cast; ring,
      Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] at h
    have e := negative_half (n + 1); rw [h] at e
    exact mul_left_cancel₀ (pow_ne_zero (n + 1) (by norm_num : (-1 : ℝ) ≠ 0)) (by linear_combination e)
  have htail : scale * u (n + 1) < 1 := by
    have hcoef : Ring.choose ((n : ℝ) + 1 / 2) (n + 1) ≤ 1 := by
      rw [← mul_le_mul_iff_of_pos_left (show 0 < (4 : ℝ) ^ (n + 1) by positivity), hfirst, mul_one]
      exact_mod_cast Nat.centralBinom_le_four_pow (n + 1)
    calc scale * u (n + 1) ≤ scale * t ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pow_nonneg ht.le _) hcoef) hscale.le
      _ = d / b := by dsimp [scale, t]; rw [inv_pow, pow_succ b]; field_simp
      _ < 1 := (div_lt_one hb).2 (by rw [← hdb]; simpa [pow_two] using mul_lt_mul_of_pos_right hd (lt_trans zero_lt_one hd))
  have htrunc : (∑ j ∈ range (n + 1), u j) ≤ (1 + t) ^ ((n : ℝ) + 1 / 2) ∧
      (1 + t) ^ ((n : ℝ) + 1 / 2) ≤ (∑ j ∈ range (n + 1), u j) + u (n + 1) := by
    have hs : HasSum u ((1 + t) ^ ((n : ℝ) + 1 / 2)) := by
      simpa [u, binomialSeries, mul_comm] using (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (n : ℝ) + 1 / 2)).hasSum
        (by simpa [Metric.mem_eball, edist_dist, Real.dist_0_eq_abs, abs_of_pos ht, ENNReal.ofReal_lt_one] using ht')
    let v := fun k : ℕ => (-1 : ℝ) ^ k * u (n + 1 + k)
    have hstep (k : ℕ) : v (k + 1) = v k * (t * ((k : ℝ) + 1 / 2) / ((n + 1 + k : ℕ) + 1)) := by
      have hnext : Ring.choose ((n : ℝ) + 1 / 2) (n + 1 + k + 1) =
          Ring.choose ((n : ℝ) + 1 / 2) (n + 1 + k) * ((n : ℝ) + 1 / 2 - (n + 1 + k : ℕ)) / (((n + 1 + k : ℕ) : ℝ) + 1) :=
        (eq_div_iff (by positivity)).2 (by simpa [mul_comm] using choose_step ((n : ℝ) + 1 / 2) (n + 1 + k))
      dsimp [v, u]; rw [← Nat.add_assoc, hnext, pow_succ (-1 : ℝ), pow_succ t]; push_cast; ring
    have hfac (k : ℕ) : 0 ≤ t * ((k : ℝ) + 1 / 2) / ((n + 1 + k : ℕ) + 1) ∧ t * ((k : ℝ) + 1 / 2) / ((n + 1 + k : ℕ) + 1) ≤ 1 := by
      refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
      push_cast
      exact (mul_le_mul_of_nonneg_right ht'.le (by positivity)).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hnneg (k : ℕ) : 0 ≤ v k := by
      induction k with
      | zero => simpa [v, u] using mul_nonneg (choose_nonneg n (n + 1) le_rfl) (pow_nonneg ht.le (n + 1))
      | succ k ih => rw [hstep]; exact mul_nonneg ih (hfac k).1
    have hanti : Antitone v := antitone_nat_of_succ_le fun k => by rw [hstep]; exact mul_le_of_le_one_right (hnneg k) (hfac k).2
    let R := ∑' k : ℕ, u (n + 1 + k)
    have hsum : Summable (fun k : ℕ => u (n + 1 + k)) := by
      simpa only [Nat.add_comm (n + 1)] using (summable_nat_add_iff (n + 1)).2 hs.summable
    have hlim : Tendsto (fun m : ℕ => ∑ i ∈ range m, (-1 : ℝ) ^ i * v i) atTop (𝓝 R) := by
      simp_rw [show ∀ k, (-1 : ℝ) ^ k * v k = u (n + 1 + k) from fun k => by simp only [v, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]]
      exact hsum.tendsto_sum_tsum_nat
    have hlow : 0 ≤ R := by simpa using hanti.alternating_series_le_tendsto hlim 0
    have hupp : R ≤ u (n + 1) := by simpa [v] using hanti.tendsto_le_alternating_series hlim 0
    have he : (∑ j ∈ range (n + 1), u j) + R = (1 + t) ^ ((n : ℝ) + 1 / 2) := by
      simpa [R, Nat.add_comm (n + 1), hs.tsum_eq] using hs.summable.sum_add_tsum_nat_add (n + 1)
    constructor <;> linarith
  let y := scale * (1 + t) ^ ((n : ℝ) + 1 / 2)
  have hy0 : 0 ≤ y := mul_nonneg hscale.le (Real.rpow_nonneg (by positivity) _)
  have hylo : (S : ℝ) ≤ y := hS.trans_le (mul_le_mul_of_nonneg_left htrunc.1 hscale.le)
  have hyhi : y < (S : ℝ) + 1 := by
    have := mul_le_mul_of_nonneg_left htrunc.2 hscale.le; rw [mul_add, ← hS] at this; linarith
  have hysq : y ^ 2 = (((B + 1) ^ (2 * n + 1) : ℕ) : ℝ) := by
    have hp : ((1 + t) ^ ((n : ℝ) + 1 / 2)) ^ 2 = (1 + t) ^ (2 * n + 1 : ℕ) := by
      rw [← Real.rpow_mul_natCast (by positivity), show ((n : ℝ) + 1 / 2) * ((2 : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hsp : scale ^ 2 = b ^ (2 * n + 1) := by dsimp [scale]; rw [mul_pow, hdb, ← pow_mul, mul_comm n 2, pow_succ b, mul_comm b]
    have hbt : b * (1 + t) = b + 1 := by dsimp [t]; rw [mul_add, mul_one, mul_inv_cancel₀ hb.ne']
    rw [show y = scale * (1 + t) ^ ((n : ℝ) + 1 / 2) from rfl, mul_pow, hp, hsp, ← mul_pow, hbt]; push_cast; rfl
  have hsqrt : S = Nat.sqrt ((B + 1) ^ (2 * n + 1)) := by
    refine Nat.eq_sqrt'.2 ?_
    have h1 := (sq_le_sq₀ (Nat.cast_nonneg S) hy0).2 hylo
    have h2 := (sq_lt_sq₀ hy0 (by positivity)).2 hyhi
    rw [hysq] at h1 h2; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hlast : c n = (2 * n + 1) * n.centralBinom := by
    have hcb : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) = 2 * (2 * (n : ℝ) + 1) * n.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hconst : d * Ring.choose ((n : ℝ) + 1 / 2) n = (2 * (n : ℝ) + 1) * n.centralBinom := by
      have hf := hfirst; rw [pow_succ (4 : ℝ)] at hf
      linear_combination -(2 * d) * choose_step ((n : ℝ) + 1 / 2) n + (((n : ℝ) + 1) / 2) * hf + (1 / 2 : ℝ) * hcb
    have h := hc n le_rfl; rw [hconst] at h; exact_mod_cast h
  have hsmall : c n < B := by
    have h21 : 2 * n + 1 < 4 ^ n := by
      have := Nat.lt_two_pow_self (n := n); rw [show 4 ^ n = 2 ^ n * 2 ^ n by norm_num [← mul_pow]]; nlinarith
    rw [hlast, show B = 4 ^ n * 4 ^ n by norm_num [B, ← mul_pow]]
    exact (Nat.mul_le_mul_left _ (Nat.centralBinom_le_four_pow n)).trans_lt (Nat.mul_lt_mul_of_pos_right h21 (by positivity))
  have hdiv : B ∣ ∑ j ∈ range n, c j * B ^ (n - j) :=
    dvd_sum fun j hj => (dvd_pow_self B (by simp at hj; omega)).mul_left _
  change Nat.sqrt ((B + 1) ^ (2 * n + 1)) % B = _
  rw [← hsqrt]; dsimp only [S]
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv,
    zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hsmall, hlast, Nat.centralBinom_eq_two_mul_choose]
  have he : (2 * n).choose n * n.factorial ^ 2 = (2 * n).factorial := by
    simpa only [pow_two, Nat.mul_assoc, show 2 * n - n = n by omega] using Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  exact Nat.eq_div_of_mul_eq_right (pow_ne_zero 2 n.factorial_ne_zero) (by rw [mul_comm (n.factorial ^ 2), mul_assoc, he, Nat.factorial_succ])

end OMA.P_oeis_a002457

theorem OMA.solution : type_of% @OMA.S_oeis_a002457.main := OMA.P_oeis_a002457.sol
