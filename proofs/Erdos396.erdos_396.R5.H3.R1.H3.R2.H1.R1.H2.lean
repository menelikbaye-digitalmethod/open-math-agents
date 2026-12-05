import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H1_R1
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
A geometric estimate for the sum of digit-sieve costs.

For a layer of logarithmic index d + 1, the cost at p is bounded by
2 (2/3)^d times T / p, with integer division in T / p. Grouping by d
applies the supplied layer bound. Since p ≤ Y and T = Y^m, all indices
satisfy d ≥ m - 1. Thus the sum is at most 6 C T (2/3)^(m - 1).

Credit: @parton69. The digit-sieve cost and the layer hypothesis are from
@bennybuoy's merged parent reduction, PR #99007.
-/

open Finset

namespace OMA.PrimeLogTail

private theorem termBound (T p d : ℕ) (hp : 3 ≤ p) (hpow : p ^ (d + 1) ≤ T) :
    ((((T / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d : ℕ) : ℝ)) ≤
      2 * (2 / 3 : ℝ) ^ d * ((T / p : ℕ) : ℝ) := by
  let A := T / p ^ (d + 1)
  let B := (p + 1) / 2
  have hA : 1 ≤ A := Nat.div_pos hpow (by positivity)
  have hB : 2 * B ≤ p + 1 := Nat.mul_div_le _ _
  have hB' : (B : ℝ) ≤ (2 / 3 : ℝ) * (p : ℝ) := by
    have hb : (2 : ℝ) * B ≤ (p : ℝ) + 1 := by exact_mod_cast hB
    have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hdiv : p ^ d * A ≤ T / p := by
    dsimp [A]
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  have hdiv' : (A : ℝ) * (p : ℝ) ^ d ≤ ((T / p : ℕ) : ℝ) := by
    exact_mod_cast (mul_comm (p ^ d) A ▸ hdiv)
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  change (((A + 1) * B ^ d : ℕ) : ℝ) ≤ _
  push_cast
  calc
    ((A : ℝ) + 1) * (B : ℝ) ^ d ≤
        (2 * (A : ℝ)) * ((2 / 3 : ℝ) * (p : ℝ)) ^ d := by
      apply mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hB' _)
        (by positivity) (by positivity)
    _ = 2 * (2 / 3 : ℝ) ^ d * ((A : ℝ) * (p : ℝ) ^ d) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiv' (by positivity)

private theorem geomPrefix (n : ℕ) :
    (∑ i ∈ Finset.range n, (2 / 3 : ℝ) ^ i) = 3 * (1 - (2 / 3 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

private theorem geomInterval {d u : ℕ} (h : d ≤ u) :
    (∑ i ∈ Finset.Ico d u, (2 / 3 : ℝ) ^ i) ≤ 3 * (2 / 3 : ℝ) ^ d := by
  rw [sum_Ico_eq_sub _ h, geomPrefix, geomPrefix]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) u]

theorem tailBound :
    ∀ C K : ℕ, ∃ m ≥ 2, ∀ Y ≥ 2, ∀ S : Finset ℕ,
      (∀ p ∈ S, 3 ≤ p ∧ p ≤ Y) →
      (∀ a ≥ 1, (∑ p ∈ S.filter (fun p => Nat.log p (Y ^ m) = a),
        Y ^ m / p) ≤ C * Y ^ m) →
      K * (∑ p ∈ S,
        (Y ^ m / p ^ ((Nat.log p (Y ^ m) - 1) + 1) + 1) *
          ((p + 1) / 2) ^ (Nat.log p (Y ^ m) - 1)) ≤ Y ^ m := by
  intro C K
  let B : ℝ := 6 * (C : ℝ) * (K : ℝ) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hB)
    (by norm_num : (2 / 3 : ℝ) < 1)
  let m := j + 2
  refine ⟨m, by dsimp [m]; omega, ?_⟩
  intro Y hY S hS hlayers
  let T := Y ^ m
  let d (p : ℕ) := Nat.log p T - 1
  let cost (p : ℕ) := (T / p ^ (d p + 1) + 1) * ((p + 1) / 2) ^ d p
  have hT : 0 < T := pow_pos (by omega) _
  have hlog : ∀ p ∈ S, m ≤ Nat.log p T := by
    intro p hp
    exact Nat.le_log_of_pow_le (by have := (hS p hp).1; omega)
      (Nat.pow_le_pow_left (hS p hp).2 m)
  have hmap : ∀ p ∈ S, d p ∈ Ico (m - 1) (T + 1) := by
    intro p hp
    refine mem_Ico.mpr ⟨Nat.sub_le_sub_right (hlog p hp) 1, ?_⟩
    have h := Nat.log_le_self p T
    dsimp [d]
    omega
  have hbound : ∀ p ∈ S, (cost p : ℝ) ≤
      2 * (2 / 3 : ℝ) ^ d p * ((T / p : ℕ) : ℝ) := by
    intro p hp
    apply termBound T p (d p) (hS p hp).1
    have he : d p + 1 = Nat.log p T := Nat.sub_add_cancel (by
      have hh := hlog p hp
      dsimp [m] at hh
      omega)
    rw [he]
    exact Nat.pow_log_le_self p hT.ne'
  have hlayer : ∀ i ∈ Ico (m - 1) (T + 1),
      (∑ p ∈ S.filter (fun p => d p = i),
        (2 * (2 / 3 : ℝ) ^ d p * ((T / p : ℕ) : ℝ))) ≤
          (2 * (C : ℝ) * (T : ℝ)) * (2 / 3 : ℝ) ^ i := by
    intro i _
    have he : S.filter (fun p => d p = i) =
        S.filter (fun p => Nat.log p T = i + 1) := by
      ext p
      simp only [mem_filter]
      apply and_congr_right
      intro hp
      have hh := hlog p hp
      dsimp [d, m] at *
      omega
    have hi := hlayers (i + 1) (by omega)
    change (∑ p ∈ S.filter (fun p => Nat.log p T = i + 1), T / p) ≤ C * T at hi
    have hi' : (∑ p ∈ S.filter (fun p => d p = i), ((T / p : ℕ) : ℝ)) ≤
        (C : ℝ) * T := by rw [he]; exact_mod_cast hi
    calc
      _ = (2 * (2 / 3 : ℝ) ^ i) *
          (∑ p ∈ S.filter (fun p => d p = i), ((T / p : ℕ) : ℝ)) := by
        rw [mul_sum]
        exact sum_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2])
      _ ≤ (2 * (2 / 3 : ℝ) ^ i) * ((C : ℝ) * T) :=
        mul_le_mul_of_nonneg_left hi' (by positivity)
      _ = _ := by ring
  have hsome : m - 1 ≤ T + 1 := by
    have hm : m ≤ Nat.log Y T := Nat.le_log_of_pow_le (by omega) le_rfl
    have ht := Nat.log_le_self Y T
    omega
  have htotal : (∑ p ∈ S, (cost p : ℝ)) ≤
      (6 * (C : ℝ) * (T : ℝ)) * (2 / 3 : ℝ) ^ (m - 1) := calc
    _ ≤ ∑ p ∈ S, 2 * (2 / 3 : ℝ) ^ d p * ((T / p : ℕ) : ℝ) := sum_le_sum hbound
    _ = ∑ i ∈ Ico (m - 1) (T + 1), ∑ p ∈ S.filter (fun p => d p = i),
          2 * (2 / 3 : ℝ) ^ d p * ((T / p : ℕ) : ℝ) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ i ∈ Ico (m - 1) (T + 1), (2 * (C : ℝ) * (T : ℝ)) * (2 / 3 : ℝ) ^ i :=
      sum_le_sum hlayer
    _ = (2 * (C : ℝ) * (T : ℝ)) * (∑ i ∈ Ico (m - 1) (T + 1), (2 / 3 : ℝ) ^ i) :=
      (mul_sum _ _ _).symm
    _ ≤ (2 * (C : ℝ) * (T : ℝ)) * (3 * (2 / 3 : ℝ) ^ (m - 1)) :=
      mul_le_mul_of_nonneg_left (geomInterval hsome) (by positivity)
    _ = _ := by ring
  have hsmall : (2 / 3 : ℝ) ^ (m - 1) < 1 / B := by
    rw [show m - 1 = j + 1 by rfl, pow_succ]
    calc
      _ ≤ (2 / 3 : ℝ) ^ j * 1 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ < _ := by simpa only [mul_one] using hj
  have hdecay : (6 * (C : ℝ) * (K : ℝ)) * (2 / 3 : ℝ) ^ (m - 1) ≤ 1 := by
    have hh := (lt_div_iff₀ hB).mp hsmall
    have hle : (6 * (C : ℝ) * (K : ℝ)) ≤ B := by dsimp [B]; linarith
    exact le_of_lt ((mul_le_mul_of_nonneg_right hle (by positivity)).trans_lt (by
      simpa only [mul_comm] using hh))
  have hreal : (K : ℝ) * (∑ p ∈ S, (cost p : ℝ)) ≤ (T : ℝ) := calc
    _ ≤ (K : ℝ) * ((6 * (C : ℝ) * (T : ℝ)) * (2 / 3 : ℝ) ^ (m - 1)) :=
      mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = (T : ℝ) * ((6 * (C : ℝ) * (K : ℝ)) * (2 / 3 : ℝ) ^ (m - 1)) := by ring
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hdecay (by positivity : 0 ≤ (T : ℝ))
  change K * (∑ p ∈ S, cost p) ≤ T
  exact_mod_cast hreal

end OMA.PrimeLogTail

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H1_R1.H2 :=
  OMA.PrimeLogTail.tailBound
