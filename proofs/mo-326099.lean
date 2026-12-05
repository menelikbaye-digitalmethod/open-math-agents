import OMAStatements.S_mo_326099
import Mathlib

namespace OMA.P326099

open OMA.S_mo_326099

theorem prim (q : ℕ) (hq : q ≠ 0) : IsPrimitiveRoot (phase q) q :=
  Complex.isPrimitiveRoot_exp q hq

noncomputable def Asum (D q h : ℕ) : ℂ := ∑ d ∈ Finset.range D, phase q ^ ((d + 1) * (h + 1))

theorem Asum_zero (q m h : ℕ) (hq : q ≠ 0) (hh : h + 1 < q) : Asum (q * m) q h = 0 := by
  have hp := prim q hq
  set w := phase q ^ (h + 1) with hw
  have hw1 : w ≠ 1 := hp.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero h) hh
  have hwq : w ^ (q * m) = 1 := by
    rw [hw, ← pow_mul, show (h + 1) * (q * m) = q * ((h + 1) * m) by ring, pow_mul, hp.pow_eq_one,
      one_pow]
  have hA : Asum (q * m) q h = w * ∑ d ∈ Finset.range (q * m), w ^ d := by
    unfold Asum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hw, ← pow_mul, ← pow_add]
    congr 1; ring
  have hg := geom_sum_mul w (q * m)
  rw [hwq, sub_self] at hg
  have : ∑ d ∈ Finset.range (q * m), w ^ d = 0 := by
    rcases mul_eq_zero.mp hg with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.mp h0) hw1
  rw [hA, this, mul_zero]

theorem Asum_top (D q : ℕ) (hq : q ≠ 0) : Asum D q (q - 1) = D := by
  have hp := prim q hq
  unfold Asum
  have : ∀ d ∈ Finset.range D, phase q ^ ((d + 1) * (q - 1 + 1)) = 1 := by
    intro d _
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hq), mul_comm, pow_mul, hp.pow_eq_one,
      one_pow]
  rw [Finset.sum_congr rfl this]
  simp

theorem rearr (D q : ℕ) : weightedSum D q =
    ∑ h ∈ Finset.range q, ∑ h' ∈ Finset.range q,
      (Nat.gcd ((h + 1) + (h' + 1)) q : ℂ) * Asum D q h * Asum D q h' := by
  unfold weightedSum Asum
  simp only [Finset.mul_sum, Finset.sum_mul, pow_add, mul_assoc]
  conv_lhs => enter [2, d]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, h, 2, d]; rw [Finset.sum_comm]
  conv_lhs => enter [2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, h, 2, h']; rw [Finset.sum_comm]

theorem value (q m : ℕ) (hq : q ≠ 0) :
    weightedSum (q * m) q = (q : ℂ) * ((q * m : ℕ) : ℂ) * ((q * m : ℕ) : ℂ) := by
  rw [rearr]
  have hq1 : q - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (q - 1)]
  · rw [Finset.sum_eq_single (q - 1)]
    · rw [Asum_top _ _ hq, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hq)]
      simp
    · intro h' hh' hne
      rw [Asum_zero q m h' hq (by have := Finset.mem_range.mp hh'; omega), mul_zero]
    · intro h; exact absurd hq1 h
  · intro h hh hne
    refine Finset.sum_eq_zero fun h' _ => ?_
    rw [Asum_zero q m h hq (by have := Finset.mem_range.mp hh; omega), mul_zero, zero_mul]
  · intro h; exact absurd hq1 h

end OMA.P326099

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326099.main) := by
  intro H
  obtain ⟨C, hC, hb⟩ := H 1 one_pos
  set q : ℕ := ⌊2 * C⌋₊ + 1 with hqdef
  have hq0 : q ≠ 0 := by omega
  have hqC : 2 * C < (q : ℝ) := by
    rw [hqdef]; push_cast; exact Nat.lt_floor_add_one _
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq0
  have hb' := hb (q * q) q (Nat.mul_pos (Nat.pos_of_ne_zero hq0) (Nat.pos_of_ne_zero hq0))
    (Nat.pos_of_ne_zero hq0)
  rw [OMA.P326099.value q q hq0] at hb'
  have hr : (q : ℝ) ^ ((2 : ℝ) + 1) = (q : ℝ) ^ 3 := by
    rw [show ((2 : ℝ) + 1) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hr] at hb'
  have hn : ‖(q : ℂ) * ((q * q : ℕ) : ℂ) * ((q * q : ℕ) : ℂ)‖ = (q : ℝ) ^ 5 := by
    push_cast
    simp only [norm_mul, Complex.norm_natCast]
    ring
  rw [hn] at hb'
  push_cast at hb'
  have h3 : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
  have h4 : C * ((q : ℝ) ^ 3 + ((q : ℝ) * q) ^ 2) ≤ 2 * C * (q : ℝ) ^ 4 := by
    nlinarith
  have h5 : 2 * C * (q : ℝ) ^ 4 < (q : ℝ) * (q : ℝ) ^ 4 := by
    have : (0 : ℝ) < (q : ℝ) ^ 4 := by positivity
    nlinarith
  nlinarith
