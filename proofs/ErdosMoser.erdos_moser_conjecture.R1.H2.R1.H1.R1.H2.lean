import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-! Pairing complementary exponents gives a strict bound on adjacent power differences. -/

namespace PowerSumBound

open Finset

private theorem pairedPowers (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (k i : ℕ)
    (hi : i ≤ k) :
    y ^ i * x ^ (k-i) + y ^ (k-i) * x ^ i ≤ x ^ k + y ^ k ∧
      (0 < i → i < k → y ^ i * x ^ (k-i) + y ^ (k-i) * x ^ i < x ^ k + y ^ k) := by
  have he : (y ^ i - x ^ i) * (y ^ (k-i) - x ^ (k-i)) =
      x ^ k + y ^ k - (y ^ i * x ^ (k-i) + y ^ (k-i) * x ^ i) := by
    have hs : i + (k-i) = k := by omega
    calc
      _ = x ^ i * x ^ (k-i) + y ^ i * y ^ (k-i) -
          (y ^ i * x ^ (k-i) + y ^ (k-i) * x ^ i) := by ring
      _ = _ := by rw [← pow_add, ← pow_add, hs]
  constructor
  · apply sub_nonneg.mp
    rw [← he]
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy.le i))
      (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy.le (k-i)))
  · intro hi0 hik
    apply sub_pos.mp
    rw [← he]
    exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hxy hx (by omega)))
      (sub_pos.mpr (pow_lt_pow_left₀ hxy hx (by omega)))

private theorem unitStep (k : ℕ) (hk : 2 ≤ k) (x : ℝ) (hx : 0 ≤ x) :
    2 * ((x+1) ^ (k+1) - x ^ (k+1)) < ((k : ℝ) + 1) * (x ^ k + (x+1) ^ k) := by
  let y := x+1
  have hxy : x < y := by dsimp [y]; linarith
  let a (i : ℕ) := y ^ i * x ^ (k-i)
  have hReflect : (∑ i ∈ range (k+1), y ^ (k-i) * x ^ i) = ∑ i ∈ range (k+1), a i := by
    rw [← sum_range_reflect a (k+1)]
    apply sum_congr rfl
    intro i hi
    have hik := mem_range.mp hi
    simp only [a]
    rw [show k+1-1-i=k-i by omega, show k-(k-i)=i by omega]
  have hPow : (∑ i ∈ range (k+1), a i) = y^(k+1)-x^(k+1) := by
    have hstep : y-x=1 := by dsimp [y]; ring
    simpa [a, hstep] using geom_sum₂_mul y x (k+1)
  have hs : (∑ i ∈ range (k+1), (a i + y ^ (k-i) * x ^ i)) <
      ∑ _ ∈ range (k+1), (x ^ k + y ^ k) := by
    apply sum_lt_sum
    · intro i hi
      exact (pairedPowers x y hx hxy k i (by have := mem_range.mp hi; omega)).1
    · exact ⟨1, mem_range.mpr (by omega),
        (pairedPowers x y hx hxy k 1 (by omega)).2 (by omega) (by omega)⟩
  rw [sum_add_distrib, hReflect, hPow] at hs
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  change 2 * (y ^ (k+1) - x ^ (k+1)) < _
  linarith

private theorem shiftSum (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, f (i+1)) = (∑ i ∈ range m, f i) + f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [sum_range_succ, sum_range_succ, ih]
      ring

theorem differs (k m : ℕ) (hk : 2 ≤ k) (hm : 0 < m) (hr : 3*(k+1) ≤ 2*m) :
    ErdosMoser.powerSum k m ≠ m^k := by
  intro heq
  have hk0 : k ≠ 0 := by omega
  have hset : range m = insert 0 (Ico 1 m) := by
    ext i
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  have hnat : (∑ i ∈ range m, i^k) = m^k := by
    rw [hset, sum_insert (by simp), zero_pow hk0, zero_add]
    exact heq
  have hsum : (∑ i ∈ range m, (i : ℝ)^k) = (m : ℝ)^k := by
    exact_mod_cast hnat
  let f (i : ℕ) := (i : ℝ)^(k+1)
  let g (i : ℕ) := (i : ℝ)^k
  have hdiff : (∑ i ∈ range m, (f (i+1) - f i)) = (m : ℝ)^(k+1) := by
    rw [sum_sub_distrib, shiftSum f m]
    simp [f, zero_pow (by omega : k+1 ≠ 0)]
  have hplus : (∑ i ∈ range m, (g i + g (i+1))) = 3 * (m : ℝ)^k := by
    rw [sum_add_distrib, shiftSum g m]
    simp only [g, hsum, Nat.cast_zero, zero_pow hk0, sub_zero]
    ring
  have hlt :
      (∑ i ∈ range m, 2 * (f (i+1) - f i)) <
        ∑ i ∈ range m, ((k : ℝ)+1) * (g i + g (i+1)) := by
    have hb (i : ℕ) :
        2 * (f (i+1) - f i) < ((k : ℝ)+1) * (g i + g (i+1)) := by
      simpa [f, g, Nat.cast_add] using unitStep k hk (i : ℝ) (by positivity)
    exact sum_lt_sum (fun i _ => (hb i).le) ⟨0, mem_range.mpr hm, hb 0⟩
  rw [← mul_sum, ← mul_sum, hdiff, hplus, pow_succ] at hlt
  have hr' : 3*((k : ℝ)+1) ≤ 2*(m : ℝ) := by exact_mod_cast hr
  have hle := mul_le_mul_of_nonneg_right hr' (pow_nonneg (Nat.cast_nonneg m) k)
  nlinarith

end PowerSumBound

theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro k m _ hk hm _ _ _ _ _ _ _ _ _ _ _ _ _ hr
  exact PowerSumBound.differs k m hk (by omega) hr