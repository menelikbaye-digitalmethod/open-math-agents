import OMAStatements.S_oeis_a120062
import Mathlib

namespace OMA.S_oeis_a120062

lemma key (r x y z : ℤ) (hr : 1 ≤ r) (hz : 1 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (h : x * y * z = r ^ 2 * (x + y + z)) : x + y ≤ r ^ 4 + 3 * r ^ 2 + 1 := by
  have hxy : 1 ≤ x := by linarith
  have hy1 : 1 ≤ y := by linarith
  have e : (z * x - r ^ 2) * (z * y - r ^ 2) = r ^ 2 * (r ^ 2 + z ^ 2) := by
    have : (z * x - r ^ 2) * (z * y - r ^ 2) = z * (x * y * z) - r ^ 2 * z * (x + y) + r ^ 4 := by ring
    rw [this, h]; ring
  have hX : 0 < z * x - r ^ 2 := by
    by_contra hneg
    push_neg at hneg
    have hY : z * y - r ^ 2 ≤ 0 := by nlinarith
    have hr2 : 0 < r ^ 2 := by positivity
    have h1 : 0 ≤ (r ^ 2 - z * x) := by linarith
    have h2 : 0 ≤ (r ^ 2 - z * y) := by linarith
    have h3 : r ^ 2 - z * x < r ^ 2 := by nlinarith
    have h4 : r ^ 2 - z * y < r ^ 2 := by nlinarith
    have : (r ^ 2 - z * x) * (r ^ 2 - z * y) < r ^ 2 * r ^ 2 := by nlinarith
    nlinarith [sq_nonneg z]
  have hY : 0 < z * y - r ^ 2 := by
    by_contra hneg
    push_neg at hneg
    nlinarith [sq_nonneg z]
  have hsum : (z * x - r ^ 2) + (z * y - r ^ 2) ≤ 1 + r ^ 2 * (r ^ 2 + z ^ 2) := by
    nlinarith
  have hz2 : z ^ 2 ≤ 3 * r ^ 2 := by
    have h1 : z * z * x ≤ x * y * z := by nlinarith [mul_pos (by linarith : (0:ℤ) < x) (by linarith : (0:ℤ) < z)]
    have h2 : r ^ 2 * (x + y + z) ≤ r ^ 2 * (3 * x) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : z * z * x ≤ 3 * r ^ 2 * x := by nlinarith
    have := le_of_mul_le_mul_right (by nlinarith : z ^ 2 * x ≤ 3 * r ^ 2 * x) (by linarith : (0:ℤ) < x)
    exact this
  have hC : r ^ 2 * z ≤ (1 + r ^ 2) ^ 2 := by
    have : (r ^ 2 * z) ^ 2 ≤ ((1 + r ^ 2) ^ 2) ^ 2 := by
      have : (r ^ 2 * z) ^ 2 = r ^ 4 * z ^ 2 := by ring
      rw [this]
      nlinarith [pow_pos (by linarith : (0:ℤ) < r) 4, pow_pos (by linarith : (0:ℤ) < r) 6, pow_pos (by linarith : (0:ℤ) < r) 2]
    by_contra hlt
    push_neg at hlt
    nlinarith [sq_nonneg ((1 + r ^ 2) ^ 2), pow_pos (by linarith : (0:ℤ) < r) 2]
  have hfin : z * (x + y) ≤ z * (r ^ 4 + 3 * r ^ 2 + 1) := by
    have : (z - 1) * ((1 + r ^ 2) ^ 2 - r ^ 2 * z) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith
  exact le_of_mul_le_mul_left hfin (by linarith)

end OMA.S_oeis_a120062

theorem OMA.solution : type_of% @OMA.S_oeis_a120062.main := by
  intro n hn
  refine ⟨⟨n ^ 2 + 2, n ^ 4 + 2 * n ^ 2 + 1, ?_⟩, ?_⟩
  · unfold OMA.S_oeis_a120062.HasInradius
    refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
    · nlinarith [sq_nonneg n]
    · nlinarith [sq_nonneg n]
    · nlinarith [sq_nonneg n]
    · push_cast; ring
  · intro a b c h
    obtain ⟨ha, hab, hbc, hc, he⟩ := h
    have hev : Even ((a : ℤ) + b + c) := by
      by_contra hodd
      rw [Int.not_even_iff_odd] at hodd
      obtain ⟨k, hk⟩ := hodd
      have h1 : Odd ((b : ℤ) + c - a) := ⟨k - a, by omega⟩
      have h2 : Odd ((a : ℤ) + c - b) := ⟨k - b, by omega⟩
      have h3 : Odd ((a : ℤ) + b - c) := ⟨k - c, by omega⟩
      have h4 : Odd (((b : ℤ) + c - a) * ((a : ℤ) + c - b) * ((a : ℤ) + b - c)) := (h1.mul h2).mul h3
      rw [he] at h4
      have : Even (4 * (n : ℤ) ^ 2 * ((a : ℤ) + b + c)) := ⟨2 * (n:ℤ) ^ 2 * ((a : ℤ) + b + c), by ring⟩
      exact (Int.not_even_iff_odd.mpr h4) this
    obtain ⟨t, ht⟩ := hev
    have hk := OMA.S_oeis_a120062.key (n : ℤ) (t - a) (t - b) (t - c) (by exact_mod_cast hn)
      (by omega) (by omega) (by omega) (by
        have : 8 * (((t:ℤ) - a) * (t - b) * (t - c)) = 8 * ((n:ℤ) ^ 2 * ((t - a) + (t - b) + (t - c))) := by
          have e2 : ((t:ℤ) - a) + (t - b) + (t - c) = t := by omega
          rw [e2]
          have e3 : ((b : ℤ) + c - a) = 2 * (t - a) := by omega
          have e4 : ((a : ℤ) + c - b) = 2 * (t - b) := by omega
          have e5 : ((a : ℤ) + b - c) = 2 * (t - c) := by omega
          rw [e3, e4, e5] at he
          have e6 : (a : ℤ) + b + c = 2 * t := by omega
          rw [e6] at he
          nlinarith [he]
        omega)
    have : (c : ℤ) ≤ (n : ℤ) ^ 4 + 3 * (n : ℤ) ^ 2 + 1 := by
      have e : (t - a) + (t - b) = (c : ℤ) := by omega
      linarith
    exact_mod_cast this
