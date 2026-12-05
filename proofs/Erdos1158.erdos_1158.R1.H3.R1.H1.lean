import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R1
import Mathlib

-- Step Erdos1158.erdos_1158.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1158.erdos_1158.R1.H3.R1

/-!
Bridge. Put `R = r ^ (t - 1)`, so `r ^ (1 - t) = 1 / R`. Given `ε > 0`, take `m = ⌈1 / ε⌉ + 1`,
so `1 / m < ε`. For `n ≥ max N 1` the hypothesis `n ^ (t m R - m - R) ≤ ex ^ (m R)` gives, after
taking `(m R)`-th roots, `n ^ (t - 1 / R - 1 / m) ≤ ex`, and `n ^ (t - 1 / R - ε)` is smaller
because `n ≥ 1`.
-/

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos1158_erdos_1158_R1_H3_R1.H1
  intro h t r ht hr htr ε hε
  set m : ℕ := ⌈1 / ε⌉₊ + 1 with hmdef
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm : 1 / ε < (m : ℝ) := by
    rw [hmdef]; push_cast; linarith [Nat.le_ceil (1 / ε)]
  have hinv : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hmpos]
    rw [div_lt_iff₀ hε] at hm
    linarith
  obtain ⟨N, hN⟩ := h t r ht hr htr m hm1
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  set R : ℕ := r ^ (t - 1) with hRdef
  have hR1 : 1 ≤ R := Nat.one_le_pow _ _ (by omega)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  have hA : m + R ≤ t * m * R := by
    have h2 : 2 * (m * R) ≤ t * (m * R) := Nat.mul_le_mul_right _ ht
    have h3 : m ≤ m * R := Nat.le_mul_of_pos_right m hR1
    have h4 : R ≤ m * R := Nat.le_mul_of_pos_left R hm1
    rw [mul_assoc]
    omega
  set X : ℝ := (n : ℝ) with hX
  have hX1 : 1 ≤ X := by rw [hX]; exact_mod_cast (le_of_max_le_right hn)
  set E : ℝ := (Hypergraph.partiteExtremalNumber n t r : ℝ) with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hc : X ^ (t * m * R - m - R) ≤ E ^ (m * R) := by
    rw [hX, hE]; exact_mod_cast h1
  have hroot : (X ^ (t * m * R - m - R)) ^ (1 / ((m * R : ℕ) : ℝ)) ≤
      (E ^ (m * R)) ^ (1 / ((m * R : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hc (by positivity)
  have hmR : (0 : ℝ) < ((m * R : ℕ) : ℝ) := by push_cast; positivity
  have hr1 : (E ^ (m * R)) ^ (1 / ((m * R : ℕ) : ℝ)) = E := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hE0, mul_one_div_cancel hmR.ne', Real.rpow_one]
  have hexp : ((t * m * R - m - R : ℕ) : ℝ) * (1 / ((m * R : ℕ) : ℝ)) =
      (t : ℝ) - 1 / (R : ℝ) - 1 / (m : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    field_simp
  have hr2 : (X ^ (t * m * R - m - R)) ^ (1 / ((m * R : ℕ) : ℝ)) =
      X ^ ((t : ℝ) - 1 / (R : ℝ) - 1 / (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hexp]
  rw [hr1, hr2] at hroot
  have hrr : (r : ℝ) ^ (1 - (t : ℝ)) = 1 / (R : ℝ) := by
    rw [hRdef, show (1 : ℝ) - (t : ℝ) = -((t - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    push_cast
    ring
  rw [hrr]
  calc X ^ ((t : ℝ) - 1 / (R : ℝ) - ε) ≤ X ^ ((t : ℝ) - 1 / (R : ℝ) - 1 / (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    _ ≤ E := hroot
