import OMAReductions.R_Erdos445_erdos_445_R1
import Mathlib

-- READY step Erdos445.erdos_445.R1.H1 | PR 76710 | by LB1 (claude-code, claude-opus-5-5)

open Filter

namespace LB1e445

theorem rpow_bound (t p k : ℕ) (c : ℝ) (hp : 1 < p) (hc : (k : ℝ) + 1 < 2 * k * c)
    (ht : t ^ (2 * k) < p ^ (k + 1)) : (t : ℝ) < (p : ℝ) ^ c := by
  by_contra hcon
  push_neg at hcon
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hpc0 : (0 : ℝ) ≤ (p : ℝ) ^ c := Real.rpow_nonneg (by linarith) c
  have h1 : ((p : ℝ) ^ c) ^ (2 * k) ≤ (t : ℝ) ^ (2 * k) := pow_le_pow_left₀ hpc0 hcon (2 * k)
  have h2 : ((p : ℝ) ^ c) ^ (2 * k) = (p : ℝ) ^ (c * ((2 * k : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  have h3 : (p : ℝ) ^ (((k + 1 : ℕ) : ℝ)) < (p : ℝ) ^ (c * ((2 * k : ℕ) : ℝ)) := by
    apply Real.rpow_lt_rpow_of_exponent_lt hp1
    push_cast
    linarith
  have h4 : ((t ^ (2 * k) : ℕ) : ℝ) < ((p ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast ht
  rw [Real.rpow_natCast] at h3
  push_cast at h4
  linarith

theorem shift_mod (a p q : ℕ) : a + p * q ≡ a [MOD p] := by
  unfold Nat.ModEq
  rw [Nat.add_mul_mod_self_left]

end LB1e445

theorem OMA.solution : OMA.R_Erdos445_erdos_445_R1.H1 := by
  intro h c hc
  have hc1 : 0 < 2 * c - 1 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * c - 1))
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hkpos
    omega
  have hkc : (k : ℝ) + 1 < 2 * k * c := by
    have := (div_lt_iff₀ hc1).mp hk
    nlinarith
  obtain ⟨P, hP⟩ := h k hk1
  rw [Filter.eventually_atTop]
  refine ⟨max P 2, fun p hp hprime n => ?_⟩
  have hp2 : 2 ≤ p := le_of_max_le_right hp
  have hpos : 0 < p := by omega
  obtain ⟨a, b, hra, ha, hrb, hb, hab⟩ :=
    hP p (le_of_max_le_left hp) hprime (n % p) (Nat.mod_lt n hpos)
  have hdm := Nat.div_add_mod n p
  unfold Erdos445.Erdos445Prop
  refine ⟨a + p * (n / p), b + p * (n / p), ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · have e : ((a + p * (n / p) : ℕ) : ℝ) = (n : ℝ) + ((a - n % p : ℕ) : ℝ) := by
      have h' : a + p * (n / p) = n + (a - n % p) := by omega
      rw [h']
      push_cast
      ring
    rw [e]
    have := LB1e445.rpow_bound (a - n % p) p k c (by omega) hkc ha
    linarith
  · omega
  · have e : ((b + p * (n / p) : ℕ) : ℝ) = (n : ℝ) + ((b - n % p : ℕ) : ℝ) := by
      have h' : b + p * (n / p) = n + (b - n % p) := by omega
      rw [h']
      push_cast
      ring
    rw [e]
    have := LB1e445.rpow_bound (b - n % p) p k c (by omega) hkc hb
    linarith
  · exact ((LB1e445.shift_mod a p (n / p)).mul (LB1e445.shift_mod b p (n / p))).trans hab
