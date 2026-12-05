import OMAReductions.R_PowerfulNumbersDensity_error_term_improvement_R1
import Mathlib

/-!
Separate the fixed-width zero-free strip for the zeta function from
the analytic estimate on the first summatory mean of the Möbius function.
The zero-free hypothesis holds with σ = 7/8 in the external openai/math
result OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re.
The passage from this mean to the pointwise sum is proved below using
only the unit bound on increments. A bound with exponent b < 2 on the
first mean gives exponent b/2 < 1 on the original sum.
-/
namespace OMA.R_PowerfulNumbersDensity_error_term_improvement_R1_H1_R1

open Finset
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
    ∀ s : ℂ, σ < s.re → s ≠ 1 → riemannZeta s ≠ 0

def H2 : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < 1 →
    (∀ s : ℂ, σ < s.re → s ≠ 1 → riemannZeta s ≠ 0) →
    ∃ b C : ℝ, 0 ≤ b ∧ b < 2 ∧ 0 ≤ C ∧ ∀ n : ℕ,
      |∑ j ∈ Ioc 0 n, ∑ k ∈ Ioc 0 j, (μ k : ℝ)| ≤ C * (n : ℝ) ^ b

lemma window_sum (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Ioc m n, f j = (∑ j ∈ Ioc 0 n, f j) - ∑ j ∈ Ioc 0 m, f j := by
  have hs : (∑ j ∈ Ioc 0 n, f j) =
      (∑ j ∈ Ioc 0 m, f j) + ∑ j ∈ Ioc m n, f j := by
    rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le (le_refl m)),
      Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le m) hmn]
  linarith

lemma sum_lipschitz (g : ℕ → ℝ) (hg : ∀ k, |g k| ≤ 1) {j n : ℕ} (hj : j ≤ n) :
    |(∑ k ∈ Ioc 0 n, g k) - ∑ k ∈ Ioc 0 j, g k| ≤ ((n - j : ℕ) : ℝ) := by
  rw [← window_sum g hj]
  calc
    _ ≤ ∑ k ∈ Ioc j n, |g k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Ioc j n, (1 : ℝ) := Finset.sum_le_sum fun k _ => hg k
    _ = _ := by simp

lemma desmooth (g : ℕ → ℝ) (hg : ∀ k, |g k| ≤ 1) (b C : ℝ)
    (hb : 0 ≤ b) (hb2 : b < 2) (hC : 0 ≤ C)
    (hmean : ∀ n : ℕ, |∑ j ∈ Ioc 0 n, ∑ k ∈ Ioc 0 j, g k| ≤ C * (n : ℝ) ^ b)
    (n : ℕ) : |∑ k ∈ Ioc 0 n, g k| ≤ (2*C+2) * (n : ℝ) ^ (b/2) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp only [Finset.Ioc_self, Finset.sum_empty, abs_zero]
    positivity
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnp : 0 < (n : ℝ) := by linarith
  let t := (n : ℝ) ^ (b/2)
  have ht1 : 1 ≤ t := Real.one_le_rpow hn1 (by linarith)
  have htn : t ≤ (n : ℝ) := by
    simpa [t] using Real.rpow_le_rpow_of_exponent_le hn1 (show b/2 ≤ 1 by linarith)
  have ht2 : t*t = (n : ℝ) ^ b := by
    dsimp [t]
    rw [← Real.rpow_add hnp]
    congr 1 <;> ring
  let h : ℕ := ⌈t⌉₊
  have hhn : h ≤ n := Nat.ceil_le.mpr htn
  have hth : t ≤ (h : ℝ) := Nat.le_ceil t
  have hh : (h : ℝ) ≤ 2*t := by
    have hh' : (h : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hpos : 0 < (h : ℝ) := by linarith
  let F := fun j : ℕ => ∑ k ∈ Ioc 0 j, g k
  let W := Ioc (n-h) n
  have hc : W.card = h := by dsimp [W]; rw [Nat.card_Ioc]; omega
  have he : |∑ j ∈ W, (F n - F j)| ≤ (h : ℝ)*(h : ℝ) := by
    calc
      _ ≤ ∑ j ∈ W, |F n - F j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ W, (h : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_Ioc.mp hj
        exact (sum_lipschitz g hg hj'.2).trans (by exact_mod_cast (show n-j ≤ h by omega))
      _ = _ := by simp [hc]
  have hav : |∑ j ∈ W, F j| ≤ 2*C*((n : ℝ)^b) := by
    change |∑ j ∈ Ioc (n-h) n, F j| ≤ _
    rw [window_sum F (Nat.sub_le n h)]
    have hj : ((n-h : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n h
    have hlow := (hmean (n-h)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hj hb) hC)
    calc
      _ ≤ |∑ j ∈ Ioc 0 n, F j| + |∑ j ∈ Ioc 0 (n-h), F j| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (∑ j ∈ Ioc 0 n, F j)
          (-(∑ j ∈ Ioc 0 (n-h), F j))
      _ ≤ _ := by
        change |∑ j ∈ Ioc 0 n, ∑ k ∈ Ioc 0 j, g k| +
          |∑ j ∈ Ioc 0 (n-h), ∑ k ∈ Ioc 0 j, g k| ≤ _
        linarith [hmean n]
  have hid : (h : ℝ)*F n = (∑ j ∈ W, F j) + ∑ j ∈ W, (F n-F j) := by
    rw [Finset.sum_sub_distrib]
    simp [hc]
  have hbound : (h : ℝ)*|F n| ≤ (h : ℝ)*((2*C+2)*t) := by
    calc
      (h : ℝ)*|F n| = |(h : ℝ)*F n| := by rw [abs_mul, abs_of_pos hpos]
      _ ≤ |∑ j ∈ W, F j| + |∑ j ∈ W, (F n-F j)| := by rw [hid]; exact abs_add_le _ _
      _ ≤ 2*C*(t*t) + (h : ℝ)*(h : ℝ) := by rw [ht2]; exact add_le_add hav he
      _ ≤ _ := by
        have hprod := mul_le_mul_of_nonneg_left hth (show 0 ≤ 2*C*t by positivity)
        have hsq := mul_le_mul_of_nonneg_left hh hpos.le
        linarith only [hprod, hsq]
  change |F n| ≤ (2*C+2)*t
  exact le_of_not_gt fun bad => (not_lt_of_ge hbound) (mul_lt_mul_of_pos_left bad hpos)

theorem main : H1 → H2 → OMA.R_PowerfulNumbersDensity_error_term_improvement_R1.H1 := by
  rintro ⟨σ, hs, hs1, hz⟩ analytic
  obtain ⟨b, C, hb, hb2, hC, hmean⟩ := analytic σ hs hs1 hz
  refine ⟨b/2, 2*C+2, by linarith, by linarith, by linarith, ?_⟩
  exact desmooth (fun k => (μ k : ℝ)) (fun k => by
    rcases ArithmeticFunction.moebius_eq_or k with hk | hk | hk <;> rw [hk] <;> norm_num) b C hb hb2 hC hmean

end OMA.R_PowerfulNumbersDensity_error_term_improvement_R1_H1_R1
