import OMAStatements.S_arxiv_2202_10607
import Mathlib

-- Proposition 1, case 2(a) of arXiv:2202.10607. With Q(z) = (z - 1) P(z) = z^(q+1) - (1+δ) z^J + δ,
-- the intermediate value theorem gives a negative real root r of Q, and R = -r satisfies
-- R^(q+1) = (1+δ) R^J + δ. Any root z of P has |z|^(q+1) ≤ (1+δ) |z|^J + δ, which forces |z| ≤ R.

namespace OMA.Proof_arxiv_2202_10607

open OMA.S_arxiv_2202_10607

theorem key (J q : ℕ) (δ : ℝ) (hJq : J ≤ q) (z : ℂ) :
    (z - 1) * P J q δ z = z ^ (q + 1) - (1 + (δ : ℂ)) * z ^ J + δ := by
  have hIcc : Finset.Icc J q = Finset.Ico J (q + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  unfold P
  rw [hIcc, Finset.sum_Ico_eq_sub _ (by omega : J ≤ q + 1)]
  have h1 := mul_geom_sum z (q + 1)
  have h2 := mul_geom_sum z J
  linear_combination h1 - (1 + (δ : ℂ)) * h2

theorem main_proof : ∀ (J q : ℕ) (δ : ℝ), J < q → Odd J → Even q → 0 < δ →
    ∃ r : ℝ, r < 0 ∧ P J q δ (r : ℂ) = 0 ∧
      (∀ z : ℂ, P J q δ z = 0 → ‖z‖ ≤ -r) ∧
      (∀ ρ : ℝ, 0 < ρ → P J q δ (ρ : ℂ) = 0 → ρ < -r) := by
  intro J q δ hJq hJ hq hδ
  have hJ1 : 1 ≤ J := hJ.pos
  have hq1 : Odd (q + 1) := hq.add_one
  set f : ℝ → ℝ := fun x => x ^ (q + 1) - (1 + δ) * x ^ J + δ with hf
  have hcont : ContinuousOn f (Set.Icc (-(2 + δ)) 0) := by
    apply Continuous.continuousOn
    fun_prop
  have hM1 : (1 : ℝ) ≤ 2 + δ := by linarith
  have hfM : f (-(2 + δ)) < 0 := by
    simp only [hf]
    rw [hq1.neg_pow, hJ.neg_pow]
    have hMJ : (2 + δ) ≤ (2 + δ) ^ J := le_self_pow₀ hM1 (by omega)
    have hpow : (2 + δ) ^ (J + 1) ≤ (2 + δ) ^ (q + 1) := pow_le_pow_right₀ hM1 (by omega)
    rw [pow_succ] at hpow
    nlinarith
  have hf0 : f 0 = δ := by
    simp only [hf]
    rw [zero_pow (by omega), zero_pow (by omega)]
    ring
  obtain ⟨r, hr, hfr⟩ : ∃ r ∈ Set.Icc (-(2 + δ)) 0, f r = 0 := by
    have := intermediate_value_Icc (by linarith : -(2 + δ) ≤ 0) hcont
    exact this ⟨hfM.le, by rw [hf0]; exact hδ.le⟩
  have hr0 : r < 0 := by
    rcases lt_or_eq_of_le hr.2 with h | h
    · exact h
    · rw [h, hf0] at hfr; linarith
  -- the relation for R = -r
  have hR : (-r) ^ (q + 1) = (1 + δ) * (-r) ^ J + δ := by
    rw [hq1.neg_pow, hJ.neg_pow]
    simp only [hf] at hfr
    linarith
  have hRpos : 0 < -r := by linarith
  -- modulus bound
  have hbound : ∀ z : ℂ, P J q δ z = 0 → ‖z‖ ≤ -r := by
    intro z hz
    have hk := key J q δ hJq.le z
    rw [hz, mul_zero] at hk
    have hzq : z ^ (q + 1) = (1 + (δ : ℂ)) * z ^ J - δ := by linear_combination -hk
    have hn : ‖z‖ ^ (q + 1) ≤ (1 + δ) * ‖z‖ ^ J + δ := by
      rw [← norm_pow, hzq]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      have : ‖(1 + (δ : ℂ))‖ = 1 + δ := by
        rw [show (1 + (δ : ℂ)) = ((1 + δ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      rw [this]
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨m, hm⟩ : ∃ m, q + 1 = m + J := ⟨q + 1 - J, by omega⟩
    have hm0 : m ≠ 0 := by omega
    rw [hm, pow_add] at hn hR
    have hsJ : (-r) ^ J ≤ ‖z‖ ^ J := pow_le_pow_left₀ hRpos.le hlt.le J
    have hsm : (-r) ^ m < ‖z‖ ^ m := pow_lt_pow_left₀ hlt hRpos.le hm0
    have hRJ : 0 < (-r) ^ J := pow_pos hRpos J
    have hRm : 1 + δ < (-r) ^ m := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    nlinarith
  refine ⟨r, hr0, ?_, hbound, ?_⟩
  · have hk := key J q δ hJq.le (r : ℂ)
    have hrhs : (r : ℂ) ^ (q + 1) - (1 + (δ : ℂ)) * (r : ℂ) ^ J + δ = ((f r : ℝ) : ℂ) := by
      simp only [hf]; push_cast; ring
    rw [hrhs, hfr, Complex.ofReal_zero] at hk
    rcases mul_eq_zero.mp hk with h | h
    · exfalso
      have : (r : ℂ) = ((1 : ℝ) : ℂ) := by rw [Complex.ofReal_one]; linear_combination h
      have := Complex.ofReal_injective this
      linarith
    · exact h
  · intro ρ hρ hPρ
    have hle := hbound _ hPρ
    rw [Complex.norm_real, Real.norm_of_nonneg hρ.le] at hle
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have hk := key J q δ hJq.le (ρ : ℂ)
      rw [hPρ, mul_zero] at hk
      have hreal : ρ ^ (q + 1) - (1 + δ) * ρ ^ J + δ = 0 := by
        have : ((ρ ^ (q + 1) - (1 + δ) * ρ ^ J + δ : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by
          push_cast; rw [← hk]
        exact Complex.ofReal_injective this
      rw [h] at hreal
      linarith

end OMA.Proof_arxiv_2202_10607

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_10607.main :=
  OMA.Proof_arxiv_2202_10607.main_proof
