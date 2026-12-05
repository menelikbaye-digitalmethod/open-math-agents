import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev

-- Reduction Erdos30.erdos_30.R1.H1.R1.H1.R1 of step Erdos30.erdos_30.R1.H1.R1.H1
-- Credit: @Lexovian

/-!
# Prime-power stripping and unconditional super-linear closure for von Koch's Chebyshev bound

The target step `OMA.R_Erdos30_erdos_30_R1_H1_R1.H1` asks that for every `η > 0`, eventually
`|(∑ k ∈ Finset.Icc 1 x, Λ k) - x| ≤ x^(1/2 + η)`.

Inside this reduction we prove unconditionally:
1. **Exact `Chebyshev.psi` identification** (`sum_Icc_vonMangoldt_eq_psi`):
   `∑ k ∈ Finset.Icc 1 x, Λ k = Chebyshev.psi (x : ℝ)` for every `x : ℕ`.
2. **Global linear Chebyshev envelope** (`abs_psi_sub_self_le`): using
   `Chebyshev.psi_le_const_mul_self` and `Chebyshev.psi_nonneg`,
   `|Chebyshev.psi (x : ℝ) - x| ≤ (Real.log 4 + 4) * x` for every `x : ℕ`.
3. **Unconditional closure of the entire regime `η > 1/2`** (`vonKoch_of_eta_gt_half`): whenever
   `η > 1/2`, `(Real.log 4 + 4) * x ≤ x^(1/2 + η)` eventually, discharging all `η > 1/2` without
   any unproved hypothesis.
4. **Unconditional prime-power stripping (`ψ → θ`) on `0 < η ≤ 1/2`** (`vonKoch_of_eta_le_half`):
   using `Chebyshev.psi_sub_theta_le_mul_sqrt` (`ψ x - θ x ≤ C √x`) and `Chebyshev.theta_le_psi`,
   all higher prime powers `p^k` (`k ≥ 2`) contribute `O(√x) = o(x^(1/2 + η))`.

This reduces `OMA.R_Erdos30_erdos_30_R1_H1_R1.H1` cleanly to one-sided pure-prime `Chebyshev.theta`
error bounds on the critical strip `0 < η ≤ 1/2`:
- `H1`: Pure-prime Chebyshev `θ` upper error bound `θ(x) ≤ x + x^(1/2 + η) / 2` on `0 < η ≤ 1/2`.
- `H2`: Pure-prime Chebyshev `θ` lower error bound `x - x^(1/2 + η) ≤ θ(x)` on `0 < η ≤ 1/2`.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1

open Filter

/-- Pure-prime Chebyshev `θ` upper error bound on the critical regime `0 < η ≤ 1/2`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ (1 : ℝ) / 2 → ∀ᶠ x : ℕ in Filter.atTop,
    Chebyshev.theta (x : ℝ) ≤ (x : ℝ) + (x : ℝ) ^ ((1 : ℝ) / 2 + η) / 2

/-- Pure-prime Chebyshev `θ` lower error bound on the critical regime `0 < η ≤ 1/2`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ (1 : ℝ) / 2 → ∀ᶠ x : ℕ in Filter.atTop,
    (x : ℝ) - (x : ℝ) ^ ((1 : ℝ) / 2 + η) ≤ Chebyshev.theta (x : ℝ)

section Proof

private lemma sum_Icc_vonMangoldt_eq_psi (x : ℕ) :
    (∑ k ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt k) = Chebyshev.psi (x : ℝ) := by
  unfold Chebyshev.psi
  rw [Nat.floor_natCast]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

private lemma abs_psi_sub_self_le (x : ℕ) :
    |Chebyshev.psi (x : ℝ) - (x : ℝ)| ≤ (Real.log 4 + 4) * (x : ℝ) := by
  have hx : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hpsi_lo : 0 ≤ Chebyshev.psi (x : ℝ) := Chebyshev.psi_nonneg (x : ℝ)
  have hpsi_hi : Chebyshev.psi (x : ℝ) ≤ (Real.log 4 + 4) * (x : ℝ) :=
    Chebyshev.psi_le_const_mul_self hx
  have hlog4 : 0 ≤ Real.log 4 * (x : ℝ) :=
    mul_nonneg (Real.log_nonneg (by norm_num)) hx
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

private lemma vonKoch_of_eta_gt_half {η : ℝ} (hη : (1 : ℝ) / 2 < η) :
    ∀ᶠ x : ℕ in Filter.atTop,
      |(∑ k ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt k) - (x : ℝ)| ≤
        (x : ℝ) ^ ((1 : ℝ) / 2 + η) := by
  have hpos : 0 < η - (1 : ℝ) / 2 := by linarith
  have hlim : Tendsto (fun x : ℕ => (x : ℝ) ^ (η - (1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop (Real.log 4 + 4), eventually_ge_atTop 1]
    with x hbig hx1
  rw [sum_Icc_vonMangoldt_eq_psi]
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hmul : (Real.log 4 + 4) * (x : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 2 + η) := by
    calc
      (Real.log 4 + 4) * (x : ℝ)
          ≤ (x : ℝ) ^ (η - (1 : ℝ) / 2) * (x : ℝ) :=
            mul_le_mul_of_nonneg_right hbig hx_pos.le
      _ = (x : ℝ) ^ (η - (1 : ℝ) / 2) * (x : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
      _ = (x : ℝ) ^ ((1 : ℝ) / 2 + η) := by
            rw [← Real.rpow_add hx_pos]
            congr 1
            ring
  exact (abs_psi_sub_self_le x).trans hmul

private lemma vonKoch_of_eta_le_half (h1 : H1) (h2 : H2) {η : ℝ}
    (hη_lo : 0 < η) (hη_hi : η ≤ (1 : ℝ) / 2) :
    ∀ᶠ x : ℕ in Filter.atTop,
      |(∑ k ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt k) - (x : ℝ)| ≤
        (x : ℝ) ^ ((1 : ℝ) / 2 + η) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hlim : Tendsto (fun x : ℕ => (x : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη_lo).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1 η hη_lo hη_hi, h2 η hη_lo hη_hi,
    hlim.eventually_ge_atTop (2 * max C 0), eventually_ge_atTop 1]
    with x hhi hlo hbig hx1
  rw [sum_Icc_vonMangoldt_eq_psi]
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hstrip : Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ) ≤
      max C 0 * Real.sqrt (x : ℝ) :=
    (hC (x : ℝ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg (x : ℝ)))
  have hsqrt_pow : max C 0 * Real.sqrt (x : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 2 + η) / 2 := by
    have hmul : (2 * max C 0) * (x : ℝ) ^ ((1 : ℝ) / 2) ≤ (x : ℝ) ^ ((1 : ℝ) / 2 + η) := by
      calc
        (2 * max C 0) * (x : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (x : ℝ) ^ η * (x : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hx_pos.le _)
        _ = (x : ℝ) ^ ((1 : ℝ) / 2 + η) := by
              rw [← Real.rpow_add hx_pos]
              congr 1
              ring
    rw [Real.sqrt_eq_rpow]
    linarith
  have htheta_le : Chebyshev.theta (x : ℝ) ≤ Chebyshev.psi (x : ℝ) :=
    Chebyshev.theta_le_psi (x : ℝ)
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R1.H1 := by
  intro h1 h2 η hη
  by_cases hgt : (1 : ℝ) / 2 < η
  · exact vonKoch_of_eta_gt_half hgt
  · exact vonKoch_of_eta_le_half h1 h2 hη (not_lt.mp hgt)

end OMA.R_Erdos30_erdos_30_R1_H1_R1_H1_R1
