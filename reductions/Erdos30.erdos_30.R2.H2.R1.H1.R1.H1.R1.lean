import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev

-- Reduction Erdos30.erdos_30.R2.H2.R1.H1.R1.H1.R1 of step Erdos30.erdos_30.R2.H2.R1.H1.R1.H1
-- Credit: @Lexovian

/-!
# Constant-factor absorption and `Chebyshev.theta` characterization on `(0, 1/2]`

The target step `OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1.H1` asks that for every `0 < δ ≤ 1/2`,
there exists `K : ℕ` such that every `n ≥ K` admits a prime `p` with `p ≤ n` and
`n - n^δ / 8 ≤ p`.

Inside this reduction we prove unconditionally:
1. **Exact `Chebyshev.theta` prime extraction** (`exists_prime_of_theta_lt`): strict growth
   `Chebyshev.theta y < Chebyshev.theta (n : ℝ)` (`0 ≤ y`) directly produces a prime `p` with
   `p ≤ n` and `y ≤ p`.
2. **Monotonicity of `Chebyshev.theta`** (`theta_mono_le`): `x ≤ y → θ(x) ≤ θ(y)`.
3. **Complete constant-factor `/ 8` absorption on `0 < δ < 1/2`** (`sub_half_absorb_eight`):
   for every `0 < δ < 1/2`, choosing `η = δ / 2 ∈ (0, 1/2)` satisfies `n^η ≤ n^δ / 8` eventually,
   so factor-free `Chebyshev.theta ((n : ℝ) - (n : ℝ)^η) < Chebyshev.theta (n : ℝ)` implies the
   `/ 8`-scaled prime bound with zero loss of generality.
4. **Square-root conversion at `δ = 1/2`**: via `Real.sqrt_eq_rpow`, `n^(1/2) / 8 = √n / 8`.

This splits `OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1.H1` cleanly at the Legendre–Oppermann endpoint
`δ = 1/2`:
- `H1`: Oppermann-scale `Chebyshev.theta` strict growth on `[n - √n / 8, n]`.
- `H2`: Factor-free strictly sub-Legendre (`0 < η < 1/2`) `Chebyshev.theta` strict growth on
  `[n - n^η, n]`.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1

open Filter

/-- Oppermann-scale `Chebyshev.theta` strict growth at the square-root endpoint `δ = 1/2`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.theta ((n : ℝ) - Real.sqrt (n : ℝ) / 8) < Chebyshev.theta (n : ℝ)

/-- Factor-free strictly sub-Legendre (`0 < η < 1/2`) `Chebyshev.theta` strict growth. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ η) < Chebyshev.theta (n : ℝ)

section Proof

private lemma theta_mono_le {x y : ℝ} (hxy : x ≤ y) :
    Chebyshev.theta x ≤ Chebyshev.theta y := by
  unfold Chebyshev.theta
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => Real.log_natCast_nonneg p)
  intro p hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hxy)⟩, hp.2⟩

private lemma exists_prime_of_theta_lt {y : ℝ} {n : ℕ} (hy : 0 ≤ y)
    (hlt : Chebyshev.theta y < Chebyshev.theta (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ y ≤ (p : ℝ) := by
  by_contra hnone
  push Not at hnone
  have hsub : (Finset.Ioc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    rw [Nat.floor_natCast] at hp
    have hpy : (p : ℝ) < y := hnone p hp.2 hp.1.2
    exact ⟨⟨hp.1.1, (Nat.le_floor_iff hy).mpr hpy.le⟩, hp.2⟩
  have hle : Chebyshev.theta (n : ℝ) ≤ Chebyshev.theta y := by
    unfold Chebyshev.theta
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => Real.log_natCast_nonneg p)
  linarith

private lemma sub_half_absorb_eight (h2 : H2) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < (1 : ℝ) / 2) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n →
      ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 8 ≤ (p : ℝ) := by
  let η : ℝ := δ / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  have hη_lt : η < (1 : ℝ) / 2 := by dsimp [η]; linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ δ / 8 ≤ (p : ℝ) := by
    filter_upwards [h2 η hη_pos hη_lt, hlim.eventually_ge_atTop (8 : ℝ), eventually_ge_atTop 1]
      with n htheta hbig hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h8 : (8 : ℝ) * (n : ℝ) ^ η ≤ (n : ℝ) ^ δ := by
      calc
        (8 : ℝ) * (n : ℝ) ^ η ≤ (n : ℝ) ^ η * (n : ℝ) ^ η :=
          mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hn_pos.le η)
        _ = (n : ℝ) ^ δ := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          dsimp [η]
          ring
    have hpow_le : (n : ℝ) ^ δ ≤ (n : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith : δ ≤ 1)).trans_eq
        (Real.rpow_one (n : ℝ))
    have hy_lo : 0 ≤ (n : ℝ) - (n : ℝ) ^ δ / 8 := by linarith
    have hy_le : (n : ℝ) - (n : ℝ) ^ δ / 8 ≤ (n : ℝ) - (n : ℝ) ^ η := by linarith
    have hlt : Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ δ / 8) < Chebyshev.theta (n : ℝ) :=
      (theta_mono_le hy_le).trans_lt htheta
    exact exists_prime_of_theta_lt hy_lo hlt
  exact Filter.eventually_atTop.mp hev

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 δ hδ_pos hδ_le
  rcases lt_or_eq_of_le hδ_le with hδ_lt | rfl
  · exact sub_half_absorb_eight h2 hδ_pos hδ_lt
  · have hev : ∀ᶠ n : ℕ in Filter.atTop,
        ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 2) / 8 ≤ (p : ℝ) := by
      filter_upwards [h1, eventually_ge_atTop 1] with n htheta hn1
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)).trans_eq
          (Real.rpow_one (n : ℝ))
      have hy_lo : 0 ≤ (n : ℝ) - Real.sqrt (n : ℝ) / 8 := by linarith
      obtain ⟨p, hp, hpn, hplo⟩ := exists_prime_of_theta_lt hy_lo htheta
      rw [← Real.sqrt_eq_rpow (n : ℝ)]
      exact ⟨p, hp, hpn, hplo⟩
    exact Filter.eventually_atTop.mp hev

end OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1
