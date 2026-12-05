import OMAReductions.R_Erdos30_erdos_30_R1
import Mathlib.NumberTheory.Chebyshev

-- Reduction Erdos30.erdos_30.R1.H1.R2 of step Erdos30.erdos_30.R1.H1
-- Credit: @Lexovian

/-!
# Unconditional Baker–Harman–Pintz and Chebyshev splitting of short-interval prime powers

The target step `OMA.R_Erdos30_erdos_30_R1.H1` asks whether for every `ε > 0`, eventually every
natural number `n` admits a prime power `q` with `n - n^ε ≤ q ≤ n`.

Unlike the Riemann-Hypothesis reduction `R1.H1.R1`, inside this reduction we prove unconditionally:
1. **Unconditional closure of `1 ≤ ε`** (`target_of_eps_ge_one`): taking `q = 2` closes all `ε ≥ 1`.
2. **Chebyshev `ψ → θ` prime-power stripping on `ε > 1/2`** (`theta_lt_of_psi_diff`): using
   `Chebyshev.psi_sub_theta_le_mul_sqrt` (`ψ x - θ x ≤ C √x`) and `Chebyshev.theta_le_psi`, any
   short-interval von Mangoldt lower bound `ψ(n) - ψ(n - n^δ) ≥ n^δ / 2` with `1/2 < δ ≤ 1`
   overwhelms higher prime powers and forces `Chebyshev.theta (n - n^δ) < Chebyshev.theta n`.
3. **Single-exponent monotonicity transfer from `21/40`** (`target_of_ge_bhp`): via monotonicity of
   `Chebyshev.theta` and `exists_prime_of_theta_lt`, the single-exponent Baker–Harman–Pintz bound
   at `21/40` automatically yields a genuine prime `p ∈ [n - n^ε, n]` (hence `IsPrimePow p`) for
   every `ε ∈ [21/40, 1)`.
4. **Exact prime-power witness extraction from `Chebyshev.psi`** (`exists_primePow_of_psi_lt`):
   strict growth `Chebyshev.psi (n - n^ε) < Chebyshev.psi n` directly produces a prime power
   `q ∈ [n - n^ε, n]` without rounding loss.

This splits `OMA.R_Erdos30_erdos_30_R1.H1` cleanly at the published unconditional
Baker–Harman–Pintz (2001) prime-gap exponent `21/40 = 0.525`:
- `H1`: Published Baker–Harman–Pintz short-interval Chebyshev `ψ` lower bound at the single
  exponent `21/40`.
- `H2`: Sub-BHP short-interval Chebyshev `ψ` strict growth on `0 < ε < 21/40`.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H1_R2

open Filter

/-- Published unconditional Baker–Harman–Pintz (2001) short-interval Chebyshev `ψ` lower bound at
the single exponent `21/40`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    (n : ℝ) ^ ((21 : ℝ) / 40) / 2 ≤
      Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ((21 : ℝ) / 40))

/-- Sub-BHP short-interval Chebyshev `ψ` strict growth for `0 < ε < 21/40`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < (21 : ℝ) / 40 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ε) < Chebyshev.psi (n : ℝ)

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
    ∃ p : ℕ, p.Prime ∧ y ≤ (p : ℝ) ∧ p ≤ n := by
  by_contra hnone
  push Not at hnone
  have hsub : (Finset.Ioc 0 ⌊(n : ℝ)⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    rw [Nat.floor_natCast] at hp
    have hpy : (p : ℝ) < y := lt_of_not_ge fun hge => not_le_of_gt (hnone p hp.2 hge) hp.1.2
    exact ⟨⟨hp.1.1, (Nat.le_floor_iff hy).mpr hpy.le⟩, hp.2⟩
  have hle : Chebyshev.theta (n : ℝ) ≤ Chebyshev.theta y := by
    unfold Chebyshev.theta
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => Real.log_natCast_nonneg p)
  linarith

private lemma exists_primePow_of_psi_lt {y : ℝ} {n : ℕ} (hy : 0 ≤ y)
    (hlt : Chebyshev.psi y < Chebyshev.psi (n : ℝ)) :
    ∃ q : ℕ, IsPrimePow q ∧ y ≤ (q : ℝ) ∧ q ≤ n := by
  by_contra hnone
  push Not at hnone
  have hle : Chebyshev.psi (n : ℝ) ≤ Chebyshev.psi y := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    calc
      ∑ k ∈ Finset.Ioc 0 n, ArithmeticFunction.vonMangoldt k
          = ∑ k ∈ (Finset.Ioc 0 n).filter IsPrimePow, ArithmeticFunction.vonMangoldt k := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot => ?_
            have hkpp : ¬ IsPrimePow k := fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
            exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hkpp
      _ ≤ ∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun k _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            intro k hk
            rw [Finset.mem_filter, Finset.mem_Ioc] at hk
            rw [Finset.mem_Ioc]
            have hky : (k : ℝ) < y :=
              lt_of_not_ge fun hge => not_le_of_gt (hnone k hk.2 hge) hk.1.2
            exact ⟨hk.1.1, (Nat.le_floor_iff hy).mpr hky.le⟩
  linarith

private lemma theta_lt_of_psi_diff {δ : ℝ} (hδ_lo : (1 : ℝ) / 2 < δ)
    (hpsi : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ δ / 2 ≤ Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ δ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ δ) < Chebyshev.theta (n : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hη : 0 < δ - (1 : ℝ) / 2 := by linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (δ - (1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpsi, hlim.eventually_ge_atTop (2 * (max C 0 + 1)), eventually_ge_atTop 1]
    with n hpsi_n hbig hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  set y : ℝ := (n : ℝ) - (n : ℝ) ^ δ
  have hstrip_n : Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) ≤
      max C 0 * Real.sqrt (n : ℝ) :=
    (hC (n : ℝ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg (n : ℝ)))
  have htheta_y : Chebyshev.theta y ≤ Chebyshev.psi y := Chebyshev.theta_le_psi y
  have hpow_gt : 2 * (max C 0 + 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ δ := by
    rw [Real.sqrt_eq_rpow]
    calc
      2 * (max C 0 + 1) * (n : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (n : ℝ) ^ (δ - (1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ ((δ - (1 : ℝ) / 2) + (1 : ℝ) / 2) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ δ := by ring_nf
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hstrict : max C 0 * Real.sqrt (n : ℝ) < (n : ℝ) ^ δ / 2 := by nlinarith
  dsimp [y] at htheta_y ⊢
  linarith

private lemma target_of_eps_ge_one {ε : ℝ} (hε1 : 1 ≤ ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ q : ℕ, IsPrimePow q ∧ (n : ℝ) - (n : ℝ) ^ ε ≤ (q : ℝ) ∧ q ≤ n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine ⟨2, Nat.prime_two.isPrimePow, ?_, hn⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ ε := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hn1 hε1
  norm_num
  linarith

private lemma target_of_ge_bhp (h1 : H1) {ε : ℝ}
    (hε_lo : (21 : ℝ) / 40 ≤ ε) (hε_hi : ε ≤ 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ q : ℕ, IsPrimePow q ∧ (n : ℝ) - (n : ℝ) ^ ε ≤ (q : ℝ) ∧ q ≤ n := by
  have htheta_bhp := theta_lt_of_psi_diff (by norm_num : (1 : ℝ) / 2 < (21 : ℝ) / 40) h1
  filter_upwards [htheta_bhp, eventually_ge_atTop 1] with n hlt hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hpow_le_n : (n : ℝ) ^ ε ≤ (n : ℝ) := by
    calc
      (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hε_hi
      _ = (n : ℝ) := Real.rpow_one _
  have hpow_mono : (n : ℝ) ^ ((21 : ℝ) / 40) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hε_lo
  have hy_nn : 0 ≤ (n : ℝ) - (n : ℝ) ^ ε := by linarith
  have htheta_eps : Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ ε) < Chebyshev.theta (n : ℝ) :=
    (theta_mono_le (by linarith)).trans_lt hlt
  obtain ⟨p, hp, hplo, hphi⟩ := exists_prime_of_theta_lt hy_nn htheta_eps
  exact ⟨p, hp.isPrimePow, hplo, hphi⟩

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1.H1 := by
  intro h1 h2 ε hε
  by_cases hε1 : 1 ≤ ε
  · exact target_of_eps_ge_one hε1
  · push Not at hε1
    by_cases hbhp : (21 : ℝ) / 40 ≤ ε
    · exact target_of_ge_bhp h1 hbhp hε1.le
    · push Not at hbhp
      have hε_le1 : ε ≤ 1 := by linarith
      filter_upwards [h2 ε hε hbhp, eventually_ge_atTop 1] with n hpsi hn1
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hpow_le_n : (n : ℝ) ^ ε ≤ (n : ℝ) := by
        calc
          (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hε_le1
          _ = (n : ℝ) := Real.rpow_one _
      exact exists_primePow_of_psi_lt (by linarith) hpsi

end Proof

end OMA.R_Erdos30_erdos_30_R1_H1_R2
