import OMAStatements.S_oeis_a172333
import Mathlib

/-!
OEIS A172333.

First part: with `p = 3 k - 1` and `q = 14 k - 1` prime and `k > 1`, `m = 28 p` and
`m + 22 = 6 q`; `p` is prime to `28` and `q` to `6`, so `sigma(m) = 56 (p + 1) = 168 k` and
`sigma(m + 22) = 12 (q + 1) = 168 k`.

Second part: `n = 28 (3 k - 1) ≤ x` means `k ≤ (x + 28) / 84`, so `N x = K ((x + 28) / 84)`.
With `Y = (x + 28) / 84` (rounded down) we have `Y / x → 1 / 84` and
`log Y / log x = 1 + log (Y / x) / log x → 1`, hence
`N x / (x / log^2 x) = K Y / (Y / log^2 Y) * (Y / x) * (log x / log Y)^2 → C / 84`.
-/

namespace OMA.A172333

open OMA.S_oeis_a172333

lemma sigma_prime (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hp]

lemma first_part (k : ℕ) (hk : 1 < k) (hpair : Pair k) : IsTerm (28 * (3 * k - 1)) := by
  obtain ⟨hp, hq⟩ := hpair
  refine ⟨by omega, ?_⟩
  have h28 : Nat.Coprime 28 (3 * k - 1) := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have h1 : 3 * k - 1 ∣ 2 * (2 * 7) := hdvd
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h
    · have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
      omega
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
        omega
      · have h2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)).1 h
        omega
  have h6 : Nat.Coprime 6 (14 * k - 1) := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
    intro hdvd
    have h1 : 14 * k - 1 ∣ 2 * 3 := hdvd
    rcases (Nat.Prime.dvd_mul hq).1 h1 with h | h
    · have h2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h
      omega
    · have h2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h
      omega
  have e : 28 * (3 * k - 1) + 22 = 6 * (14 * k - 1) := by omega
  have s28 : ArithmeticFunction.sigma 1 28 = 56 := by decide
  have s6 : ArithmeticFunction.sigma 1 6 = 12 := by decide
  rw [e, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h28,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h6, sigma_prime _ hp,
    sigma_prime _ hq, s28, s6]
  omega

end OMA.A172333

open OMA.S_oeis_a172333 OMA.A172333 in
theorem OMA.solution : type_of% @OMA.S_oeis_a172333.main := by
  refine ⟨first_part, ?_⟩
  rintro ⟨C, hC, hK⟩
  refine ⟨C / 84, by positivity, ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, ∀ x, Y x = (x + 28) / 84 :=
    ⟨fun x => (x + 28) / 84, fun _ => rfl⟩
  have hNK : ∀ x, N x = K (Y x) := by
    classical
    intro x
    unfold N K
    symm
    refine Finset.card_bij (fun k _ => 28 * (3 * k - 1)) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      obtain ⟨hk3, hk4⟩ := Finset.mem_Icc.1 hk1
      rw [hY] at hk4
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, k, by omega, hk2, rfl⟩
    · intro k hk k' hk' heq
      have h1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
      have h2 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk').1).1
      have heq' : 28 * (3 * k - 1) = 28 * (3 * k' - 1) := heq
      omega
    · intro n hn
      obtain ⟨hn1, k, hk1, hk2, rfl⟩ := Finset.mem_filter.1 hn
      obtain ⟨hn3, hn4⟩ := Finset.mem_Icc.1 hn1
      refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, ?_⟩, hk2⟩, rfl⟩
      rw [hY]
      omega
  have hYtop : Filter.Tendsto Y Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun b => ⟨84 * b, fun x hx => ?_⟩
    rw [hY]
    omega
  have hcast : Filter.Tendsto (fun x : ℕ => (x : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun x : ℕ => ((x : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hcast
  have hratio : Filter.Tendsto (fun x : ℕ => (Y x : ℝ) / (x : ℝ)) Filter.atTop
      (nhds (1 / 84)) := by
    have hlow : Filter.Tendsto (fun x : ℕ => (1 : ℝ) / 84 - (2 / 3) * ((x : ℝ))⁻¹)
        Filter.atTop (nhds (1 / 84)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ) / 84)).sub (hinv.const_mul (2 / 3 : ℝ))
      rw [mul_zero, sub_zero] at h1
      exact h1
    have hup : Filter.Tendsto (fun x : ℕ => (1 : ℝ) / 84 + (1 / 3) * ((x : ℝ))⁻¹)
        Filter.atTop (nhds (1 / 84)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ) / 84)).add (hinv.const_mul (1 / 3 : ℝ))
      rw [mul_zero, add_zero] at h1
      exact h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      have h1 : x + 28 < 84 * Y x + 84 := by
        rw [hY]
        omega
      have h2 : (x : ℝ) + 28 < 84 * (Y x : ℝ) + 84 := by exact_mod_cast h1
      rw [le_div_iff₀ hx']
      have e : ((1 : ℝ) / 84 - 2 / 3 * ((x : ℝ))⁻¹) * (x : ℝ) = (x : ℝ) / 84 - 2 / 3 := by
        field_simp
      rw [e]
      linarith
    · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      have h1 : 84 * Y x ≤ x + 28 := by
        rw [hY]
        omega
      have h2 : 84 * (Y x : ℝ) ≤ (x : ℝ) + 28 := by exact_mod_cast h1
      rw [div_le_iff₀ hx']
      have e : ((1 : ℝ) / 84 + 1 / 3 * ((x : ℝ))⁻¹) * (x : ℝ) = (x : ℝ) / 84 + 1 / 3 := by
        field_simp
      rw [e]
      linarith
  have hlogx : Filter.Tendsto (fun x : ℕ => Real.log (x : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hlog0 : Filter.Tendsto
      (fun x : ℕ => Real.log ((Y x : ℝ) / (x : ℝ)) / Real.log (x : ℝ)) Filter.atTop (nhds 0) :=
    ((Real.continuousAt_log (by norm_num : (1 : ℝ) / 84 ≠ 0)).tendsto.comp hratio).div_atTop
      hlogx
  have hlogY : Filter.Tendsto (fun x : ℕ => Real.log (Y x : ℝ) / Real.log (x : ℝ))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto
        (fun x : ℕ => 1 + Real.log ((Y x : ℝ) / (x : ℝ)) / Real.log (x : ℝ))
        Filter.atTop (nhds (1 + 0)) := tendsto_const_nhds.add hlog0
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 84] with x hx
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hY1 : 1 ≤ Y x := by
      rw [hY]
      omega
    have hY0 : (0 : ℝ) < (Y x : ℝ) := by exact_mod_cast hY1
    have hlx : Real.log (x : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < x))).ne'
    rw [Real.log_div hY0.ne' hx0.ne']
    field_simp
    ring
  have hmain : Filter.Tendsto
      (fun x : ℕ => (K (Y x) : ℝ) / ((Y x : ℝ) / Real.log (Y x : ℝ) ^ 2) *
        ((Y x : ℝ) / (x : ℝ) * ((Real.log (Y x : ℝ) / Real.log (x : ℝ))⁻¹) ^ 2))
      Filter.atTop (nhds (C * (1 / 84 * ((1 : ℝ)⁻¹) ^ 2))) :=
    (hK.comp hYtop).mul (hratio.mul ((hlogY.inv₀ one_ne_zero).pow 2))
  have e : C * (1 / 84 * ((1 : ℝ)⁻¹) ^ 2) = C / 84 := by
    rw [inv_one, one_pow, mul_one]
    ring
  rw [e] at hmain
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 200] with x hx
  rw [hNK]
  have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hY2 : 2 ≤ Y x := by
    rw [hY]
    omega
  have hY0 : (0 : ℝ) < (Y x : ℝ) := by exact_mod_cast (by omega : 0 < Y x)
  have hlx : Real.log (x : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < x))).ne'
  have hlY : Real.log (Y x : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < Y x))).ne'
  field_simp
