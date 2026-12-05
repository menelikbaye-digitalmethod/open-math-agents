import OMAReductions.R_CongruentNumber_Tunnell_odd_R1
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Reduction `R2` of `CongruentNumber.Tunnell_odd.R1.H3`

Splits Tunnell's weight-3/2 central-value formula for odd squarefree `n` into:
1. `H1`: **Modularity of `E_n`** via a weight-2 cusp form `f : CuspForm (Gamma0 N) 2` whose
   `q`-expansion coefficients match `(E_n).LFunction` for `m ≥ 1`.
2. `H2`: **Odd completed functional equation** (`Λ(2 - s) = -Λ(s)` on `0 < Re s < 2`) when
   `n ≡ 5, 7 (mod 8)`.
3. `H3`: **Waldspurger / Tunnell zero equivalence** (`L 1 = 0 ↔ 2 * |A n| = |B n|`) when
   `n ≡ 1, 3 (mod 8)`.

Unconditionally proved inside this file:
- `A_empty_of_mod_eight_five_or_seven` and `B_empty_of_mod_eight_five_or_seven`: both quadratic
  form representation sets vanish when `n ≡ 5, 7 (mod 8)`.
- `cuspForm_differentiable_and_LSeries`: constructs the entire continuation `L := ModularForm.L`
  and matches `WeierstrassCurve.LSeries` on `{Re s > 2}` from `H1` using
  `CuspForm.differentiable_L` and `CuspForm.hasSum_L`.
- `central_zero_of_odd_feq`: deduces `L 1 = 0` from odd symmetry on `{0 < Re s < 2}` in `H2`.
-/

-- Reduction CongruentNumber.Tunnell_odd.R1.H3.R2 of step CongruentNumber.Tunnell_odd.R1.H3
-- Credit: @tanaeem-moosa

namespace OMA.R_CongruentNumber_Tunnell_odd_R1_H3_R2

open CongruentNumber

/-- **Modularity of `E_n` via weight-2 cusp forms**:
for every odd squarefree `n`, there exist a level `N ≠ 0` and a cusp form
`f : CuspForm (CongruenceSubgroup.Gamma0 N) 2` whose `q`-expansion coefficients match the
L-function coefficients of `E_n : y² = x³ - n² x` for `1 ≤ m`. -/
def H1 : Prop :=
  ∀ (n : ℕ), Squarefree n → Odd n →
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2),
      ∀ m : ℕ, 1 ≤ m →
        (UpperHalfPlane.qExpansion 1 f).coeff m =
          (((⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction m : ℤ) : ℂ)

/-- **Odd completed functional equation for `n ≡ 5, 7 (mod 8)`**:
the completed L-function `Λ(s) = N^(s/2) * (2π)^(-s) * Γ(s) * L(s)` satisfies `Λ(2 - s) = -Λ(s)`
on the critical strip `{0 < Re s < 2}`. -/
def H2 : Prop :=
  ∀ (n : ℕ), Squarefree n → Odd n → (n % 8 = 5 ∨ n % 8 = 7) →
    ∀ L : ℂ → ℂ, Differentiable ℂ L →
      (∀ s : ℂ, 2 < s.re → L s = (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LSeries s) →
      ∃ N : ℕ, 0 < N ∧
        ∀ s : ℂ, 0 < s.re → s.re < 2 →
          let Λ : ℂ → ℂ := fun z =>
            (N : ℂ) ^ (z / 2) * (2 * Real.pi : ℂ) ^ (-z) * Complex.Gamma z * L z
          Λ (2 - s) = -Λ s

/-- **Shimura–Waldspurger / Tunnell central-zero criterion for `n ≡ 1, 3 (mod 8)`**:
for any odd squarefree `n ≡ 1, 3 (mod 8)`, any entire continuation `L` of `E_n.LSeries` satisfies
`L 1 = 0 ↔ 2 * |A n| = |B n|`. -/
def H3 : Prop :=
  ∀ (n : ℕ), Squarefree n → Odd n → (n % 8 = 1 ∨ n % 8 = 3) →
    ∀ L : ℂ → ℂ, Differentiable ℂ L →
      (∀ s : ℂ, 2 < s.re → L s = (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LSeries s) →
      (L 1 = 0 ↔ 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard)

lemma quadratic_mod_eight_ne (c x y z : ℤ) (hc : 8 ∣ c) :
    (2 * x ^ 2 + y ^ 2 + c * z ^ 2) % 8 ≠ 5 ∧
      (2 * x ^ 2 + y ^ 2 + c * z ^ 2) % 8 ≠ 7 := by
  rcases hc with ⟨k, rfl⟩
  let qx := x / 2
  let rx := x % 2
  let qy := y / 4
  let ry := y % 4
  have hx : x = 2 * qx + rx := by dsimp [qx, rx]; omega
  have hy : y = 4 * qy + ry := by dsimp [qy, ry]; omega
  have hrx : 0 ≤ rx ∧ rx < 2 := by dsimp [rx]; omega
  have hry : 0 ≤ ry ∧ ry < 4 := by dsimp [ry]; omega
  have hid : 2 * x ^ 2 + y ^ 2 + (8 * k) * z ^ 2 =
      8 * (qx * (qx + rx) + 2 * qy ^ 2 + qy * ry + k * z ^ 2) + (2 * rx ^ 2 + ry ^ 2) := by
    rw [hx, hy]
    ring
  rw [hid]
  rcases hrx with ⟨hrx0, hrx2⟩
  rcases hry with ⟨hry0, hry4⟩
  interval_cases rx <;> interval_cases ry <;> omega

lemma A_empty_of_mod_eight_five_or_seven {n : ℕ} (hn : n % 8 = 5 ∨ n % 8 = 7) :
    CongruentNumber.A n = ∅ := by
  ext ⟨x, y, z⟩
  simp only [CongruentNumber.A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have hne := quadratic_mod_eight_ne 32 x y z ⟨4, by norm_num⟩
  have hnZ : (n : ℤ) % 8 = 5 ∨ (n : ℤ) % 8 = 7 := by omega
  rw [h] at hnZ
  rcases hnZ with h5 | h7
  · exact hne.1 h5
  · exact hne.2 h7

lemma B_empty_of_mod_eight_five_or_seven {n : ℕ} (hn : n % 8 = 5 ∨ n % 8 = 7) :
    CongruentNumber.B n = ∅ := by
  ext ⟨x, y, z⟩
  simp only [CongruentNumber.B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have hne := quadratic_mod_eight_ne 8 x y z ⟨1, by norm_num⟩
  have hnZ : (n : ℤ) % 8 = 5 ∨ (n : ℤ) % 8 = 7 := by omega
  rw [h] at hnZ
  rcases hnZ with h5 | h7
  · exact hne.1 h5
  · exact hne.2 h7

lemma cuspForm_differentiable_and_LSeries {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (W : WeierstrassCurve ℚ)
    (hcoeff : ∀ m : ℕ, 1 ≤ m → (UpperHalfPlane.qExpansion 1 f).coeff m = (W.LFunction m : ℂ)) :
    let L : ℂ → ℂ := ModularForm.L (by decide : (0 : ℤ) < 2) f
    Differentiable ℂ L ∧ ∀ s : ℂ, 2 < s.re → L s = W.LSeries s := by
  have hk : (0 : ℤ) < 2 := by decide
  refine ⟨CuspForm.differentiable_L hk f, ?_⟩
  intro s hs
  have hs' : ((2 : ℤ) : ℝ) / 2 + 1 < s.re := by norm_num; exact hs
  have hsum := CuspForm.hasSum_L (hk := hk) f hs'
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 N] at hsum
  have h1 : ((1 : ℝ) : ℂ) ^ (-s) = 1 := by
    rw [Complex.ofReal_one, Complex.one_cpow]
  rw [h1, one_mul] at hsum
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    norm_num at hs
  have htsum : (∑' m : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff m / (m : ℂ) ^ s) =
      ModularForm.L hk f s := hsum.tsum_eq
  rw [← htsum]
  change (∑' m : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff m / (m : ℂ) ^ s) =
    ∑' m : ℕ, LSeries.term ((↑) ∘ W.LFunction) s m
  refine tsum_congr fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [LSeries.term_def, Complex.zero_cpow hs_ne]
  · rw [LSeries.term_def, if_neg hm.ne', hcoeff m hm]
    rfl

lemma central_zero_of_odd_feq {N : ℕ} (hN : 0 < N) (L : ℂ → ℂ)
    (hfeq : ∀ s : ℂ, 0 < s.re → s.re < 2 →
      let Λ : ℂ → ℂ := fun z =>
        (N : ℂ) ^ (z / 2) * (2 * Real.pi : ℂ) ^ (-z) * Complex.Gamma z * L z
      Λ (2 - s) = -Λ s) :
    L 1 = 0 := by
  have h1 := hfeq 1 (by norm_num) (by norm_num)
  have h21 : (2 : ℂ) - 1 = 1 := by norm_num
  rw [h21] at h1
  set C : ℂ := (N : ℂ) ^ ((1 : ℂ) / 2) * (2 * Real.pi : ℂ) ^ (-(1 : ℂ)) * Complex.Gamma 1
  have hΛ0 : C * L 1 = 0 := by
    change C * L 1 = -(C * L 1) at h1
    have : 2 * (C * L 1) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hpow1 : (N : ℂ) ^ ((1 : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl hN0)
  have hpi0 : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow2 : (2 * Real.pi : ℂ) ^ (-(1 : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl hpi0)
  have hG1 : Complex.Gamma 1 ≠ 0 := by simp [Complex.Gamma_one]
  have hC0 : C ≠ 0 := mul_ne_zero (mul_ne_zero hpow1 hpow2) hG1
  exact (mul_eq_zero.mp hΛ0).resolve_left hC0

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_R1.H3 := by
  intro hmod hfeq hzero n hsqf hodd
  obtain ⟨N, _, f, hcoeff⟩ := hmod n hsqf hodd
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
  obtain ⟨hdiff, hLser⟩ := cuspForm_differentiable_and_LSeries f W hcoeff
  let L : ℂ → ℂ := ModularForm.L (by decide : (0 : ℤ) < 2) f
  have hmod8 : (n % 8 = 1 ∨ n % 8 = 3) ∨ (n % 8 = 5 ∨ n % 8 = 7) := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rcases hmod8 with h13 | h57
  · have hiff := hzero n hsqf hodd h13 L hdiff hLser
    by_cases heq : 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard
    · refine ⟨L, 1, hdiff, hLser, one_ne_zero, ?_⟩
      have hL1 : L 1 = 0 := hiff.mpr heq
      have hdiff0 : (2 * (CongruentNumber.A n).ncard : ℂ) - (CongruentNumber.B n).ncard = 0 := by
        exact_mod_cast (by omega : (2 * (CongruentNumber.A n).ncard : ℤ) - (CongruentNumber.B n).ncard = 0)
      rw [hL1, hdiff0]
      ring
    · have hLne : L 1 ≠ 0 := fun h => heq (hiff.mp h)
      let D : ℂ := ((2 * (CongruentNumber.A n).ncard : ℤ) - (CongruentNumber.B n).ncard : ℤ)
      have hDZ : (2 * (CongruentNumber.A n).ncard : ℤ) - (CongruentNumber.B n).ncard ≠ 0 := by omega
      have hDne : D ≠ 0 := Int.cast_ne_zero.mpr hDZ
      have hDne' : (2 * (CongruentNumber.A n).ncard : ℂ) - (CongruentNumber.B n).ncard ≠ 0 := by
        simpa [D] using hDne
      refine ⟨L, L 1 / D ^ 2, hdiff, hLser, div_ne_zero hLne (pow_ne_zero 2 hDne), ?_⟩
      dsimp [D]
      push_cast
      field_simp [hDne']
  · obtain ⟨M, hM, hsymm⟩ := hfeq n hsqf hodd h57 L hdiff hLser
    have hL1 : L 1 = 0 := central_zero_of_odd_feq hM L hsymm
    have hA : CongruentNumber.A n = ∅ := A_empty_of_mod_eight_five_or_seven h57
    have hB : CongruentNumber.B n = ∅ := B_empty_of_mod_eight_five_or_seven h57
    refine ⟨L, 1, hdiff, hLser, one_ne_zero, ?_⟩
    simp [hL1, hA, hB]

end OMA.R_CongruentNumber_Tunnell_odd_R1_H3_R2
