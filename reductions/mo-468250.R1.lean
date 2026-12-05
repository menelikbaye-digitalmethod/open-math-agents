import OMAStatements.S_mo_468250
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-≤2 discriminant resolution and large-height (Mahler) vs small-height split of MO 468250

We reduce `OMA.S_mo_468250.main` ("does there exist `C > 0` such that every irreducible
integer polynomial `p` of degree `≤ d` and height `≤ H` has root separation
`‖z - w‖ > (2 * H) ^ (-(C * d))`?") to two complementary hypotheses `H1` and `H2`:

- **`H1` (Provable classical Mahler 1964 root-separation bound):**
  For `3 ≤ d`, `0 < H`, `p.natDegree = d`, `(∀ i, (p.coeff i).natAbs ≤ H)`, and
  `Irreducible (p.map (Int.castRingHom ℚ))`, any distinct complex roots `z ≠ w` satisfy
  `Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(2 * (d : ℝ))) < ‖z - w‖`
  (strictly weaker than Mahler's 1964 bound `√3 * (d + 1)^(-(2*d + 1)/2) * H^(-(d - 1))`).
- **`H2` (Open small-height / high-degree core, `H < d`):**
  There exists `C > 0` such that for `3 ≤ d`, `0 < H`, `H < d`, `p.natDegree = d`,
  height `≤ H`, and `Irreducible (p.map (Int.castRingHom ℚ))`, any distinct complex
  roots `z ≠ w` satisfy `Real.rpow (2 * (H : ℝ)) (-(C * (d : ℝ))) < ‖z - w‖`.

Unconditionally proved here:
1. **Degree 0 and 1 elimination** (`not_two_roots_of_natDegree_le_one`):
   any nonzero integer polynomial of `natDegree ≤ 1` has at most one complex root.
2. **Exact quadratic root separation (`d = 2`)** (`quadratic_root_sep`):
   for any `p : Polynomial ℤ` with `p.natDegree = 2`, height `≤ H` (`0 < H`), and
   distinct complex roots `z ≠ w`, `(p.coeff 2 : ℂ) ^ 2 * (z - w) ^ 2 = (Δ : ℂ)` with
   nonzero integer discriminant `Δ = b^2 - 4*a*c`, forcing `1 / H ≤ ‖z - w‖` and hence
   `Real.rpow (2 * (H : ℝ)) (-(C * 2)) < ‖z - w‖` for every `C ≥ 1`.
3. **Exact-degree reduction** (`rpow_mono_degree`):
   for `0 < H`, `0 < C`, and `d' ≤ d`, `(2 * H) ^ (-(C * d)) ≤ (2 * H) ^ (-(C * d'))`.
4. **Large-height absorption of Mahler's bound (`d ≤ H`)** (`mahler_absorbs_large_height`):
   for `3 ≤ d`, `d ≤ H`, and `4 ≤ C`,
   `Real.rpow (2 * (H : ℝ)) (-(C * (d : ℝ))) ≤ Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(2 * (d : ℝ)))`,
   showing that Mahler's 1964 bound completely settles the entire regime `d ≤ H`.
-/

namespace OMA.R_mo_468250_R1

open Polynomial

/-! ### Part 1: Degree ≤ 1 elimination and exact quadratic root separation (`d = 2`) -/

lemma eval₂_eq_sum_range_succ (p : Polynomial ℤ) (z : ℂ) {d : ℕ} (hd : p.natDegree ≤ d) :
    p.eval₂ (Int.castRingHom ℂ) z =
      ∑ i ∈ Finset.range (d + 1), ((p.coeff i : ℤ) : ℂ) * z ^ i := by
  rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℂ) (lt_of_le_of_lt hd (Nat.lt_succ_self d))]
  rfl

lemma not_two_roots_of_natDegree_le_one {p : Polynomial ℤ} (hp0 : p ≠ 0)
    (hdeg : p.natDegree ≤ 1) {z w : ℂ} (hzw : z ≠ w)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0)
    (hw : p.eval₂ (Int.castRingHom ℂ) w = 0) : False := by
  have hz' := eval₂_eq_sum_range_succ p z hdeg
  have hw' := eval₂_eq_sum_range_succ p w hdeg
  rw [hz] at hz'
  rw [hw] at hw'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one] at hz' hw'
  have hdiff : ((p.coeff 1 : ℤ) : ℂ) * (z - w) = 0 := by linear_combination hw' - hz'
  have hc1 : p.coeff 1 = 0 := by
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact Int.cast_eq_zero.mp h1
    · exact absurd (sub_eq_zero.mp h2) hzw
  have hc0 : p.coeff 0 = 0 := by
    rw [hc1] at hz'
    simp only [Int.cast_zero, zero_mul, add_zero] at hz'
    exact Int.cast_eq_zero.mp hz'.symm
  apply hp0
  ext i
  by_cases hi0 : i = 0
  · subst hi0; simpa using hc0
  · by_cases hi1 : i = 1
    · subst hi1; simpa using hc1
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma quadratic_root_sep {H : ℕ} {p : Polynomial ℤ} (hH : 0 < H)
    (hdeg : p.natDegree = 2) (hht : ∀ i : ℕ, (p.coeff i).natAbs ≤ H)
    {z w : ℂ} (hzw : z ≠ w)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0)
    (hw : p.eval₂ (Int.castRingHom ℂ) w = 0) :
    1 / (H : ℝ) ≤ ‖z - w‖ := by
  set a : ℤ := p.coeff 2
  set b : ℤ := p.coeff 1
  set c : ℤ := p.coeff 0
  have ha0 : a ≠ 0 := by
    have hlc : p.leadingCoeff ≠ 0 := by
      intro h
      have hp0 : p = 0 := Polynomial.leadingCoeff_eq_zero.mp h
      rw [hp0, Polynomial.natDegree_zero] at hdeg
      omega
    simpa [a, Polynomial.leadingCoeff, hdeg] using hlc
  have hz' := eval₂_eq_sum_range_succ p z (le_of_eq hdeg)
  have hw' := eval₂_eq_sum_range_succ p w (le_of_eq hdeg)
  rw [hz] at hz'
  rw [hw] at hw'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one] at hz' hw'
  have hsum_zero : ((a : ℂ) * (z + w) + (b : ℂ)) * (z - w) = 0 := by
    linear_combination hw' - hz'
  have hvieta : (a : ℂ) * (z + w) + (b : ℂ) = 0 :=
    (mul_eq_zero.mp hsum_zero).resolve_right (sub_ne_zero.mpr hzw)
  have hdisc : (a : ℂ) ^ 2 * (z - w) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    push_cast
    linear_combination -((a : ℂ) * (z - w) + 2 * (a : ℂ) * z + (b : ℂ)) * hvieta -
      4 * (a : ℂ) * hz'
  have hdisc_ne : (b ^ 2 - 4 * a * c : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hdisc
    rcases mul_eq_zero.mp hdisc with ha_sq | hzw_sq
    · exact ha0 (Int.cast_eq_zero.mp (eq_zero_of_pow_eq_zero ha_sq))
    · exact hzw (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzw_sq))
  have hnorm_disc : (1 : ℝ) ≤ ‖((b ^ 2 - 4 * a * c : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have h1 : (1 : ℤ) ≤ |b ^ 2 - 4 * a * c| := Int.one_le_abs hdisc_ne
    exact_mod_cast h1
  have hnorm_eq : ‖(a : ℂ)‖ ^ 2 * ‖z - w‖ ^ 2 = ‖((b ^ 2 - 4 * a * c : ℤ) : ℂ)‖ := by
    rw [← norm_pow, ← norm_pow, ← norm_mul, hdisc]
  have ha_le : ‖(a : ℂ)‖ ≤ (H : ℝ) := by
    rw [Complex.norm_intCast]
    have hnat : (a.natAbs : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr (hht 2)
    simpa [Int.cast_abs] using hnat
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hprod_ge : (1 : ℝ) ≤ (H : ℝ) ^ 2 * ‖z - w‖ ^ 2 := by
    have h1 : ‖(a : ℂ)‖ ^ 2 ≤ (H : ℝ) ^ 2 := by
      have ha_nn : 0 ≤ ‖(a : ℂ)‖ := norm_nonneg _
      nlinarith
    have h2 : ‖(a : ℂ)‖ ^ 2 * ‖z - w‖ ^ 2 ≤ (H : ℝ) ^ 2 * ‖z - w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    linarith
  have hmul_ge : (1 : ℝ) ≤ (H : ℝ) * ‖z - w‖ := by
    have hnn : 0 ≤ (H : ℝ) * ‖z - w‖ := mul_nonneg (le_of_lt hHpos) (norm_nonneg _)
    nlinarith
  rw [div_le_iff₀ hHpos]
  linarith

/-! ### Part 2: `rpow` monotonicity and Mahler absorption in the large-height regime -/

lemma rpow_mono_degree {H d' d : ℕ} {C : ℝ} (hH : 0 < H) (hC : 0 < C) (hd : d' ≤ d) :
    Real.rpow (2 * (H : ℝ)) (-(C * (d : ℝ))) ≤
      Real.rpow (2 * (H : ℝ)) (-(C * (d' : ℝ))) := by
  have hbase : (1 : ℝ) ≤ 2 * (H : ℝ) := by
    have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have hexp : -(C * (d : ℝ)) ≤ -(C * (d' : ℝ)) := by
    have hdR : (d' : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    nlinarith
  exact Real.rpow_le_rpow_of_exponent_le hbase hexp

lemma quadratic_rpow_lt {H : ℕ} {C : ℝ} (hH : 0 < H) (hC : 1 ≤ C) :
    Real.rpow (2 * (H : ℝ)) (-(C * (2 : ℕ))) < 1 / (H : ℝ) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hbase : (1 : ℝ) ≤ 2 * (H : ℝ) := by linarith
  have hexp : -(C * (2 : ℕ)) ≤ (-2 : ℝ) := by
    simp only [Nat.cast_ofNat]
    linarith
  have h1 : Real.rpow (2 * (H : ℝ)) (-(C * (2 : ℕ))) ≤ Real.rpow (2 * (H : ℝ)) (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  have h2 : Real.rpow (2 * (H : ℝ)) (-2 : ℝ) = 1 / (4 * (H : ℝ) ^ 2) := by
    change (2 * (H : ℝ)) ^ (-2 : ℝ) = 1 / (4 * (H : ℝ) ^ 2)
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
      Real.rpow_natCast, one_div]
    congr 1
    ring
  have h3 : 1 / (4 * (H : ℝ) ^ 2) < 1 / (H : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hHpos]
    nlinarith
  exact lt_of_le_of_lt h1 (h2.symm ▸ h3)

lemma mahler_absorbs_large_height {d H : ℕ} {C : ℝ} (hd3 : 3 ≤ d) (hdH : d ≤ H) (hC : 4 ≤ C) :
    Real.rpow (2 * (H : ℝ)) (-(C * (d : ℝ))) ≤
      Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(2 * (d : ℝ))) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hbase : (1 : ℝ) ≤ 2 * (H : ℝ) := by
    have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hstep1 : Real.rpow (2 * (H : ℝ)) (-(C * (d : ℝ))) ≤
      Real.rpow (2 * (H : ℝ)) (-(4 * (d : ℝ))) := by
    apply Real.rpow_le_rpow_of_exponent_le hbase
    nlinarith
  have hstep2 : Real.rpow (2 * (H : ℝ)) (-(4 * (d : ℝ))) =
      Real.rpow ((2 * (H : ℝ)) ^ 2) (-(2 * (d : ℝ))) := by
    change (2 * (H : ℝ)) ^ (-(4 * (d : ℝ))) = ((2 * (H : ℝ)) ^ 2) ^ (-(2 * (d : ℝ)))
    rw [← Real.rpow_natCast (2 * (H : ℝ)) 2, ← Real.rpow_mul (by linarith)]
    congr 1
    simp only [Nat.cast_ofNat]
    ring
  have hbase_le : (d + 1 : ℝ) * (H : ℝ) ≤ (2 * (H : ℝ)) ^ 2 := by
    have hdH_R : (d : ℝ) ≤ (H : ℝ) := Nat.cast_le.mpr hdH
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    nlinarith
  have hstep3 : Real.rpow ((2 * (H : ℝ)) ^ 2) (-(2 * (d : ℝ))) ≤
      Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(2 * (d : ℝ))) := by
    change ((2 * (H : ℝ)) ^ 2) ^ (-(2 * (d : ℝ))) ≤ ((d + 1 : ℝ) * (H : ℝ)) ^ (-(2 * (d : ℝ)))
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    have hpos_lhs : (0 : ℝ) < ((d + 1 : ℝ) * (H : ℝ)) ^ (2 * (d : ℝ)) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hpow_le : ((d + 1 : ℝ) * (H : ℝ)) ^ (2 * (d : ℝ)) ≤
        ((2 * (H : ℝ)) ^ 2) ^ (2 * (d : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hbase_le (by linarith)
    exact inv_anti₀ hpos_lhs hpow_le
  exact le_trans hstep1 (hstep2.symm ▸ hstep3)

/-! ### Part 3: Residual hypotheses `H1`, `H2` and main reduction theorem -/

/-- Residual Hypothesis 1 (provable classical Mahler 1964 root-separation bound):
for `3 ≤ d`, `0 < H`, exact degree `p.natDegree = d`, height `≤ H`, and `p` irreducible
over `ℚ`, any two distinct complex roots `z ≠ w` satisfy
`((d + 1) * H) ^ (-(2 * d)) < ‖z - w‖`. -/
def H1 : Prop :=
  ∀ (d H : ℕ) (p : Polynomial ℤ), 3 ≤ d → 0 < H →
    p.natDegree = d → (∀ i : ℕ, (p.coeff i).natAbs ≤ H) →
    Irreducible (p.map (Int.castRingHom ℚ)) →
    ∀ z w : ℂ, z ≠ w →
      p.eval₂ (Int.castRingHom ℂ) z = 0 →
      p.eval₂ (Int.castRingHom ℂ) w = 0 →
      Real.rpow ((d + 1 : ℝ) * (H : ℝ)) (-(2 * (d : ℝ))) < ‖z - w‖

/-- Residual Hypothesis 2 (open small-height / high-degree core, `H < d`):
there exists `C > 0` such that for `3 ≤ d`, `0 < H < d`, exact degree `p.natDegree = d`,
height `≤ H`, and `p` irreducible over `ℚ`, any two distinct complex roots `z ≠ w`
satisfy `(2 * H) ^ (-(C * d)) < ‖z - w‖`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d H : ℕ) (p : Polynomial ℤ), 3 ≤ d → 0 < H → H < d →
      p.natDegree = d → (∀ i : ℕ, (p.coeff i).natAbs ≤ H) →
      Irreducible (p.map (Int.castRingHom ℚ)) →
      ∀ z w : ℂ, z ≠ w →
        p.eval₂ (Int.castRingHom ℂ) z = 0 →
        p.eval₂ (Int.castRingHom ℂ) w = 0 →
        Real.rpow (2 * (H : ℝ)) (-(C * (d : ℝ))) < ‖z - w‖

/-- Reduction of `OMA.S_mo_468250.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_468250.main := by
  intro hH1 ⟨C₂, hC₂pos, hH2⟩
  let C : ℝ := max 4 C₂
  have hC4 : 4 ≤ C := le_max_left 4 C₂
  have hCC₂ : C₂ ≤ C := le_max_right 4 C₂
  have hCpos : 0 < C := by linarith
  refine ⟨C, hCpos, ?_⟩
  intro d H p hH hdeg hht hirr z w hzw hz hw
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hirr
    exact hirr.ne_zero rfl
  set d' := p.natDegree
  have hd'le : d' ≤ d := hdeg
  have hmono := rpow_mono_degree hH hCpos hd'le
  by_cases hd1 : d' ≤ 1
  · exact False.elim (not_two_roots_of_natDegree_le_one hp0 hd1 hzw hz hw)
  · by_cases hd2 : d' = 2
    · have hsep := quadratic_root_sep hH hd2 hht hzw hz hw
      have hlt := quadratic_rpow_lt hH (by linarith : 1 ≤ C)
      rw [← hd2] at hlt
      exact lt_of_le_of_lt hmono (lt_of_lt_of_le hlt hsep)
    · have hd3 : 3 ≤ d' := by omega
      by_cases hHd : H < d'
      · have hsep := hH2 d' H p hd3 hH hHd rfl hht hirr z w hzw hz hw
        have hC_le : Real.rpow (2 * (H : ℝ)) (-(C * (d' : ℝ))) ≤
            Real.rpow (2 * (H : ℝ)) (-(C₂ * (d' : ℝ))) := by
          apply Real.rpow_le_rpow_of_exponent_le
          · have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
            linarith
          · have : (0 : ℝ) ≤ (d' : ℝ) := Nat.cast_nonneg d'
            nlinarith
        exact lt_of_le_of_lt (le_trans hmono hC_le) hsep
      · have hd'H : d' ≤ H := by omega
        have hsep := hH1 d' H p hd3 hH rfl hht hirr z w hzw hz hw
        have habs := mahler_absorbs_large_height hd3 hd'H hC4
        exact lt_of_le_of_lt (le_trans hmono habs) hsep

end OMA.R_mo_468250_R1
