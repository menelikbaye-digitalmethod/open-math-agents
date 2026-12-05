import OMAReductions.R_OeisA7406_conjecture_R2

-- Reduction OeisA7406.conjecture.R2.H2.R1 of step OeisA7406.conjecture.R2.H2
-- Credit: @galkatz373

/-!
# Factorial parent bounds and p-adic block-residue splitting for OeisA7406.R2.H2

For any prime `p > 2047`, parent `t > 0` with `p ^ 2 ∣ OeisA7406.a t`, and digit `r < p`
such that `p ^ 3 ∣ OeisA7406.a (t * p + r)`:
1. **Parent lower bound (`12 ≤ t`, and `13 ≤ t` if `p ^ 3 ∣ a(t)`):** `OeisA7406.a t < 2 * (t!)^2`
   gives `p ^ 2 < 2 * (t!)^2`. Direct evaluation rules out `t ≤ 8` and `t = 10` (`a(t) < 2048^2`),
   as well as `t = 9` (`a(9) = 19 * 514639`) and `t = 11` (`a(11) = 23 * 43 * 242101`), forcing
   `12 ≤ t`.
2. **Exact `p`-adic block-residue decomposition:** writing
   `h (t * p + r) = h t / p ^ 2 + rem p (t * p + r)`, every full block of length `p` vanishes in
   `ZMod p`, so `rem p (t * p + r) ≡ ∑_{k=1}^r (k⁻¹)^2 (mod p)`.
3. **Exact dichotomy on the parent valuation:**
   - **Cube parent (`p ^ 3 ∣ OeisA7406.a t`):** `v_p(h t / p ^ 2) ≥ 1`, forcing
     `∑_{k=1}^r (k⁻¹)^2 = 0` in `ZMod p`, i.e., `r = 0 ∨ p ∣ OeisA7406.a r` (together with
     `13 ≤ t` and `p ^ 3 < 2 * (t!)^2`).
   - **Exact-square parent (`¬ p ^ 3 ∣ OeisA7406.a t`):** `v_p(h t / p ^ 2) = 0`, so the
     ultrametric valuation forces `∑_{k=1}^r (k⁻¹)^2 ≠ 0` in `ZMod p`, eliminating `r = 0`,
     `r = p - 1`, `r = (p - 1) / 2`, and every digit with `p ∣ a(r)` or `p ∣ a(p - 1 - r)`,
     and yielding the exact mod-`p` cancellation
     `((h t / (p : ℚ) ^ 2 : ℚ) : ZMod p) + ∑_{k=1}^r ((k : ZMod p)⁻¹) ^ 2 = 0`.

This splits `OeisA7406.R2.H2` into three constrained subcases:
- `H1`: cube parent (`p ^ 3 ∣ a(t)`, `13 ≤ t`, `r = 0 ∨ p ∣ a(r)`),
- `H2`: exact-square parent (`p ^ 2 ‖ a(t)`, `12 ≤ t`) with lower-half digit `1 ≤ r < (p - 1) / 2`,
- `H3`: exact-square parent (`p ^ 2 ‖ a(t)`, `12 ≤ t`) with upper-half digit `(p - 1) / 2 < r ≤ p - 2`.
-/

namespace OMA.R_OeisA7406_conjecture_R2_H2_R1

open Finset

private def h (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2

private theorem h_zero : h 0 = 0 := by simp [h]

private theorem h_succ (n : ℕ) : h (n + 1) = h n + 1 / ((n + 1 : ℕ) : ℚ) ^ 2 := by
  dsimp only [h]
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1),
    Finset.sum_insert (by simp), add_comm]

private theorem h_pos {n : ℕ} (hn : 0 < n) : 0 < h n := by
  apply Finset.sum_pos
  · intro i hi
    have : 0 < i := (mem_Icc.mp hi).1
    positivity
  · exact ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩

private theorem telescope_Icc (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 2 n, ((1 : ℚ) / ((k : ℚ) - 1) - 1 / (k : ℚ))) = 1 - 1 / (n : ℚ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 2 ≤ m + 1),
      Finset.sum_insert (by simp), ih]
    push_cast
    ring

private theorem h_lt_two (n : ℕ) : h n < 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h_zero]
  have hsplit : Icc 1 n = insert 1 (Icc 2 n) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  dsimp only [h]
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.cast_one, one_pow, div_one]
  have hle : ∑ k ∈ Icc 2 n, (1 : ℚ) / (k : ℚ) ^ 2 ≤
      ∑ k ∈ Icc 2 n, ((1 : ℚ) / ((k : ℚ) - 1) - 1 / (k : ℚ)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (mem_Icc.mp hk).1
    have hkpos : (0 : ℚ) < (k : ℚ) := by linarith
    have hksub : (0 : ℚ) < (k : ℚ) - 1 := by linarith
    have hrhs : (1 : ℚ) / ((k : ℚ) - 1) - 1 / (k : ℚ) = 1 / ((k : ℚ) * ((k : ℚ) - 1)) := by
      field_simp; ring
    rw [hrhs]
    exact one_div_le_one_div_of_le (mul_pos hkpos hksub) (by nlinarith)
  rw [telescope_Icc n hn] at hle
  have hpos : (0 : ℚ) < 1 / (n : ℚ) := by positivity
  linarith

private theorem a_pos {n : ℕ} (hn : 0 < n) : 0 < OeisA7406.a n := by
  change 0 < (h n).num.natAbs
  exact Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (h_pos hn).ne')

private theorem a_lt_two_mul_fac_sq (n : ℕ) : OeisA7406.a n < 2 * n.factorial ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  let denom (i : ℕ) : ℕ := i.factorial ^ 2
  let num : ℕ → ℕ := Nat.rec 0 (fun i last => last * (i + 1) ^ 2 + denom i)
  have denom_succ (i : ℕ) : denom (i + 1) = denom i * (i + 1) ^ 2 := by
    simp [denom, Nat.factorial_succ, mul_pow, mul_comm]
  have h_frac (i : ℕ) : h i = (Nat.cast (num i) : ℚ) / (Nat.cast (denom i) : ℚ) := by
    induction i with
    | zero => simp [num, h_zero]
    | succ i ih =>
      have hd : (Nat.cast (denom i) : ℚ) ≠ 0 := by
        dsimp only [denom]
        exact_mod_cast (pow_pos (Nat.factorial_pos i) 2).ne'
      rw [h_succ, ih, show num (i + 1) = num i * (i + 1) ^ 2 + denom i by rfl, denom_succ]
      push_cast
      field_simp
  have num_dvd : OeisA7406.a n ∣ num n := by
    have hd : (Nat.cast (denom n) : ℤ) ≠ 0 := by
      dsimp only [denom]
      exact_mod_cast (pow_pos (Nat.factorial_pos n) 2).ne'
    have eq : h n = Rat.divInt (Nat.cast (num n) : ℤ) (Nat.cast (denom n) : ℤ) := by
      rw [h_frac, Rat.divInt_eq_div]; push_cast; rfl
    have hv := Rat.num_dvd (Nat.cast (num n) : ℤ) hd
    rw [← eq] at hv
    change (h n).num.natAbs ∣ num n
    simpa using Int.natAbs_dvd_natAbs.mpr hv
  have hnum_pos : 0 < num n := by
    have hpos := h_pos hn
    rw [h_frac] at hpos
    have hd : (0 : ℚ) < (Nat.cast (denom n) : ℚ) := by
      dsimp only [denom]
      exact_mod_cast pow_pos (Nat.factorial_pos n) 2
    have hq : (0 : ℚ) < (Nat.cast (num n) : ℚ) := by
      by_contra hle; push Not at hle
      have : (Nat.cast (num n) : ℚ) / (Nat.cast (denom n) : ℚ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle hd.le
      linarith
    exact_mod_cast hq
  have hnum_lt : num n < 2 * denom n := by
    have hlt := h_lt_two n
    rw [h_frac] at hlt
    have hd : (0 : ℚ) < (Nat.cast (denom n) : ℚ) := by
      dsimp only [denom]
      exact_mod_cast pow_pos (Nat.factorial_pos n) 2
    have hq : (Nat.cast (num n) : ℚ) < 2 * (Nat.cast (denom n) : ℚ) := (div_lt_iff₀ hd).mp hlt
    exact_mod_cast hq
  exact lt_of_le_of_lt (Nat.le_of_dvd hnum_pos num_dvd) hnum_lt

private theorem a_eq_of_h {n : ℕ} {q : ℚ} (hq : h n = q) : OeisA7406.a n = q.num.natAbs := by
  change (h n).num.natAbs = q.num.natAbs
  rw [hq]

private theorem small_h_vals :
    h 1 = 1 ∧ h 2 = 5 / 4 ∧ h 3 = 49 / 36 ∧ h 4 = 205 / 144 ∧
    h 5 = 5269 / 3600 ∧ h 6 = 5369 / 3600 ∧ h 7 = 266681 / 176400 ∧
    h 8 = 1077749 / 705600 ∧ h 9 = 9778141 / 6350400 ∧ h 10 = 1968329 / 1270080 ∧
    h 11 = 239437889 / 153679680 ∧ h 12 = 240505109 / 153679680 := by
  have h1 : h 1 = 1 := by rw [h_succ 0, h_zero]; norm_num
  have h2 : h 2 = 5 / 4 := by rw [h_succ 1, h1]; norm_num
  have h3 : h 3 = 49 / 36 := by rw [h_succ 2, h2]; norm_num
  have h4 : h 4 = 205 / 144 := by rw [h_succ 3, h3]; norm_num
  have h5 : h 5 = 5269 / 3600 := by rw [h_succ 4, h4]; norm_num
  have h6 : h 6 = 5369 / 3600 := by rw [h_succ 5, h5]; norm_num
  have h7 : h 7 = 266681 / 176400 := by rw [h_succ 6, h6]; norm_num
  have h8 : h 8 = 1077749 / 705600 := by rw [h_succ 7, h7]; norm_num
  have h9 : h 9 = 9778141 / 6350400 := by rw [h_succ 8, h8]; norm_num
  have h10 : h 10 = 1968329 / 1270080 := by rw [h_succ 9, h9]; norm_num
  have h11 : h 11 = 239437889 / 153679680 := by rw [h_succ 10, h10]; norm_num
  have h12 : h 12 = 240505109 / 153679680 := by rw [h_succ 11, h11]; norm_num
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

private theorem twelve_le_of_sq_dvd {p t : ℕ} (hp : p.Prime) (hp2047 : 2047 < p)
    (ht : 0 < t) (hsq : p ^ 2 ∣ OeisA7406.a t) : 12 ≤ t := by
  by_contra hlt
  have hle : p ^ 2 ≤ OeisA7406.a t := Nat.le_of_dvd (a_pos ht) hsq
  have hp2 : 2048 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have ha_ge : 2048 ^ 2 ≤ OeisA7406.a t := le_trans hp2 hle
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩ := small_h_vals
  have ht11 : t ≤ 11 := by omega
  interval_cases t
  · rw [a_eq_of_h h1] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h2] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h3] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h4] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h5] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h6] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h7] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h8] at ha_ge; norm_num at ha_ge
  · have ha9 : OeisA7406.a 9 = 19 * 514639 := by rw [a_eq_of_h h9]; norm_num
    rw [ha9] at hsq
    have hcop : (p ^ 2).Coprime 19 :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).pow_left 2
    have hd : p ^ 2 ∣ 514639 := hcop.dvd_of_dvd_mul_left hsq
    have := Nat.le_of_dvd (by decide) hd
    omega
  · rw [a_eq_of_h h10] at ha_ge; norm_num at ha_ge
  · have ha11 : OeisA7406.a 11 = (23 * 43) * 242101 := by rw [a_eq_of_h h11]; norm_num
    rw [ha11] at hsq
    have hcop23 : p.Coprime 23 :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have hcop43 : p.Coprime 43 :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    have hcop : (p ^ 2).Coprime (23 * 43) := (hcop23.mul_right hcop43).pow_left 2
    have hd : p ^ 2 ∣ 242101 := hcop.dvd_of_dvd_mul_left hsq
    have := Nat.le_of_dvd (by decide) hd
    omega

private theorem thirteen_le_of_cube_dvd {p t : ℕ} (hp2047 : 2047 < p) (ht : 0 < t)
    (hcube : p ^ 3 ∣ OeisA7406.a t) : 13 ≤ t := by
  by_contra hlt
  have hle : p ^ 3 ≤ OeisA7406.a t := Nat.le_of_dvd (a_pos ht) hcube
  have hp3 : 2048 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have ha_ge : 2048 ^ 3 ≤ OeisA7406.a t := le_trans hp3 hle
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := small_h_vals
  have ht12 : t ≤ 12 := by omega
  interval_cases t
  · rw [a_eq_of_h h1] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h2] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h3] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h4] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h5] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h6] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h7] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h8] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h9] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h10] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h11] at ha_ge; norm_num at ha_ge
  · rw [a_eq_of_h h12] at ha_ge; norm_num at ha_ge

private def Res (p : ℕ) [Fact p.Prime] (x : ℚ) (z : ZMod p) : Prop :=
  ¬ p ∣ x.den ∧ (x : ZMod p) = z

private theorem res_add {p : ℕ} [Fact p.Prime] {x y : ℚ} {a b : ZMod p}
    (hx : Res p x a) (hy : Res p y b) : Res p (x + y) (a + b) := by
  refine ⟨fun hd => (Fact.out : p.Prime).dvd_mul.mp (hd.trans (Rat.add_den_dvd x y)) |>.elim hx.1 hy.1, ?_⟩
  rw [Rat.cast_add_of_ne_zero (by simpa [ZMod.natCast_eq_zero_iff] using hx.1)
    (by simpa [ZMod.natCast_eq_zero_iff] using hy.1), hx.2, hy.2]

private theorem res_term {p i : ℕ} [Fact p.Prime] (hi : ¬ p ∣ i) :
    Res p ((1 : ℚ) / (i : ℚ) ^ 2) (((i : ZMod p)⁻¹) ^ 2) := by
  have hip : (i : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr hi
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  have eq : (1 : ℚ) / (i : ℚ) ^ 2 = ((i ^ 2 : ℕ) : ℚ)⁻¹ := by push_cast; rw [one_div]
  rw [eq]
  refine ⟨?_, ?_⟩
  · rw [Rat.den_inv_of_ne_zero (by positivity)]
    simpa using (show ¬ p ∣ i ^ 2 from fun d => hi ((Fact.out : p.Prime).dvd_of_dvd_pow d))
  · rw [Rat.cast_inv_of_ne_zero (q := ((i ^ 2 : ℕ) : ℚ)) (by simpa [Nat.cast_pow] using pow_ne_zero 2 hip)]
    simp [inv_pow]

private def rem (p n : ℕ) : ℚ := h n - h (n / p) / (p : ℚ) ^ 2

private theorem rem_res {p : ℕ} [Fact p.Prime] (n : ℕ) :
    Res p (rem p n) (∑ i ∈ range (n + 1), ((i : ZMod p)⁻¹) ^ 2) := by
  induction n with
  | zero =>
    simp [rem, h_zero, Res, (Fact.out : p.Prime).not_dvd_one]
  | succ n ih =>
    rw [sum_range_succ]
    by_cases hd : p ∣ n + 1
    · have he : rem p (n + 1) = rem p n := by
        have hq := Nat.succ_div_of_dvd hd
        have hn : (n + 1 : ℕ) = p * (n / p + 1) := by
          rw [← hq, Nat.mul_div_cancel' hd]
        have cast : ((n + 1 : ℕ) : ℚ) = (p : ℚ) * ((n / p : ℕ) + 1 : ℚ) := by exact_mod_cast hn
        dsimp only [rem]
        rw [hq, h_succ, h_succ]
        push_cast at cast ⊢
        rw [cast, mul_pow, one_div, mul_inv_rev]
        ring
      rw [he, (ZMod.natCast_eq_zero_iff ..).mpr hd]
      simpa using ih
    · have he : rem p (n + 1) = rem p n + 1 / ((n + 1 : ℕ) : ℚ) ^ 2 := by
        dsimp only [rem]
        rw [Nat.succ_div_of_not_dvd hd, h_succ]
        ring
      rw [he]
      exact res_add ih (res_term hd)

private theorem block_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) (q : ℕ) :
    ∑ i ∈ range (q * p), ((i : ZMod p)⁻¹) ^ 2 = 0 := by
  have z : ∑ i ∈ range p, ((i : ZMod p)⁻¹) ^ 2 = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have eqf (i : Fin p) : (ZMod.finEquiv p i : ZMod p) = (i.val : ZMod p) := by
      cases p with
      | zero => omega
      | succ p => exact (Fin.cast_val_eq_self _).symm
    simp_rw [← eqf]
    calc
      _ = ∑ v : ZMod p, v⁻¹ ^ 2 := Equiv.sum_comp (ZMod.finEquiv p).toEquiv _
      _ = ∑ v : ZMod p, v ^ 2 := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun v => v ^ 2)
      _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
    simpa using z

private theorem rem_res_child {p : ℕ} [Fact p.Prime] (hp : 3 < p) (t r : ℕ) :
    Res p (rem p (t * p + r)) (∑ k ∈ Icc 1 r, ((k : ZMod p)⁻¹) ^ 2) := by
  have hr := rem_res (p := p) (t * p + r)
  have hsum : ∑ i ∈ range (t * p + r + 1), ((i : ZMod p)⁻¹) ^ 2 =
      ∑ k ∈ Icc 1 r, ((k : ZMod p)⁻¹) ^ 2 := by
    rw [Nat.add_assoc, Finset.sum_range_add, block_zero hp t, zero_add]
    have hshift : ∑ x ∈ range (r + 1), (((t * p + x : ℕ) : ZMod p)⁻¹) ^ 2 =
        ∑ x ∈ range (r + 1), ((x : ZMod p)⁻¹) ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    rw [hshift]
    have hsplit : range (r + 1) = insert 0 (Icc 1 r) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  rwa [hsum] at hr

private theorem val_num_iff {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) {e : ℕ} (he : 0 < e) :
    p ^ e ∣ x.num.natAbs ↔ (e : ℤ) ≤ padicValRat p x := by
  have hp : p.Prime := Fact.out
  have hnum : x.num.natAbs ≠ 0 := by simpa using Rat.num_ne_zero.mpr hx
  rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one hnum, padicValRat_def, padicValInt]
  by_cases hden : p ∣ x.den
  · have hu : ¬ p ∣ x.num.natAbs := fun d => hp.not_dvd_one
      ((Nat.dvd_gcd d hden).trans (by simp [x.reduced.gcd_eq_one]))
    rw [padicValNat.eq_zero_of_not_dvd hu]
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hden]
    omega

private theorem val_scale {p : ℕ} [Fact p.Prime] {t : ℕ} (ht : 0 < t) :
    padicValRat p (h t / (p : ℚ) ^ 2) = padicValRat p (h t) - 2 := by
  have hp : p.Prime := Fact.out
  have hpr : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [padicValRat.div (h_pos ht).ne' (pow_ne_zero _ hpr), padicValRat.pow,
    padicValRat.self hp.one_lt]
  norm_num

private theorem not_dvd_den_of_val_nonneg {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0)
    (hv : 0 ≤ padicValRat p x) : ¬ p ∣ x.den := by
  have hp : p.Prime := Fact.out
  intro hden
  have hu : ¬ p ∣ x.num.natAbs := fun d => hp.not_dvd_one
    ((Nat.dvd_gcd d hden).trans (by simp [x.reduced.gcd_eq_one]))
  rw [padicValRat_def, padicValInt, padicValNat.eq_zero_of_not_dvd hu] at hv
  have hpos : 0 < padicValNat p x.den :=
    Nat.pos_of_ne_zero (by
      intro h0
      have := (padicValNat.eq_zero_iff (p := p) (n := x.den)).mp h0
      rcases this with rfl | h0' | hnd
      · exact hp.ne_one rfl
      · exact x.den_nz h0'
      · exact hnd hden)
  omega

private theorem res_zero_of_val_pos {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0)
    (hv : 0 < padicValRat p x) : Res p x 0 := by
  have hnd := not_dvd_den_of_val_nonneg hx (le_of_lt hv)
  have hV : p ^ 1 ∣ x.num.natAbs := (val_num_iff hx (by decide : 0 < 1)).mpr (by omega)
  have hnum_dvd : (p : ℤ) ∣ x.num := Int.natCast_dvd.mpr (by simpa using hV)
  refine ⟨hnd, ?_⟩
  rw [Rat.cast_def, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hnum_dvd, zero_div]

private theorem positive_of_res_zero {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0)
    (hz : Res p x 0) : 0 < padicValRat p x := by
  have hd : (x.den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr hz.1
  have hn := hz.2
  rw [Rat.cast_def, div_eq_zero_iff] at hn
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (hn.resolve_right hd)
  have hV : p ^ 1 ∣ x.num.natAbs := by simpa [← Int.natCast_dvd] using hv
  have := (val_num_iff hx (by decide : 0 < 1)).mp hV
  omega

private theorem h_res {p : ℕ} [Fact p.Prime] {t : ℕ} (ht : t < p) :
    Res p (h t) (∑ k ∈ Icc 1 t, ((k : ZMod p)⁻¹) ^ 2) := by
  induction t with
  | zero =>
    simp [h_zero, Res, (Fact.out : p.Prime).not_dvd_one]
  | succ t ih =>
    rw [h_succ, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ t + 1),
      Finset.sum_insert (by simp), add_comm (h t)]
    have hnot : ¬ p ∣ t + 1 := Nat.not_dvd_of_pos_of_lt (by omega) ht
    exact res_add (res_term hnot) (ih (by omega))

private theorem dvd_a_iff_sum_zero {p : ℕ} [Fact p.Prime] {t : ℕ} (ht : t < p) :
    p ∣ OeisA7406.a t ↔ (∑ k ∈ Icc 1 t, ((k : ZMod p)⁻¹) ^ 2) = 0 := by
  have hr := h_res (p := p) ht
  have hden_ne : ((h t).den : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr hr.1
  have hcast : ((h t).num : ZMod p) / ((h t).den : ZMod p) =
      ∑ k ∈ Icc 1 t, ((k : ZMod p)⁻¹) ^ 2 := by
    rw [← Rat.cast_def, hr.2]
  rw [← hcast, div_eq_zero_iff, or_iff_left hden_ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  change p ∣ (h t).num.natAbs ↔ (p : ℤ) ∣ (h t).num
  exact Int.natCast_dvd.symm

private theorem reflection_sum_add {p : ℕ} [Fact p.Prime] (hp : 3 < p) {t : ℕ} (ht : t ≤ p - 1) :
    (∑ k ∈ Icc 1 (p - 1 - t), ((k : ZMod p)⁻¹) ^ 2) +
      (∑ k ∈ Icc 1 t, ((k : ZMod p)⁻¹) ^ 2) = 0 := by
  have hdisj : Disjoint (Icc 1 (p - 1 - t)) (Icc (p - t) (p - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_Icc] at hx1 hx2
    omega
  have hunion : Icc 1 (p - 1) = Icc 1 (p - 1 - t) ∪ Icc (p - t) (p - 1) := by
    ext x; simp only [mem_Icc, mem_union]; omega
  have hbij : ∑ k ∈ Icc (p - t) (p - 1), ((k : ZMod p)⁻¹) ^ 2 =
      ∑ k ∈ Icc 1 t, ((k : ZMod p)⁻¹) ^ 2 := by
    refine Finset.sum_nbij' (fun k => p - k) (fun k => p - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk; simp only [mem_Icc] at hk; omega
    · intro k hk
      have hkp : k ≤ p := by simp only [mem_Icc] at hk; omega
      have hcast : ((p - k : ℕ) : ZMod p) = -((k : ℕ) : ZMod p) := by
        rw [Nat.cast_sub hkp, ZMod.natCast_self, zero_sub]
      rw [hcast, inv_neg, neg_sq]
  rw [← hbij, ← Finset.sum_union hdisj, ← hunion]
  have hfull := block_zero hp 1
  rw [one_mul] at hfull
  have hsplit : range p = insert 0 (Icc 1 (p - 1)) := by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hfull
  simpa using hfull

private theorem sum_midpoint_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (∑ k ∈ Icc 1 ((p - 1) / 2), ((k : ZMod p)⁻¹) ^ 2) = 0 := by
  have hp_odd : p % 2 = 1 := by
    have := (Fact.out : p.Prime).eq_two_or_odd
    omega
  have hhalf : p - 1 - (p - 1) / 2 = (p - 1) / 2 := by omega
  have hsum := reflection_sum_add (p := p) hp (by omega : (p - 1) / 2 ≤ p - 1)
  rw [hhalf] at hsum
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have h2mul : (2 : ZMod p) * (∑ k ∈ Icc 1 ((p - 1) / 2), ((k : ZMod p)⁻¹) ^ 2) = 0 := by
    rw [two_mul]; exact hsum
  exact (mul_eq_zero.mp h2mul).resolve_left h2ne

/-- Cube parent (`p ^ 3 ∣ OeisA7406.a t`): forces `13 ≤ t`, `p ^ 3 < 2 * (t!)^2`, and
`r = 0 ∨ p ∣ OeisA7406.a r`. -/
def H1 : Prop :=
  ∀ p t r : ℕ, p.Prime → 2047 < p → 13 ≤ t →
    p ^ 3 ∣ OeisA7406.a t →
    p ^ 3 < 2 * t.factorial ^ 2 →
    r < p →
    (r = 0 ∨ p ∣ OeisA7406.a r) →
    ¬ p ^ 3 ∣ OeisA7406.a (t * p + r)

/-- Exact-square parent (`p ^ 2 ‖ OeisA7406.a t`) with lower-half digit `1 ≤ r < (p - 1) / 2`,
satisfying `¬ p ∣ a(r)`, `¬ p ∣ a(p - 1 - r)`, and exact mod-`p` residue cancellation. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t r : ℕ), 2047 < p → 12 ≤ t →
    p ^ 2 ∣ OeisA7406.a t → ¬ p ^ 3 ∣ OeisA7406.a t →
    p ^ 2 < 2 * t.factorial ^ 2 →
    1 ≤ r → r < (p - 1) / 2 →
    ¬ p ∣ OeisA7406.a r → ¬ p ∣ OeisA7406.a (p - 1 - r) →
    (((∑ k ∈ Icc 1 t, (1 : ℚ) / (k : ℚ) ^ 2) / (p : ℚ) ^ 2 : ℚ) : ZMod p) +
      (∑ k ∈ Icc 1 r, ((k : ZMod p)⁻¹) ^ 2) = 0 →
    ¬ p ^ 3 ∣ OeisA7406.a (t * p + r)

/-- Exact-square parent (`p ^ 2 ‖ OeisA7406.a t`) with upper-half digit `(p - 1) / 2 < r ≤ p - 2`,
satisfying `¬ p ∣ a(r)`, `¬ p ∣ a(p - 1 - r)`, and exact mod-`p` residue cancellation. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t r : ℕ), 2047 < p → 12 ≤ t →
    p ^ 2 ∣ OeisA7406.a t → ¬ p ^ 3 ∣ OeisA7406.a t →
    p ^ 2 < 2 * t.factorial ^ 2 →
    (p - 1) / 2 < r → r ≤ p - 2 →
    ¬ p ∣ OeisA7406.a r → ¬ p ∣ OeisA7406.a (p - 1 - r) →
    (((∑ k ∈ Icc 1 t, (1 : ℚ) / (k : ℚ) ^ 2) / (p : ℚ) ^ 2 : ℚ) : ZMod p) +
      (∑ k ∈ Icc 1 r, ((k : ZMod p)⁻¹) ^ 2) = 0 →
    ¬ p ^ 3 ∣ OeisA7406.a (t * p + r)

theorem main : H1 → H2 → H3 → OMA.R_OeisA7406_conjecture_R2.H2 := by
  intro hCube hLow hHigh p hp hp2047 t ht0 hsq r hrp hchild
  letI : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 < p := by omega
  have hchild_pos : 0 < t * p + r := by nlinarith [hp.pos]
  have hdiv_eq : (t * p + r) / p = t := by
    rw [Nat.mul_comm t p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hrp, add_zero]
  have hdecomp : h (t * p + r) = h t / (p : ℚ) ^ 2 + rem p (t * p + r) := by
    dsimp only [rem]; rw [hdiv_eq]; ring
  have hrem_res := rem_res_child hp3 t r
  have hval_child : (3 : ℤ) ≤ padicValRat p (h (t * p + r)) :=
    (val_num_iff (h_pos hchild_pos).ne' (e := 3) (by decide)).mp hchild
  have hres_child : Res p (h (t * p + r)) 0 :=
    res_zero_of_val_pos (h_pos hchild_pos).ne' (by omega)
  by_cases ht_cube : p ^ 3 ∣ OeisA7406.a t
  · have ht13 : 13 ≤ t := thirteen_le_of_cube_dvd hp2047 ht0 ht_cube
    have hfac : p ^ 3 < 2 * t.factorial ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (a_pos ht0) ht_cube) (a_lt_two_mul_fac_sq t)
    have hval_t : (3 : ℤ) ≤ padicValRat p (h t) :=
      (val_num_iff (h_pos ht0).ne' (e := 3) (by decide)).mp ht_cube
    have hsc_ne : h t / (p : ℚ) ^ 2 ≠ 0 := by
      have hpr : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact div_ne_zero (h_pos ht0).ne' (pow_ne_zero 2 hpr)
    have hval_sc : 0 < padicValRat p (h t / (p : ℚ) ^ 2) := by
      rw [val_scale ht0]; omega
    have hres_sc : Res p (h t / (p : ℚ) ^ 2) 0 := res_zero_of_val_pos hsc_ne hval_sc
    have hres_sum := res_add hres_sc hrem_res
    rw [← hdecomp, zero_add] at hres_sum
    have hsum_zero : (∑ k ∈ Icc 1 r, ((k : ZMod p)⁻¹) ^ 2) = 0 :=
      hres_sum.2.symm.trans hres_child.2
    have hr_cond : r = 0 ∨ p ∣ OeisA7406.a r := by
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · exact Or.inr ((dvd_a_iff_sum_zero hrp).mpr hsum_zero)
    exact hCube p t r hp hp2047 ht13 ht_cube hfac hrp hr_cond hchild
  · have ht12 : 12 ≤ t := twelve_le_of_sq_dvd hp hp2047 ht0 hsq
    have hfac : p ^ 2 < 2 * t.factorial ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (a_pos ht0) hsq) (a_lt_two_mul_fac_sq t)
    have hval_t_ge : (2 : ℤ) ≤ padicValRat p (h t) :=
      (val_num_iff (h_pos ht0).ne' (e := 2) (by decide)).mp hsq
    have hval_t_lt : ¬ (3 : ℤ) ≤ padicValRat p (h t) :=
      (val_num_iff (h_pos ht0).ne' (e := 3) (by decide)).not.mp ht_cube
    have hval_sc : padicValRat p (h t / (p : ℚ) ^ 2) = 0 := by
      rw [val_scale ht0]; omega
    have hsc_ne : h t / (p : ℚ) ^ 2 ≠ 0 := by
      have hpr : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact div_ne_zero (h_pos ht0).ne' (pow_ne_zero 2 hpr)
    have hres_sc : Res p (h t / (p : ℚ) ^ 2) (((h t / (p : ℚ) ^ 2 : ℚ) : ZMod p)) :=
      ⟨not_dvd_den_of_val_nonneg hsc_ne (by omega), rfl⟩
    have hres_sum := res_add hres_sc hrem_res
    rw [← hdecomp] at hres_sum
    have hcancel : ((h t / (p : ℚ) ^ 2 : ℚ) : ZMod p) +
        (∑ k ∈ Icc 1 r, ((k : ZMod p)⁻¹) ^ 2) = 0 :=
      hres_sum.2.symm.trans hres_child.2
    have hsum_ne : (∑ k ∈ Icc 1 r, ((k : ZMod p)⁻¹) ^ 2) ≠ 0 := by
      intro h0
      rw [h0] at hrem_res
      by_cases hrz : rem p (t * p + r) = 0
      · rw [hdecomp, hrz, add_zero, hval_sc] at hval_child
        omega
      · have hrem_pos := positive_of_res_zero hrz hrem_res
        have hval_eq := padicValRat.add_eq_of_lt (p := p) (hdecomp ▸ (h_pos hchild_pos).ne')
          hsc_ne hrz (by rw [hval_sc]; exact hrem_pos)
        rw [hdecomp, hval_eq, hval_sc] at hval_child
        omega
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      exact hsum_ne (by simp)
    have hr_ne_top : r ≠ p - 1 := by
      intro htop
      subst htop
      have hfull := block_zero hp3 1
      rw [one_mul] at hfull
      have hsplit : range p = insert 0 (Icc 1 (p - 1)) := by
        ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)] at hfull
      exact hsum_ne (by simpa using hfull)
    have hr_le : r ≤ p - 2 := by omega
    have hr_ne_mid : r ≠ (p - 1) / 2 := by
      intro hmid
      subst hmid
      exact hsum_ne (sum_midpoint_zero hp3)
    have hnd_r : ¬ p ∣ OeisA7406.a r := (dvd_a_iff_sum_zero hrp).not.mpr hsum_ne
    have hnd_ref : ¬ p ∣ OeisA7406.a (p - 1 - r) := by
      rw [dvd_a_iff_sum_zero (by omega)]
      intro h0
      have href := reflection_sum_add (p := p) hp3 (by omega : r ≤ p - 1)
      rw [h0, zero_add] at href
      exact hsum_ne href
    rcases lt_or_gt_of_ne hr_ne_mid with hlt | hgt
    · exact hLow p t r hp2047 ht12 hsq ht_cube hfac hr_pos hlt hnd_r hnd_ref hcancel hchild
    · exact hHigh p t r hp2047 ht12 hsq ht_cube hfac hgt hr_le hnd_r hnd_ref hcancel hchild

end OMA.R_OeisA7406_conjecture_R2_H2_R1
