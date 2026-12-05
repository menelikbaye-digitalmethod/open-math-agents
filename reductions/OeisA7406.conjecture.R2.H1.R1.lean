import OMAReductions.R_OeisA7406_conjecture_R2

-- Reduction OeisA7406.conjecture.R2.H1.R1 of step OeisA7406.conjecture.R2.H1
-- Credit: @galkatz373

/-!
# Factorial numerator bounds, mod-p reflection symmetry, and endpoint elimination for OeisA7406.R2.H1

For any prime `p > 2047` and `0 < t < p` with `p ^ 3 ∣ OeisA7406.a t`:
1. **Factorial bound & lower-tail elimination (`13 ≤ t`):** writing `H(t) = ∑_{k=1}^t 1 / k^2`
   as `num(t) / (t!)^2` with `H(t) < 2` gives `OeisA7406.a t < 2 * (t!)^2`, hence
   `p ^ 3 < 2 * (t!)^2`. Direct evaluation of `OeisA7406.a t < 2048 ^ 3` for `1 ≤ t ≤ 12`
   eliminates all `t ≤ 12`, forcing `13 ≤ t`.
2. **Exact mod-`p` reflection symmetry:** in `ZMod p`, `H(p - 1 - t) + H(t) = H(p - 1) = 0`,
   yielding `p ∣ OeisA7406.a t ↔ p ∣ OeisA7406.a (p - 1 - t)` for `0 < t < p - 1`, and forcing
   `p ∣ OeisA7406.a ((p - 1) / 2)` at the midpoint.
3. **Upper-tail elimination (`t ≤ p - 8` for `t < p - 1`):** for `1 ≤ s ≤ 6`, every prime factor
   of `OeisA7406.a s` is at most `479 < 2047`, so reflection eliminates `p - 7 ≤ t ≤ p - 2`, and
   for `(p - 1) / 2 < t ≤ p - 8` forces `p < 2 * ((p - 1 - t)!)^2`.

This splits `OeisA7406.R2.H1` into four disjoint subcases:
- `H1`: super-Wolstenholme endpoint `t = p - 1`,
- `H2`: midpoint `t = (p - 1) / 2`,
- `H3`: lower half `13 ≤ t < (p - 1) / 2` with `p ^ 3 < 2 * (t!)^2` and `p ∣ a(p - 1 - t)`,
- `H4`: upper half `(p - 1) / 2 < t ≤ p - 8` with `p < 2 * ((p - 1 - t)!)^2` and `p ∣ a(p - 1 - t)`.
-/

namespace OMA.R_OeisA7406_conjecture_R2_H1_R1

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

private theorem full_sum_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (∑ k ∈ Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2) = 0 := by
  have hrange : ∑ i ∈ range p, ((i : ZMod p)⁻¹) ^ 2 = 0 := by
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
  have hsplit : range p = insert 0 (Icc 1 (p - 1)) := by
    ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hrange
  simpa using hrange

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
  exact full_sum_zero hp

private theorem dvd_a_reflection {p : ℕ} [Fact p.Prime] (hp : 3 < p) {t : ℕ} (ht : t < p - 1) :
    p ∣ OeisA7406.a t ↔ p ∣ OeisA7406.a (p - 1 - t) := by
  rw [dvd_a_iff_sum_zero (by omega), dvd_a_iff_sum_zero (by omega)]
  have hsum := reflection_sum_add (p := p) hp (by omega : t ≤ p - 1)
  constructor
  · intro h0; rw [h0, add_zero] at hsum; exact hsum
  · intro h0; rw [h0, zero_add] at hsum; exact hsum

private theorem dvd_a_midpoint {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    p ∣ OeisA7406.a ((p - 1) / 2) := by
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
  have hzero : (∑ k ∈ Icc 1 ((p - 1) / 2), ((k : ZMod p)⁻¹) ^ 2) = 0 :=
    (mul_eq_zero.mp h2mul).resolve_left h2ne
  exact (dvd_a_iff_sum_zero (by omega)).mpr hzero

private theorem upper_tail_le {p t : ℕ} (hp : p.Prime) (hp2047 : 2047 < p)
    (ht_lt : t < p - 1) (hdvd : p ∣ OeisA7406.a t) : t ≤ p - 8 := by
  let : Fact p.Prime := ⟨hp⟩
  have href : p ∣ OeisA7406.a (p - 1 - t) := (dvd_a_reflection (by omega) ht_lt).mp hdvd
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := small_h_vals
  by_contra hgt
  set s := p - 1 - t
  have hs1 : 1 ≤ s := by omega
  have hs6 : s ≤ 6 := by omega
  interval_cases s
  · have ha : OeisA7406.a 1 = 1 := by rw [a_eq_of_h h1]; norm_num
    rw [ha] at href; have := Nat.le_of_dvd (by decide) href; omega
  · have ha : OeisA7406.a 2 = 5 := by rw [a_eq_of_h h2]; norm_num
    rw [ha] at href; have := Nat.le_of_dvd (by decide) href; omega
  · have ha : OeisA7406.a 3 = 49 := by rw [a_eq_of_h h3]; norm_num
    rw [ha] at href; have := Nat.le_of_dvd (by decide) href; omega
  · have ha : OeisA7406.a 4 = 205 := by rw [a_eq_of_h h4]; norm_num
    rw [ha] at href; have := Nat.le_of_dvd (by decide) href; omega
  · have ha : OeisA7406.a 5 = 11 * 479 := by rw [a_eq_of_h h5]; norm_num
    rw [ha] at href
    rcases hp.dvd_mul.mp href with h11 | h479
    · have := Nat.le_of_dvd (by decide) h11; omega
    · have := Nat.le_of_dvd (by decide) h479; omega
  · have ha : OeisA7406.a 6 = 7 * (13 * 59) := by rw [a_eq_of_h h6]; norm_num
    rw [ha] at href
    rcases hp.dvd_mul.mp href with h7 | h767
    · have := Nat.le_of_dvd (by decide) h7; omega
    · rcases hp.dvd_mul.mp h767 with h13 | h59
      · have := Nat.le_of_dvd (by decide) h13; omega
      · have := Nat.le_of_dvd (by decide) h59; omega

/-- Super-Wolstenholme endpoint `t = p - 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2047 < p → ¬ p ^ 3 ∣ OeisA7406.a (p - 1)

/-- Midpoint `t = (p - 1) / 2` (where `p ∣ a((p - 1) / 2)` always holds by reflection). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2047 < p → p ∣ OeisA7406.a ((p - 1) / 2) →
    ¬ p ^ 3 ∣ OeisA7406.a ((p - 1) / 2)

/-- Lower half `13 ≤ t < (p - 1) / 2`, with factorial-cube bound and reflected divisibility. -/
def H3 : Prop :=
  ∀ p t : ℕ, p.Prime → 2047 < p → 13 ≤ t → t < (p - 1) / 2 →
    p ^ 3 < 2 * t.factorial ^ 2 →
    p ∣ OeisA7406.a (p - 1 - t) →
    ¬ p ^ 3 ∣ OeisA7406.a t

/-- Upper half `(p - 1) / 2 < t ≤ p - 8`, with reflected divisibility and reflected factorial bound. -/
def H4 : Prop :=
  ∀ p t : ℕ, p.Prime → 2047 < p → (p - 1) / 2 < t → t ≤ p - 8 →
    p < 2 * (p - 1 - t).factorial ^ 2 →
    p ∣ OeisA7406.a (p - 1 - t) →
    ¬ p ^ 3 ∣ OeisA7406.a t

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA7406_conjecture_R2.H1 := by
  intro hEnd hMid hLow hHigh p hp hp2047 t ht0 htp hcube
  letI : Fact p.Prime := ⟨hp⟩
  by_cases htop : t = p - 1
  · subst htop
    exact hEnd p hp hp2047 hcube
  have ht_lt : t < p - 1 := by omega
  have hp_dvd : p ∣ OeisA7406.a t := dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) hcube
  have href : p ∣ OeisA7406.a (p - 1 - t) := (dvd_a_reflection (by omega) ht_lt).mp hp_dvd
  by_cases hmid : t = (p - 1) / 2
  · subst hmid
    exact hMid p hp hp2047 (dvd_a_midpoint (by omega)) hcube
  rcases lt_or_gt_of_ne hmid with hlt | hgt
  · have ht13 : 13 ≤ t := thirteen_le_of_cube_dvd hp2047 ht0 hcube
    have hfac : p ^ 3 < 2 * t.factorial ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (a_pos ht0) hcube) (a_lt_two_mul_fac_sq t)
    exact hLow p t hp hp2047 ht13 hlt hfac href hcube
  · have ht_hi : t ≤ p - 8 := upper_tail_le hp hp2047 ht_lt hp_dvd
    have hs_pos : 0 < p - 1 - t := by omega
    have hfac_ref : p < 2 * (p - 1 - t).factorial ^ 2 :=
      lt_of_le_of_lt (Nat.le_of_dvd (a_pos hs_pos) href) (a_lt_two_mul_fac_sq (p - 1 - t))
    exact hHigh p t hp hp2047 hgt ht_hi hfac_ref href hcube

end OMA.R_OeisA7406_conjecture_R2_H1_R1
