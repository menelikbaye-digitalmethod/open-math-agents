import OMAReductions.R_itp_shannon_capacity_c7_R1

/-!
Lovasz's 1979 theorem: the Shannon capacity of an odd cycle is at most the Lovasz number of that
cycle. The witnessing matrix is the cycle circulant. Its Fourier weights are nonnegative, so the
matrix is a sum of squares, and the strong-power bound keeps only the constant mode.
-/

noncomputable section

namespace ShannonOddCycle

open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators

private abbrev len (k : ℕ) : ℕ := 2 * k + 1

private noncomputable abbrev ccos (k : ℕ) : ℝ :=
  Real.cos (Real.pi / (len k : ℝ))

private noncomputable abbrev theta (k : ℕ) : ℝ :=
  lovaszThetaOddCycle (len k)

private noncomputable def weight (k : ℕ) (r : Fin (len k)) : ℝ :=
  theta k / (len k : ℝ) *
    (1 + Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) / ccos k)

private noncomputable def entry (k : ℕ) (i j : Fin (len k)) : ℝ :=
  if i = j then theta k
  else if (cycleGraph (len k)).Adj i j then theta k / (2 * ccos k)
  else 0

private noncomputable def phi (k : ℕ) (t : Fin (len k) × Bool) (i : Fin (len k)) : ℝ :=
  Real.sqrt (weight k t.1) *
    if t.2 then Real.sin (2 * Real.pi * (t.1.val : ℝ) * (i.val : ℝ) / (len k : ℝ))
    else Real.cos (2 * Real.pi * (t.1.val : ℝ) * (i.val : ℝ) / (len k : ℝ))

private lemma len_ge_three {k : ℕ} (hk : 1 ≤ k) : 3 ≤ len k := by
  have : 3 ≤ 2 * k + 1 := by omega
  simpa [len] using this

private lemma len_ne_zero {k : ℕ} (hk : 1 ≤ k) : len k ≠ 0 := by
  have h3 := len_ge_three hk
  omega

private lemma len_pos_real {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < len k := by
  exact_mod_cast (show 0 < len k from by have := len_ge_three hk; omega)

private lemma ccos_pos {k : ℕ} (hk : 1 ≤ k) : 0 < ccos k := by
  unfold ccos
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · exact lt_trans (neg_lt_zero.mpr (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2)))
      (div_pos Real.pi_pos (len_pos_real hk))
  · rw [div_lt_div_iff₀ (len_pos_real hk) (by positivity : (0 : ℝ) < 2)]
    have h2 : (2 : ℝ) < len k := by
      have : (2 : ℕ) < len k := by have := len_ge_three hk; omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]

private lemma theta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < theta k := by
  unfold theta lovaszThetaOddCycle
  have hc : 0 < Real.cos (Real.pi / (len k : ℝ)) := by simpa [ccos] using ccos_pos hk
  exact div_pos (mul_pos (len_pos_real hk) hc) (by linarith)

private lemma not_dvd_of_pos_lt {n a : ℕ} (ha : 0 < a) (han : a < n) : ¬ n ∣ a := by
  intro h
  have := Nat.le_of_dvd ha h
  omega

private lemma sum_cos_nat (n d : ℕ) (hn : n ≠ 0) :
    ∑ r : Fin n, Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (n : ℝ)) =
      if n ∣ d then (n : ℝ) else 0 := by
  classical
  let ang : ℕ → ℝ := fun t => 2 * Real.pi * (t : ℝ) * (d : ℝ) / (n : ℝ)
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (n : ℂ))
  have hpow : ∀ t : ℕ, ζ ^ t = Complex.exp ((ang t : ℂ) * Complex.I) := by
    intro t
    rw [← Complex.exp_nat_mul]
    apply congrArg Complex.exp
    simp only [ang]
    push_cast
    ring
  have hζ1 : ζ = 1 ↔ n ∣ d := by
    simpa [ζ] using Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := d) (N := n) hn
  have hζn : ζ ^ n = 1 := by
    rw [hpow]
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have harg : (ang n : ℂ) * Complex.I = (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hr : ang n = 2 * Real.pi * (d : ℝ) := by
        simp only [ang]
        field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn]
      rw [hr]
      push_cast
      ring
    rw [harg]
    simpa using Complex.exp_nat_mul_two_pi_mul_I d
  have hsum : ∑ r : Fin n, Complex.exp ((ang r.val : ℂ) * Complex.I) =
      if n ∣ d then (n : ℂ) else 0 := by
    have hrewrite : ∑ r : Fin n, Complex.exp ((ang r.val : ℂ) * Complex.I) =
        ∑ r : Fin n, ζ ^ r.val := by
      refine sum_congr rfl fun r _ => (hpow r.val).symm
    rw [hrewrite, Fin.sum_univ_eq_sum_range]
    by_cases hd : n ∣ d
    · have h1 : ζ = 1 := hζ1.mpr hd
      rw [h1, if_pos hd]
      simp_rw [one_pow]
      rw [sum_const, card_range]
      simp [nsmul_eq_mul]
    · rw [if_neg hd, geom_sum_eq (fun h => hd (hζ1.mp h)), hζn]
      simp
  by_cases hd : n ∣ d <;>
    simpa only [hd, if_true, if_false, Complex.re_sum, Complex.exp_ofReal_mul_I_re,
      Complex.natCast_re, Complex.zero_re, ang] using congrArg Complex.re hsum

private lemma cos_scaled_natAbs (n r : ℕ) (a : ℤ) (hn : n ≠ 0) :
    Real.cos (2 * Real.pi * (r : ℝ) * (a : ℝ) / (n : ℝ)) =
      Real.cos (2 * Real.pi * (r : ℝ) * (a.natAbs : ℝ) / (n : ℝ)) := by
  obtain ha | ha := Int.natAbs_eq a
  · conv_lhs =>
      rw [ha]
      rw [Int.cast_natCast]
  · rw [ha]
    have : ((-(a.natAbs : ℤ) : ℤ) : ℝ) = -((a.natAbs : ℕ) : ℝ) := by
      simp [Int.cast_neg, Int.cast_natCast]
    rw [this]
    simpa [neg_mul, mul_neg, neg_div] using
      (Real.cos_neg (2 * Real.pi * (r : ℝ) * ((a.natAbs : ℕ) : ℝ) / (n : ℝ))).symm

private lemma cos_mul_decompose (n r d : ℕ) (hn : n ≠ 0) :
    Real.cos (2 * Real.pi * (r : ℝ) / (n : ℝ)) *
        Real.cos (2 * Real.pi * (r : ℝ) * (d : ℝ) / (n : ℝ)) =
      (Real.cos (2 * Real.pi * (r : ℝ) * ((((d : ℤ) - 1).natAbs : ℕ) : ℝ) / (n : ℝ)) +
        Real.cos (2 * Real.pi * (r : ℝ) * ((d + 1 : ℕ) : ℝ) / (n : ℝ))) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  set x : ℝ := 2 * Real.pi * (r : ℝ) / (n : ℝ)
  set y : ℝ := 2 * Real.pi * (r : ℝ) * (d : ℝ) / (n : ℝ)
  have h2 : 2 * Real.cos x * Real.cos y = Real.cos (x - y) + Real.cos (x + y) :=
    Real.two_mul_cos_mul_cos x y
  have hdiv : Real.cos x * Real.cos y = (Real.cos (x - y) + Real.cos (x + y)) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    simpa [mul_assoc, mul_left_comm, mul_comm] using h2
  have hsub : x - y = 2 * Real.pi * (r : ℝ) * ((((1 : ℤ) - d) : ℤ) : ℝ) / (n : ℝ) := by
    simp only [x, y]
    field_simp [hn0]
    push_cast
    ring
  have hadd : x + y = 2 * Real.pi * (r : ℝ) * ((d + 1 : ℕ) : ℝ) / (n : ℝ) := by
    simp only [x, y]
    field_simp [hn0]
    push_cast
    ring
  rw [hdiv, hsub, hadd]
  have hleft :
      Real.cos (2 * Real.pi * (r : ℝ) * ((((1 : ℤ) - d) : ℤ) : ℝ) / (n : ℝ)) =
        Real.cos (2 * Real.pi * (r : ℝ) * ((((d : ℤ) - 1).natAbs : ℕ) : ℝ) / (n : ℝ)) := by
    have habs : ((1 : ℤ) - d).natAbs = ((d : ℤ) - 1).natAbs := by
      rw [show ((1 : ℤ) - d) = -((d : ℤ) - 1) by ring]
      exact Int.natAbs_neg _
    simpa [habs] using cos_scaled_natAbs n r ((1 : ℤ) - d) hn
  rw [hleft]

private lemma sum_half_add {n : ℕ} (A B : Fin n → ℝ) :
    ∑ r : Fin n, (A r + B r) / 2 = ((∑ r, A r) + ∑ r, B r) / 2 := by
  rw [← sum_div, sum_add_distrib]

private lemma sum_cos_prod {k : ℕ} (hk : 1 ≤ k) (d : ℕ) (hd : d < len k) :
    ∑ r : Fin (len k),
        Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) *
          Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) =
      if d = 1 ∨ d = len k - 1 then (len k : ℝ) / 2 else 0 := by
  have hn := len_ne_zero hk
  have hn3 := len_ge_three hk
  simp_rw [cos_mul_decompose _ _ _ hn, sum_half_add]
  rw [sum_cos_nat _ _ hn, sum_cos_nat _ _ hn]
  have right : len k ∣ d + 1 ↔ d = len k - 1 := by
    constructor
    · intro h
      have := Nat.le_of_dvd (by omega : 0 < d + 1) h
      omega
    · intro h
      rw [show d + 1 = len k by omega]
  have left : len k ∣ ((d : ℤ) - 1).natAbs ↔ d = 1 := by
    by_cases h : d = 0
    · simp [h, Nat.dvd_one, show k ≠ 0 by omega]
    rw [show ((d : ℤ) - 1).natAbs = d - 1 from
      Int.natAbs_natCast_sub_natCast_of_ge (by omega : 1 ≤ d)]
    constructor
    · intro h
      by_contra! h1
      exact not_dvd_of_pos_lt (by omega) (by omega) h
    · rintro rfl
      simp
  simp only [left, right]
  by_cases h1 : d = 1
  · rw [if_pos h1, if_neg (show ¬d = len k - 1 by omega), if_pos (Or.inl h1), add_zero]
  · by_cases h2 : d = len k - 1
    · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2), zero_add]
    · simp only [if_neg h1, if_neg h2, not_or.mpr ⟨h1, h2⟩, if_false, add_zero, zero_div]

private lemma cos_complement {k : ℕ} (hk : 1 ≤ k) (r : ℕ) (hr : r ≤ len k) :
    Real.cos (2 * Real.pi * ((len k - r : ℕ) : ℝ) / (len k : ℝ)) =
      Real.cos (2 * Real.pi * (r : ℝ) / (len k : ℝ)) := by
  rw [Nat.cast_sub hr]
  have hn0 : (len k : ℝ) ≠ 0 := by exact_mod_cast len_ne_zero hk
  have heq : 2 * Real.pi * ((len k : ℝ) - r) / (len k : ℝ) =
      2 * Real.pi - 2 * Real.pi * (r : ℝ) / (len k : ℝ) := by
    field_simp [hn0]
  rw [heq, Real.cos_two_pi_sub]

private lemma cos_mode_lower {k : ℕ} (hk : 1 ≤ k) (r : Fin (len k)) (hr : r ≠ 0) :
    -ccos k ≤ Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) := by
  have hr0 : r.val ≠ 0 := by
    intro h
    exact hr (Fin.ext (by simpa using h))
  let m0 : ℕ := min r.val (len k - r.val)
  have hm_pos : 1 ≤ m0 := by
    have hrv : 1 ≤ r.val := by omega
    have hcv : 1 ≤ len k - r.val := by have := r.isLt; omega
    by_cases h : r.val ≤ len k - r.val
    · rw [show m0 = r.val from min_eq_left h]; exact hrv
    · rw [show m0 = len k - r.val from min_eq_right (le_of_not_ge h)]; exact hcv
  have hmk : m0 ≤ k := by
    by_cases h : r.val ≤ k
    · have hle : r.val ≤ len k - r.val := by
        have : len k = 2 * k + 1 := by simp [len]
        omega
      rw [show m0 = r.val from min_eq_left hle]
      exact h
    · have hc : len k - r.val ≤ k := by
        have : len k = 2 * k + 1 := by simp [len]
        omega
      exact le_trans (min_le_right _ _) hc
  have hcos : Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) =
      Real.cos (2 * Real.pi * (m0 : ℝ) / (len k : ℝ)) := by
    by_cases h : r.val ≤ len k - r.val
    · simp [show m0 = r.val from min_eq_left h]
    · rw [show m0 = len k - r.val from min_eq_right (le_of_not_ge h)]
      exact (cos_complement hk r.val r.isLt.le).symm
  rw [hcos]
  have hn0 : (0 : ℝ) < len k := len_pos_real hk
  have hnat : 2 * m0 + 1 ≤ len k := by
    have : len k = 2 * k + 1 := by simp [len]
    omega
  have hreal : (2 : ℝ) * (m0 : ℝ) + 1 ≤ (len k : ℝ) := by exact_mod_cast hnat
  have hang : 2 * Real.pi * (m0 : ℝ) / (len k : ℝ) ≤ Real.pi - Real.pi / (len k : ℝ) := by
    rw [div_le_iff₀ hn0]
    have htarget : (Real.pi - Real.pi / (len k : ℝ)) * (len k : ℝ) =
        Real.pi * ((len k : ℝ) - (1 : ℝ)) := by
      field_simp [hn0.ne']
    rw [htarget]
    nlinarith [hreal, Real.pi_pos]
  have hnonneg : 0 ≤ 2 * Real.pi * (m0 : ℝ) / (len k : ℝ) := by positivity
  have htop : Real.pi - Real.pi / (len k : ℝ) ≤ Real.pi := by
    have : 0 ≤ Real.pi / (len k : ℝ) := by positivity
    linarith
  have hdec := Real.cos_le_cos_of_nonneg_of_le_pi hnonneg htop hang
  simpa [ccos, Real.cos_pi_sub] using hdec

private lemma weight_nonneg {k : ℕ} (hk : 1 ≤ k) (r : Fin (len k)) : 0 ≤ weight k r := by
  have hθ : 0 ≤ theta k / (len k : ℝ) := le_of_lt (div_pos (theta_pos hk) (len_pos_real hk))
  by_cases hr : r = 0
  · haveI : NeZero (len k) := ⟨len_ne_zero hk⟩
    rw [hr, weight]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
    refine mul_nonneg hθ ?_
    have hdiv : (0 : ℝ) ≤ 1 / ccos k := div_nonneg zero_le_one (le_of_lt (ccos_pos hk))
    exact add_nonneg zero_le_one hdiv
  · have hcos := cos_mode_lower hk r hr
    have hc := ccos_pos hk
    have hfac : 0 ≤ 1 + Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) / ccos k := by
      have : -1 ≤ Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) / ccos k := by
        rw [le_div_iff₀ hc]
        nlinarith
      linarith
    rw [weight]
    exact mul_nonneg hθ hfac

private lemma weight_zero {k : ℕ} (hk : 1 ≤ k) : weight k 0 = 1 := by
  haveI : NeZero (len k) := ⟨len_ne_zero hk⟩
  have hc : Real.cos (Real.pi / (len k : ℝ)) ≠ 0 := by
    have h := ccos_pos hk
    simpa [ccos] using h.ne'
  have hd : 1 + Real.cos (Real.pi / (len k : ℝ)) ≠ 0 := by
    have h := ccos_pos hk
    simp only [ccos] at h
    linarith
  have hn0 : (len k : ℝ) ≠ 0 := (len_pos_real hk).ne'
  unfold weight theta ccos lovaszThetaOddCycle
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
  field_simp [hc, hd, hn0]
  ring

private lemma weight_split {k : ℕ} (hk : 1 ≤ k) (r : Fin (len k)) :
    weight k r =
      theta k / (len k : ℝ) +
        theta k / ((len k : ℝ) * ccos k) *
          Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) := by
  have hc : ccos k ≠ 0 := (ccos_pos hk).ne'
  have hn0 : (len k : ℝ) ≠ 0 := (len_pos_real hk).ne'
  unfold weight
  field_simp [hc, hn0]

private lemma dvd_iff_zero {k : ℕ} (hk : 1 ≤ k) {d : ℕ} (hd : d < len k) :
    len k ∣ d ↔ d = 0 := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · rfl
    · exact absurd h (not_dvd_of_pos_lt hpos hd)
  · rintro rfl
    exact dvd_zero _

private lemma weighted_eval {k : ℕ} (hk : 1 ≤ k) (d : ℕ) (hd : d < len k) :
    ∑ r : Fin (len k), weight k r *
        Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) =
      if d = 0 then theta k
      else if d = 1 ∨ d = len k - 1 then theta k / (2 * ccos k) else 0 := by
  have hn := len_ne_zero hk
  have hc : ccos k ≠ 0 := (ccos_pos hk).ne'
  have hn0 : (len k : ℝ) ≠ 0 := (len_pos_real hk).ne'
  have hsplit : ∀ r : Fin (len k),
      weight k r * Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) =
        theta k / (len k : ℝ) * Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) +
          theta k / ((len k : ℝ) * ccos k) *
            (Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) *
              Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ))) := by
    intro r
    rw [weight_split hk r]
    set c1 : ℝ := Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ))
    set c2 : ℝ := Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ))
    ring
  simp_rw [hsplit, sum_add_distrib]
  have h1 : ∑ r : Fin (len k), theta k / (len k : ℝ) *
        Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) =
      theta k / (len k : ℝ) * ∑ r : Fin (len k),
        Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) := by
    rw [← mul_sum]
  have h2 : ∑ r : Fin (len k), theta k / ((len k : ℝ) * ccos k) *
        (Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) *
          Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ))) =
      theta k / ((len k : ℝ) * ccos k) * ∑ r : Fin (len k),
        Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) *
          Real.cos (2 * Real.pi * (r.val : ℝ) * (d : ℝ) / (len k : ℝ)) := by
    rw [← mul_sum]
  rw [h1, h2, sum_cos_nat (len k) d hn, sum_cos_prod hk d hd]
  have hdvd := dvd_iff_zero hk hd
  by_cases h0 : d = 0
  · have hd0 : len k ∣ d := hdvd.mpr h0
    have hnot : ¬ (d = 1 ∨ d = len k - 1) := by
      have := len_ge_three hk
      simp [h0]
      omega
    simp only [if_pos hd0, if_pos h0, if_neg hnot]
    field_simp [hn0]
    ring
  · have hnd : ¬ len k ∣ d := fun h => h0 (hdvd.mp h)
    by_cases hadj : d = 1 ∨ d = len k - 1
    · simp only [if_neg hnd, if_neg h0, if_pos hadj]
      field_simp [hn0, hc]
      ring
    · simp only [if_neg hnd, if_neg h0, if_neg hadj]
      ring

private lemma sub_val_of_le' {n : ℕ} {i j : Fin n} (h : j ≤ i) :
    (i - j).val = i.val - j.val :=
  Fin.sub_val_of_le h

private lemma sub_val_of_not_le {n : ℕ} {i j : Fin n} (h : ¬ j ≤ i) :
    (i - j).val = n + i.val - j.val := by
  exact Fin.coe_sub_iff_lt.mpr (lt_of_not_ge h)

private lemma cos_mode_diff {k : ℕ} (hk : 1 ≤ k) (r i j : Fin (len k)) :
    Real.cos (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ) -
        2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ)) =
      Real.cos (2 * Real.pi * (r.val : ℝ) * ((i - j).val : ℝ) / (len k : ℝ)) := by
  have hn0 : (len k : ℝ) ≠ 0 := (len_pos_real hk).ne'
  by_cases hji : j ≤ i
  · have hcast : ((i - j).val : ℝ) = (i.val : ℝ) - (j.val : ℝ) := by
      rw [sub_val_of_le' hji, Nat.cast_sub ((Fin.le_def).mp hji)]
    rw [hcast]
    congr 1
    field_simp [hn0]
  · have hle : j.val ≤ len k + i.val := by
      have := j.isLt
      omega
    have hcast : ((i - j).val : ℝ) = (len k : ℝ) + (i.val : ℝ) - (j.val : ℝ) := by
      rw [sub_val_of_not_le hji, Nat.cast_sub hle, Nat.cast_add]
    have hang :
        2 * Real.pi * (r.val : ℝ) * ((i - j).val : ℝ) / (len k : ℝ) =
          (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ) -
            2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ)) +
            r.val * (2 * Real.pi) := by
      rw [hcast, div_eq_iff hn0]
      field_simp [hn0]
      ring
    rw [hang]
    exact (Real.cos_add_nat_mul_two_pi _ r.val).symm

private lemma val_neg_one {k : ℕ} (hk : 1 ≤ k) : ((-1 : Fin (len k)) : ℕ) = len k - 1 := by
  haveI : NeZero (len k) := ⟨len_ne_zero hk⟩
  rw [Fin.val_neg', Fin.val_one']
  have h1 : 1 % len k = 1 := Nat.mod_eq_of_lt (by have := len_ge_three hk; omega)
  rw [h1]
  exact Nat.mod_eq_of_lt (by have := len_ge_three hk; omega)

private lemma sub_val_eq_zero {n : ℕ} [NeZero n] (i j : Fin n) : (i - j).val = 0 ↔ i = j := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply Fin.ext
    simpa using h
  · rintro rfl
    simp

private lemma cycleAdj_iff {k : ℕ} (hk : 1 ≤ k) (i j : Fin (len k)) :
    (cycleGraph (len k)).Adj i j ↔ (i - j).val = 1 ∨ (i - j).val = len k - 1 := by
  haveI : NeZero (len k) := ⟨len_ne_zero hk⟩
  have hone : ((1 : Fin (len k)) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by have := len_ge_three hk; omega)
  rw [cycleGraph_adj']
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      have heq : j - i = 1 := Fin.ext (by rw [h, hone])
      have hsub : i - j = -1 := by
        have hj : j = i + 1 := (sub_eq_iff_eq_add').mp heq
        rw [hj, sub_add_eq_sub_sub, sub_self, zero_sub]
      rw [hsub]
      exact val_neg_one hk
  · rintro (h | h)
    · exact Or.inl h
    · right
      have hsub : i - j = -1 := Fin.ext (by rw [h, val_neg_one hk])
      have hneg : j - i = 1 := by
        have := congrArg Neg.neg hsub
        simpa using this
      rw [hneg, hone]

private lemma entry_diag {k : ℕ} (i : Fin (len k)) : entry k i i = theta k := by
  simp [entry]

private lemma entry_of_diff {k : ℕ} (hk : 1 ≤ k) (i j : Fin (len k)) :
    entry k i j =
      if (i - j).val = 0 then theta k
      else if (i - j).val = 1 ∨ (i - j).val = len k - 1 then theta k / (2 * ccos k)
      else 0 := by
  haveI : NeZero (len k) := ⟨len_ne_zero hk⟩
  by_cases h0 : (i - j).val = 0
  · have hij : i = j := (sub_val_eq_zero i j).mp h0
    simp [entry, hij, h0]
  · have hne : i ≠ j := by
      intro h
      exact h0 ((sub_val_eq_zero i j).mpr h)
    by_cases hadj : (i - j).val = 1 ∨ (i - j).val = len k - 1
    · have ha : (cycleGraph (len k)).Adj i j := (cycleAdj_iff hk i j).mpr hadj
      rw [entry, if_neg hne, if_pos ha, if_neg h0, if_pos hadj]
    · have hna : ¬ (cycleGraph (len k)).Adj i j := by
        intro ha
        exact hadj ((cycleAdj_iff hk i j).mp ha)
      rw [entry, if_neg hne, if_neg hna, if_neg h0, if_neg hadj]

private lemma phi_cos {k : ℕ} (r : Fin (len k)) (i : Fin (len k)) :
    phi k (r, false) i =
      Real.sqrt (weight k r) *
        Real.cos (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ)) := by
  simp [phi]

private lemma phi_sin {k : ℕ} (r : Fin (len k)) (i : Fin (len k)) :
    phi k (r, true) i =
      Real.sqrt (weight k r) *
        Real.sin (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ)) := by
  simp [phi]

private lemma phi_one {k : ℕ} (hk : 1 ≤ k) (i : Fin (len k)) : phi k (0, false) i = 1 := by
  haveI : NeZero (len k) := ⟨len_ne_zero hk⟩
  rw [phi_cos, weight_zero hk, Real.sqrt_one]
  simp [Fin.val_zero, Real.cos_zero]

private lemma phi_pair {k : ℕ} (hk : 1 ≤ k) (r : Fin (len k)) (i j : Fin (len k)) :
    phi k (r, false) i * phi k (r, false) j + phi k (r, true) i * phi k (r, true) j =
      weight k r * Real.cos
        (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ) -
          2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ)) := by
  rw [phi_cos, phi_cos, phi_sin, phi_sin]
  have hw := weight_nonneg hk r
  set s : ℝ := Real.sqrt (weight k r)
  set ci : ℝ := Real.cos (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ))
  set cj : ℝ := Real.cos (2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ))
  set si : ℝ := Real.sin (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ))
  set sj : ℝ := Real.sin (2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ))
  have hs : s * s = weight k r := Real.mul_self_sqrt hw
  have htrig : ci * cj + si * sj =
      Real.cos (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ) -
        2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ)) := by
    simpa [ci, cj, si, sj] using
      (Real.cos_sub (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ))
        (2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ))).symm
  calc
      (s * ci) * (s * cj) + (s * si) * (s * sj)
        = s * s * (ci * cj + si * sj) := by ring
    _ = weight k r * (ci * cj + si * sj) := by rw [hs]
    _ = weight k r * Real.cos
          (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ) -
            2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ)) := by rw [htrig]

private lemma sum_fin_bool {n : ℕ} {β : Type*} [AddCommMonoid β] (f : Fin n × Bool → β) :
    ∑ t : Fin n × Bool, f t = ∑ r : Fin n, (f (r, false) + f (r, true)) := by
  classical
  rw [← univ_product_univ, sum_product]
  refine sum_congr rfl fun r _ => ?_
  have : (univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  rw [this, sum_pair (by decide : (false : Bool) ≠ true)]

private lemma entry_sos {k : ℕ} (hk : 1 ≤ k) (i j : Fin (len k)) :
    entry k i j = ∑ t : Fin (len k) × Bool, phi k t i * phi k t j := by
  rw [entry_of_diff hk i j, ← weighted_eval hk (i - j).val (i - j).isLt]
  have hcos : ∀ r : Fin (len k),
      Real.cos (2 * Real.pi * (r.val : ℝ) * ((i - j).val : ℝ) / (len k : ℝ)) =
        Real.cos (2 * Real.pi * (r.val : ℝ) * (i.val : ℝ) / (len k : ℝ) -
          2 * Real.pi * (r.val : ℝ) * (j.val : ℝ) / (len k : ℝ)) :=
    fun r => (cos_mode_diff hk r i j).symm
  simp_rw [hcos]
  rw [sum_fin_bool (fun t => phi k t i * phi k t j)]
  refine sum_congr rfl fun r _ => (phi_pair hk r i j).symm

private lemma prod_factor {k m : ℕ} (hk : 1 ≤ k) (x y : Fin m → Fin (len k)) :
    (∏ s, entry k (x s) (y s)) =
      ∑ g : Fin m → Fin (len k) × Bool,
        (∏ s, phi k (g s) (x s)) * (∏ s, phi k (g s) (y s)) := by
  classical
  simp_rw [entry_sos hk]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun g _ => prod_mul_distrib

private lemma quad_lower {k m : ℕ} (hk : 1 ≤ k) (v : (Fin m → Fin (len k)) → ℝ) :
    (∑ x, v x) ^ 2 ≤
      ∑ x, ∑ y, v x * (∏ s, entry k (x s) (y s)) * v y := by
  classical
  haveI : NeZero (len k) := ⟨len_ne_zero hk⟩
  let X := Fin m → Fin (len k)
  let G := Fin m → Fin (len k) × Bool
  let g0 : G := fun _ => (0, false)
  let A : G → X → ℝ := fun g x => v x * ∏ s, phi k (g s) (x s)
  have hterm : ∀ (x y : X) (g : G),
      v x * ((∏ s, phi k (g s) (x s)) * (∏ s, phi k (g s) (y s))) * v y = A g x * A g y := by
    intro x y g
    simp only [A]
    ring
  have hsq : ∑ x : X, ∑ y : X, v x * (∏ s, entry k (x s) (y s)) * v y =
      ∑ g : G, (∑ x : X, A g x) ^ 2 := by
    simp_rw [prod_factor hk, mul_sum, sum_mul, hterm]
    rw [sum_comm_cycle (s := (univ : Finset X)) (t := (univ : Finset X)) (u := (univ : Finset G))]
    refine sum_congr rfl fun g _ => ?_
    rw [← Fintype.sum_mul_sum, ← pow_two]
  have hA0 : ∀ x, A g0 x = v x := by
    intro x
    simp only [A, g0]
    have hprod : (∏ s, phi k ((0 : Fin (len k)), false) (x s)) = 1 :=
      prod_eq_one fun s _ => phi_one hk (x s)
    rw [hprod, mul_one]
  have hdrop : (∑ x, A g0 x) ^ 2 ≤ ∑ g : G, (∑ x, A g x) ^ 2 :=
    single_le_sum (f := fun g => (∑ x, A g x) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ g0)
  calc (∑ x, v x) ^ 2
      = (∑ x, A g0 x) ^ 2 := by
          congr 1
          refine sum_congr rfl fun x _ => (hA0 x).symm
    _ ≤ ∑ g : G, (∑ x, A g x) ^ 2 := hdrop
    _ = ∑ x, ∑ y, v x * (∏ s, entry k (x s) (y s)) * v y := hsq.symm

private lemma prod_diag {k m : ℕ} (x : Fin m → Fin (len k)) :
    (∏ s : Fin m, entry k (x s) (x s)) = theta k ^ m := by
  simp_rw [entry_diag]
  rw [prod_const, card_univ, Fintype.card_fin]

private lemma prod_off {k m : ℕ} (hk : 1 ≤ k) {S : Finset (Fin m → Fin (len k))}
    (hS : (strongPow (cycleGraph (len k)) m).IsIndepSet (S : Set (Fin m → Fin (len k))))
    {x y : Fin m → Fin (len k)} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    (∏ s, entry k (x s) (y s)) = 0 := by
  classical
  have hna : ¬ (strongPow (cycleGraph (len k)) m).Adj x y :=
    hS (by simpa using hx) (by simpa using hy) hne
  have hex : ∃ i, x i ≠ y i ∧ ¬ (cycleGraph (len k)).Adj (x i) (y i) := by
    by_contra hall
    have hall' : ∀ i, x i = y i ∨ (cycleGraph (len k)).Adj (x i) (y i) := by
      intro i
      by_cases hxy : x i = y i
      · exact Or.inl hxy
      · by_cases ha : (cycleGraph (len k)).Adj (x i) (y i)
        · exact Or.inr ha
        · exact absurd ⟨i, hxy, ha⟩ hall
    exact hna ⟨hne, hall'⟩
  obtain ⟨i, hi, hna_i⟩ := hex
  refine prod_eq_zero (mem_univ i) ?_
  simp [entry, hi, hna_i]

private lemma quad_on_indep {k m : ℕ} (hk : 1 ≤ k)
    (S : Finset (Fin m → Fin (len k)))
    (hS : (strongPow (cycleGraph (len k)) m).IsIndepSet (S : Set (Fin m → Fin (len k)))) :
    (#S : ℝ) ≤ theta k ^ m := by
  classical
  let X := Fin m → Fin (len k)
  let v : X → ℝ := fun z => if z ∈ S then 1 else 0
  let P : X → X → ℝ := fun x y => ∏ s, entry k (x s) (y s)
  have hquad := quad_lower hk v
  have hleft : ∑ x : X, v x = (#S : ℝ) := by
    have hsub : ∑ x ∈ S, v x = ∑ x : X, v x :=
      sum_subset (subset_univ S) fun x _ hx => by simp [v, hx]
    rw [← hsub]
    have : ∑ x ∈ S, v x = ∑ x ∈ S, (1 : ℝ) := by
      refine sum_congr rfl fun x hx => by simp [v, hx]
    rw [this, sum_const]
    simp [nsmul_eq_mul]
  have hinner : ∀ x ∈ S, ∑ y : X, P x y * v y = ∑ y ∈ S, P x y := by
    intro x _
    symm
    refine sum_subset_zero_on_sdiff (subset_univ S) ?_ ?_
    · intro y hy
      have hy' : y ∉ S := (mem_sdiff.mp hy).2
      simp [v, hy']
    · intro y hy
      simp [v, hy]
  have hon : ∀ x ∈ S, ∑ y ∈ S, P x y = theta k ^ m := by
    intro x hx
    rw [← add_sum_erase S (fun y => P x y) hx]
    have hxx : P x x = theta k ^ m := prod_diag x
    have hzero : ∑ y ∈ S.erase x, P x y = 0 := by
      refine sum_eq_zero fun y hy => ?_
      exact prod_off hk hS hx (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
    rw [hxx, hzero, add_zero]
  have hright : ∑ x : X, ∑ y : X, v x * P x y * v y = (#S : ℝ) * theta k ^ m := by
    have houter : ∑ x : X, ∑ y, v x * P x y * v y = ∑ x ∈ S, ∑ y, P x y * v y := by
      symm
      refine sum_subset_zero_on_sdiff (subset_univ S) ?_ ?_
      · intro x hx
        have hx' : x ∉ S := (mem_sdiff.mp hx).2
        simp [v, hx', mul_zero, zero_mul]
      · intro x hx
        simp [v, hx]
    rw [houter]
    have hstep : ∑ x ∈ S, ∑ y, P x y * v y = ∑ x ∈ S, theta k ^ m := by
      refine sum_congr rfl fun x hx => ?_
      rw [hinner x hx, hon x hx]
    rw [hstep, sum_const]
    simp [nsmul_eq_mul]
  have hineq : (#S : ℝ) ^ 2 ≤ (#S : ℝ) * theta k ^ m := by
    have := hquad
    rw [hleft, hright] at this
    simpa [P] using this
  by_cases h0 : #S = 0
  · simpa [h0] using pow_nonneg (le_of_lt (theta_pos hk)) m
  · have hpos : (0 : ℝ) < #S := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hmul : (#S : ℝ) * (#S : ℝ) ≤ (#S : ℝ) * theta k ^ m := by simpa [sq] using hineq
    exact le_of_mul_le_mul_left hmul hpos

private lemma root_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (hm : m ≠ 0) :
    ((strongPow (cycleGraph (len k)) m).indepNum : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ theta k := by
  obtain ⟨S, hmax⟩ := (strongPow (cycleGraph (len k)) m).maximumIndepSet_exists
  have hcard : #S = (strongPow (cycleGraph (len k)) m).indepNum :=
    maximumIndepSet_card_eq_indepNum S hmax
  have hle : (#S : ℝ) ≤ theta k ^ m := quad_on_indep hk S hmax.isIndepSet
  have hroot : (#S : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ (theta k ^ m) ^ ((1 : ℝ) / (m : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hle (div_nonneg zero_le_one (Nat.cast_nonneg _))
  have hcancel : (theta k ^ m) ^ ((1 : ℝ) / (m : ℝ)) = theta k := by
    rw [one_div]
    exact Real.pow_rpow_inv_natCast (le_of_lt (theta_pos hk)) hm
  calc ((strongPow (cycleGraph (len k)) m).indepNum : ℝ) ^ ((1 : ℝ) / (m : ℝ))
      = (#S : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by rw [hcard]
    _ ≤ (theta k ^ m) ^ ((1 : ℝ) / (m : ℝ)) := hroot
    _ = theta k := hcancel

lemma capacity_le {k : ℕ} (hk : 1 ≤ k) :
    shannonCapacity (cycleGraph (len k)) ≤ theta k := by
  rw [shannonCapacity]
  refine ciSup_le ?_
  intro t
  have hm : t + 1 ≠ 0 := Nat.succ_ne_zero t
  have hroot := root_le hk (t + 1) hm
  have hexp : (1 : ℝ) / ((t : ℝ) + 1) = (1 : ℝ) / ((t + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
  simpa [hexp] using hroot

end ShannonOddCycle

theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R1.H1 := by
  intro k hk
  simpa [ShannonOddCycle.len, ShannonOddCycle.theta] using ShannonOddCycle.capacity_le hk

end
