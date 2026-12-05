import OMAStatements.S_oeis_a032247

namespace OMA.Proof_oeis_a032247

open OMA.S_oeis_a032247
open Classical

private noncomputable instance instFintypeBlackSubset (n k : ℕ) [NeZero n] :
    Fintype (BlackSubset n k) := by
  dsimp [BlackSubset]
  infer_instance

private lemma lt_two_eq (q : ℕ) (hq : q < 2) : q = 0 ∨ q = 1 := by omega

private lemma smul_blackSubset_mem {n k : ℕ} (g : DihedralGroup n)
    (S : BlackSubset n k) (x : ZMod n) :
    x ∈ (g • S).1 ↔ g⁻¹ • x ∈ S.1 := by
  change x ∈ S.1.image (fun y => g • y) ↔ g⁻¹ • x ∈ S.1
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [inv_smul_smul] using hy
  · intro hx
    exact ⟨g⁻¹ • x, hx, smul_inv_smul g x⟩

/-! ## Section 1: Power series coefficients for `gf` -/

private noncomputable def geomSer (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if d ∣ m then 1 else 0

private lemma coeff_X_pow_mul_lt {d n : ℕ} (hn : n < d) (p : PowerSeries ℚ) :
    (PowerSeries.X ^ d * p).coeff n = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (PowerSeries.X ^ d).coeff i * p.coeff j) n]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]

private lemma coeff_X_pow_mul_ge {d n : ℕ} (hd : d ≤ n) (p : PowerSeries ℚ) :
    (PowerSeries.X ^ d * p).coeff n = p.coeff (n - d) := by
  have h : n = (n - d) + d := (Nat.sub_add_cancel hd).symm
  conv_lhs => rw [h]
  exact PowerSeries.coeff_X_pow_mul p (n := d) (d := n - d)

private lemma geomSer_mul_one_sub {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.X ^ d) * geomSer d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  dsimp [geomSer]
  rw [PowerSeries.coeff_mk]
  by_cases hn : n < d
  · rw [coeff_X_pow_mul_lt hn]
    have h0 : d ∣ n ↔ n = 0 := by
      constructor
      · rintro ⟨k, rfl⟩
        rcases k with _ | k
        · simp
        · nlinarith
      · rintro rfl; exact dvd_zero d
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hnd : ¬ d ∣ n := fun hdvd => hn0 (h0.mp hdvd)
      simp [hn0, hnd]
  · have hge : d ≤ n := by omega
    rw [coeff_X_pow_mul_ge hge, PowerSeries.coeff_mk]
    have hn0 : n ≠ 0 := by omega
    have hdvd : d ∣ (n - d) ↔ d ∣ n := by
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        rw [Nat.mul_add, mul_one, ← hk]
        omega
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · rw [mul_zero] at hk; omega
        · refine ⟨k, ?_⟩
          rw [hk, Nat.mul_add, mul_one, Nat.add_sub_cancel]
    by_cases hdn : d ∣ n
    · have hdn' : d ∣ n - d := hdvd.mpr hdn
      simp [hn0, hdn, hdn']
    · have hdn' : ¬ d ∣ n - d := fun hm => hdn (hdvd.mp hm)
      simp [hn0, hdn, hdn']

private lemma one_sub_X_pow_pow_const {d r : ℕ} (hd : 1 ≤ d) :
    PowerSeries.constantCoeff ((1 - PowerSeries.X ^ d) ^ r : PowerSeries ℚ) ≠ 0 := by
  have h1 : PowerSeries.constantCoeff (1 - PowerSeries.X ^ d : PowerSeries ℚ) = 1 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  rw [map_pow, h1, one_pow]
  exact one_ne_zero

private lemma inv_one_sub_X_pow_pow {d r : ℕ} (hd : 1 ≤ d) :
    ((1 - PowerSeries.X ^ d) ^ r)⁻¹ = (geomSer d) ^ r := by
  have hmul : (1 - PowerSeries.X ^ d) ^ r * (geomSer d) ^ r = 1 := by
    rw [← mul_pow, geomSer_mul_one_sub hd, one_pow]
  have hinv := PowerSeries.inv_mul_cancel ((1 - PowerSeries.X ^ d) ^ r) (one_sub_X_pow_pow_const hd)
  calc ((1 - PowerSeries.X ^ d) ^ r)⁻¹
      = ((1 - PowerSeries.X ^ d) ^ r)⁻¹ * 1 := (mul_one _).symm
    _ = ((1 - PowerSeries.X ^ d) ^ r)⁻¹ * ((1 - PowerSeries.X ^ d) ^ r * (geomSer d) ^ r) := by rw [hmul]
    _ = (((1 - PowerSeries.X ^ d) ^ r)⁻¹ * (1 - PowerSeries.X ^ d) ^ r) * (geomSer d) ^ r := (mul_assoc _ _ _).symm
    _ = 1 * (geomSer d) ^ r := by rw [hinv]
    _ = (geomSer d) ^ r := one_mul _

private lemma geomSer_pow_coeff (d r m : ℕ) (hd : 1 ≤ d) :
    ((geomSer d) ^ (r + 1)).coeff m = if d ∣ m then (Nat.choose (m / d + r) r : ℚ) else 0 := by
  induction r generalizing m with
  | zero =>
    rw [zero_add, pow_one]
    dsimp [geomSer]
    rw [PowerSeries.coeff_mk]
    split_ifs <;> simp
  | succ r ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((geomSer d) ^ (r + 1)).coeff i * (geomSer d).coeff j) m]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        ((geomSer d) ^ (r + 1)).coeff i * (geomSer d).coeff (m - i) =
          if d ∣ i ∧ d ∣ m - i then (Nat.choose (i / d + r) r : ℚ) else 0 := by
      intro i hi
      rw [ih i]
      dsimp [geomSer]
      rw [PowerSeries.coeff_mk]
      by_cases h1 : d ∣ i <;> by_cases h2 : d ∣ m - i <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hterm]
    by_cases hdm : d ∣ m
    · rw [if_pos hdm]
      rcases hdm with ⟨q, rfl⟩
      have hq_div : d * q / d = q := Nat.mul_div_right q (by omega)
      rw [hq_div]
      have hd_iff : ∀ i ∈ Finset.range (d * q + 1),
          (d ∣ i ∧ d ∣ d * q - i) ↔ d ∣ i := by
        intro i hi
        rw [Finset.mem_range] at hi
        refine ⟨fun h => h.1, fun hdi => ⟨hdi, ?_⟩⟩
        rcases hdi with ⟨j, rfl⟩
        exact ⟨q - j, by rw [Nat.mul_sub_left_distrib]⟩
      have hsum1 : ∑ i ∈ Finset.range (d * q + 1),
            (if d ∣ i ∧ d ∣ d * q - i then (Nat.choose (i / d + r) r : ℚ) else 0) =
          ∑ i ∈ (Finset.range (d * q + 1)).filter (fun i => d ∣ i), (Nat.choose (i / d + r) r : ℚ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [hd_iff i hi]
      rw [hsum1]
      have hfilt : (Finset.range (d * q + 1)).filter (fun i => d ∣ i) =
          (Finset.range (q + 1)).image (fun j => d * j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hi, j, rfl⟩
          refine ⟨j, ?_, rfl⟩
          by_contra hge
          have : q + 1 ≤ j := by omega
          nlinarith
        · rintro ⟨j, hj, rfl⟩
          refine ⟨?_, j, rfl⟩
          have : j ≤ q := by omega
          nlinarith
      rw [hfilt, Finset.sum_image]
      · have hsimp : ∑ j ∈ Finset.range (q + 1), (Nat.choose ((d * j) / d + r) r : ℚ) =
            ∑ j ∈ Finset.range (q + 1), (Nat.choose (j + r) r : ℚ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.mul_div_right j (by omega)]
        rw [hsimp, ← Nat.cast_sum, Nat.sum_range_add_choose]
        simp [Nat.add_assoc]
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left (by omega) hab
    · rw [if_neg hdm]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hdm
      rw [show m = i + (m - i) by omega]
      exact dvd_add h1 h2

private lemma one_add_X_mul_geomSer2_coeff (r m : ℕ) :
    ((1 + PowerSeries.X) * (geomSer 2) ^ (r + 1)).coeff m = (Nat.choose (m / 2 + r) r : ℚ) := by
  rw [add_mul, one_mul, map_add, show PowerSeries.X * (geomSer 2) ^ (r + 1) =
    PowerSeries.X ^ 1 * (geomSer 2) ^ (r + 1) by simp]
  rw [geomSer_pow_coeff 2 r m (by omega)]
  by_cases hm0 : m = 0
  · subst hm0
    rw [coeff_X_pow_mul_lt (by omega)]
    simp
  · rw [coeff_X_pow_mul_ge (by omega : 1 ≤ m), geomSer_pow_coeff 2 r (m - 1) (by omega)]
    by_cases hm2 : 2 ∣ m
    · have hm2' : ¬ 2 ∣ (m - 1) := by omega
      rw [if_pos hm2, if_neg hm2', add_zero]
    · have hm2' : 2 ∣ (m - 1) := by omega
      rw [if_neg hm2, if_pos hm2', zero_add, show (m - 1) / 2 = m / 2 by omega]

private lemma gf_X_coeff {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    (gf k PowerSeries.X).coeff n =
      (1 / (2 * (n : ℚ))) *
        (∑ d ∈ k.divisors,
          (Nat.totient d : ℚ) * (if d ∣ n then (Nat.choose (n / d) (k / d) : ℚ) else 0)) -
      (1 / 2 : ℚ) * (Nat.choose ((n - k) / 2 + k / 2) (k / 2) : ℚ) := by
  dsimp [gf]
  have hn_eq : n = (n - k) + k := (Nat.sub_add_cancel hn).symm
  rw [mul_assoc, hn_eq, PowerSeries.coeff_X_pow_mul]
  rw [← hn_eq]
  rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul, map_sum]
  have hsum : ∑ d ∈ k.divisors,
        (PowerSeries.C (Nat.totient d : ℚ) * ((1 - PowerSeries.X ^ d) ^ (k / d))⁻¹).coeff (n - k) =
      ∑ d ∈ k.divisors,
        (Nat.totient d : ℚ) *
          (if d ∣ n then ((k : ℚ) / (n : ℚ)) * (Nat.choose (n / d) (k / d) : ℚ) else 0) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hkd_pos : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk hdk) hd1
    rw [PowerSeries.coeff_C_mul, inv_one_sub_X_pow_pow hd1]
    have hg := geomSer_pow_coeff d (k / d - 1) (n - k) hd1
    rw [show k / d - 1 + 1 = k / d by omega] at hg
    rw [hg]
    congr 1
    have hdvd_iff : d ∣ n - k ↔ d ∣ n := by
      constructor
      · intro h; rw [← Nat.sub_add_cancel hn]; exact dvd_add h hdk
      · intro h; exact Nat.dvd_sub h hdk
    by_cases hdn : d ∣ n
    · rw [if_pos (hdvd_iff.mpr hdn), if_pos hdn]
      have hsub_div : (n - k) / d + (k / d - 1) = n / d - 1 := by
        rcases hdn with ⟨qn, rfl⟩
        rcases hdk with ⟨qk, rfl⟩
        have hle : qk ≤ qn := Nat.le_of_mul_le_mul_left hn (by omega)
        have hqk : 1 ≤ qk := by rwa [Nat.mul_div_right qk hd1] at hkd_pos
        rw [show d * qn - d * qk = d * (qn - qk) by rw [Nat.mul_sub_left_distrib]]
        rw [Nat.mul_div_right (qn - qk) hd1, Nat.mul_div_right qk hd1, Nat.mul_div_right qn hd1]
        omega
      rw [hsub_div]
      have hnd1 : 1 ≤ n / d := Nat.div_pos (le_trans (Nat.le_of_dvd hk hdk) hn) hd1
      have hchoose_id : (n / d) * (n / d - 1).choose (k / d - 1) =
          (n / d).choose (k / d) * (k / d) := by
        have h1 := Nat.add_one_mul_choose_eq (n / d - 1) (k / d - 1)
        rw [show n / d - 1 + 1 = n / d by omega, show k / d - 1 + 1 = k / d by omega] at h1
        exact h1
      have hchoose_q : ((n / d : ℕ) : ℚ) * (Nat.choose (n / d - 1) (k / d - 1) : ℚ) =
          (Nat.choose (n / d) (k / d) : ℚ) * ((k / d : ℕ) : ℚ) := by
        exact_mod_cast hchoose_id
      have hdn_q : ((n / d : ℕ) : ℚ) = (n : ℚ) / (d : ℚ) := by
        rcases hdn with ⟨qn, rfl⟩
        rw [Nat.mul_div_right qn hd1]
        push_cast
        have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      have hdk_q : ((k / d : ℕ) : ℚ) = (k : ℚ) / (d : ℚ) := by
        rcases hdk with ⟨qk, rfl⟩
        rw [Nat.mul_div_right qk hd1]
        push_cast
        have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      rw [hdn_q, hdk_q] at hchoose_q
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp at hchoose_q ⊢
      linarith
    · rw [if_neg (fun hm => hdn (hdvd_iff.mp hm)), if_neg hdn]
  rw [hsum, inv_one_sub_X_pow_pow (by omega : 1 ≤ 2)]
  rw [show k / 2 + 1 = (k / 2) + 1 by rfl, one_add_X_mul_geomSer2_coeff (k / 2) (n - k)]
  have hpull : ∑ d ∈ k.divisors,
        (Nat.totient d : ℚ) *
          (if d ∣ n then ((k : ℚ) / (n : ℚ)) * (Nat.choose (n / d) (k / d) : ℚ) else 0) =
      ((k : ℚ) / (n : ℚ)) *
        ∑ d ∈ k.divisors, (Nat.totient d : ℚ) * (if d ∣ n then (Nat.choose (n / d) (k / d) : ℚ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  rw [hpull]
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma gf_X_coeff_lt {k n : ℕ} (hn : n < k) :
    (gf k PowerSeries.X).coeff n = 0 := by
  dsimp [gf]
  rw [mul_assoc, coeff_X_pow_mul_lt hn]

private lemma gf_X_sq_coeff {k n : ℕ} (hk : 1 ≤ k) :
    (gf k (PowerSeries.X ^ 2)).coeff n =
      if 2 ∣ n then (gf k PowerSeries.X).coeff (n / 2) else 0 := by
  -- Prove for any PowerSeries p, if p.coeff m = ...
  -- Direct expansion of gf k (X^2) vs gf k X!
  have hgeom : ∀ (d r m : ℕ), 1 ≤ d →
      (((1 - ((PowerSeries.X : PowerSeries ℚ) ^ 2) ^ d) ^ (r + 1))⁻¹).coeff m =
        if 2 ∣ m then (((1 - (PowerSeries.X : PowerSeries ℚ) ^ d) ^ (r + 1))⁻¹).coeff (m / 2) else 0 := by
    intro d r m hd
    rw [← pow_mul, inv_one_sub_X_pow_pow (by omega : 1 ≤ 2 * d), inv_one_sub_X_pow_pow hd]
    rw [geomSer_pow_coeff (2 * d) r m (by omega), geomSer_pow_coeff d r (m / 2) hd]
    by_cases h2m : 2 ∣ m
    · rw [if_pos h2m]
      rcases h2m with ⟨q, rfl⟩
      rw [Nat.mul_div_right q (by omega)]
      have hdvd : 2 * d ∣ 2 * q ↔ d ∣ q := Nat.mul_dvd_mul_iff_left (by omega)
      by_cases hdq : d ∣ q
      · rw [if_pos (hdvd.mpr hdq), if_pos hdq, Nat.mul_div_mul_left q d (by omega)]
      · rw [if_neg (fun hm => hdq (hdvd.mp hm)), if_neg hdq]
    · rw [if_neg h2m, if_neg (fun hm => h2m (dvd_trans (dvd_mul_right 2 d) hm))]
  have hrefl : ∀ (r m : ℕ),
      ((1 + (PowerSeries.X : PowerSeries ℚ) ^ 2) *
          ((1 - ((PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 2) ^ (r + 1))⁻¹).coeff m =
        if 2 ∣ m then ((1 + (PowerSeries.X : PowerSeries ℚ)) *
          ((1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ (r + 1))⁻¹).coeff (m / 2) else 0 := by
    intro r m
    rw [← pow_mul, inv_one_sub_X_pow_pow (by omega : 1 ≤ 2 * 2),
      inv_one_sub_X_pow_pow (by omega : 1 ≤ 2)]
    rw [add_mul, one_mul, map_add, add_mul, one_mul, map_add]
    rw [show (PowerSeries.X : PowerSeries ℚ) ^ 2 * geomSer (2 * 2) ^ (r + 1) =
      (PowerSeries.X : PowerSeries ℚ) ^ 2 * geomSer (2 * 2) ^ (r + 1) from rfl]
    rw [show (PowerSeries.X : PowerSeries ℚ) * geomSer 2 ^ (r + 1) =
      (PowerSeries.X : PowerSeries ℚ) ^ 1 * geomSer 2 ^ (r + 1) by simp only [pow_one]]
    rw [geomSer_pow_coeff 4 r m (by omega)]
    by_cases h2m : 2 ∣ m
    · rw [if_pos h2m]
      rcases h2m with ⟨q, rfl⟩
      rw [Nat.mul_div_right q (by omega), geomSer_pow_coeff 2 r q (by omega)]
      by_cases hq0 : q = 0
      · subst hq0
        rw [coeff_X_pow_mul_lt (d := 2) (n := 0) (by omega),
          coeff_X_pow_mul_lt (d := 1) (n := 0) (by omega)]
        simp only [Nat.mul_zero, Nat.zero_div, dvd_zero, ↓reduceIte, add_zero]
      · rw [coeff_X_pow_mul_ge (d := 2) (n := 2 * q) (by omega),
          coeff_X_pow_mul_ge (d := 1) (n := q) (by omega)]
        rw [geomSer_pow_coeff 4 r (2 * q - 2) (by omega), geomSer_pow_coeff 2 r (q - 1) (by omega)]
        have heq1 : (4 ∣ 2 * q) ↔ (2 ∣ q) := by
          rw [show (4 : ℕ) = 2 * 2 by rfl]; exact Nat.mul_dvd_mul_iff_left (by omega)
        have heq2 : (4 ∣ 2 * q - 2) ↔ (2 ∣ q - 1) := by
          rw [show 2 * q - 2 = 2 * (q - 1) by omega, show (4 : ℕ) = 2 * 2 by rfl]
          exact Nat.mul_dvd_mul_iff_left (by omega)
        simp only [heq1, heq2, show 2 * q / 4 = q / 2 by omega, show (2 * q - 2) / 4 = (q - 1) / 2 by omega]
    · rw [if_neg h2m]
      have h4m : ¬ 4 ∣ m := fun hm => h2m (dvd_trans (by decide : 2 ∣ 4) hm)
      rw [if_neg h4m, zero_add]
      by_cases hm2 : m < 2
      · exact coeff_X_pow_mul_lt (d := 2) hm2 _
      · rw [coeff_X_pow_mul_ge (d := 2) (by omega : 2 ≤ m), geomSer_pow_coeff 4 r (m - 2) (by omega)]
        have h4m' : ¬ 4 ∣ m - 2 := by omega
        rw [if_neg h4m']
  dsimp [gf]
  rw [mul_assoc, mul_assoc, ← pow_mul]
  by_cases hn : n < 2 * k
  · rw [coeff_X_pow_mul_lt hn]
    split_ifs with h2n
    · rw [coeff_X_pow_mul_lt (by omega : n / 2 < k)]
    · rfl
  · have hge : 2 * k ≤ n := by omega
    rw [coeff_X_pow_mul_ge hge]
    by_cases h2n : 2 ∣ n
    · rw [if_pos h2n]
      have hk_le : k ≤ n / 2 := by omega
      rw [coeff_X_pow_mul_ge hk_le]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
      congr 1
      rw [map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
      have h2sub : 2 ∣ n - 2 * k := by omega
      have hdiv_eq : (n - 2 * k) / 2 = n / 2 - k := by omega
      rw [hrefl (k / 2) (n - 2 * k), if_pos h2sub, hdiv_eq]
      congr 2
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
      have hkd1 : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk hdk) hd1
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
      congr 1
      have hgd := hgeom d (k / d - 1) (n - 2 * k) hd1
      rw [show k / d - 1 + 1 = k / d by omega] at hgd
      rw [hgd, if_pos h2sub, hdiv_eq]
    · rw [if_neg h2n]
      have h2sub : ¬ 2 ∣ n - 2 * k := by omega
      rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul]
      rw [hrefl (k / 2) (n - 2 * k), if_neg h2sub, sub_zero]
      have hsum0 : (∑ d ∈ k.divisors, (PowerSeries.C (Nat.totient d : ℚ) *
          ((1 - (PowerSeries.X ^ 2) ^ d) ^ (k / d))⁻¹)).coeff (n - 2 * k) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
        have hkd1 : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd hk hdk) hd1
        rw [PowerSeries.coeff_C_mul]
        have hgd := hgeom d (k / d - 1) (n - 2 * k) hd1
        rw [show k / d - 1 + 1 = k / d by omega] at hgd
        rw [hgd, if_neg h2sub, mul_zero]
      rw [hsum0, mul_zero, mul_zero]

/-! ## Section 2: Burnside formula for chiral bracelets -/

private noncomputable def rotHom (n : ℕ) : Multiplicative (ZMod n) →* DihedralGroup n where
  toFun g := DihedralGroup.r (Multiplicative.toAdd g)
  map_one' := rfl
  map_mul' _ _ := (DihedralGroup.r_mul_r _ _).symm

private noncomputable def chiralCount (n k : ℕ) [NeZero n] : ℕ :=
  Fintype.card {q : Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n k)) //
    HasNoReflection q}

private lemma sr_conj_r {n : ℕ} (i j : ZMod n) :
    DihedralGroup.r j * DihedralGroup.sr i * (DihedralGroup.r j)⁻¹ = DihedralGroup.sr (i - 2 * j) := by
  have hinv : (DihedralGroup.r j)⁻¹ = DihedralGroup.r (-j) := rfl
  rw [hinv, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
  congr 1; ring

private lemma sr_conj_sr {n : ℕ} (i j : ZMod n) :
    DihedralGroup.sr j * DihedralGroup.sr i * (DihedralGroup.sr j)⁻¹ = DihedralGroup.sr (2 * j - i) := by
  have hinv : (DihedralGroup.sr j)⁻¹ = DihedralGroup.sr j := rfl
  rw [hinv, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]
  congr 1; ring

private lemma hasNoReflection_iff {n k : ℕ} (S : BlackSubset n k) :
    HasNoReflection (⟦S⟧ : Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n k))) ↔
      ∀ i : ZMod n, DihedralGroup.sr i • S ≠ S := by
  constructor
  · intro h i
    exact h S rfl i
  · intro h S' hS' i
    have hrel : MulAction.orbitRel (DihedralGroup n) (BlackSubset n k) S' S :=
      Quotient.exact hS'
    rcases hrel with ⟨g, hg⟩
    intro heq
    rw [← hg] at heq
    cases g with
    | r j =>
      have hfix : DihedralGroup.sr (i + 2 * j) • S = S := by
        have hg' : DihedralGroup.sr (i + 2 * j) = (DihedralGroup.r j)⁻¹ * DihedralGroup.sr i * DihedralGroup.r j := by
          have hinv : (DihedralGroup.r j)⁻¹ = DihedralGroup.r (-j) := rfl
          rw [hinv, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
          congr 1; ring
        rw [hg', mul_smul, mul_smul, heq, inv_smul_smul]
      exact h (i + 2 * j) hfix
    | sr j =>
      have hfix : DihedralGroup.sr (2 * j - i) • S = S := by
        have hg' : DihedralGroup.sr (2 * j - i) = (DihedralGroup.sr j)⁻¹ * DihedralGroup.sr i * DihedralGroup.sr j := by
          have hinv : (DihedralGroup.sr j)⁻¹ = DihedralGroup.sr j := rfl
          rw [hinv, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]
          congr 1; ring
        rw [hg', mul_smul, mul_smul, heq, inv_smul_smul]
      exact h (2 * j - i) hfix

private lemma isAperiodic_iff {n k : ℕ} (S : BlackSubset n k) :
    IsAperiodicOrbit (⟦S⟧ : Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n k))) ↔
      ∀ i : ZMod n, i ≠ 0 → DihedralGroup.r i • S ≠ S := by
  constructor
  · intro h i hi
    exact h S rfl i hi
  · intro h S' hS' i hi
    have hrel : MulAction.orbitRel (DihedralGroup n) (BlackSubset n k) S' S :=
      Quotient.exact hS'
    rcases hrel with ⟨g, hg⟩
    intro heq
    rw [← hg] at heq
    cases g with
    | r j =>
      have hfix : DihedralGroup.r i • S = S := by
        have hg' : DihedralGroup.r i = (DihedralGroup.r j)⁻¹ * DihedralGroup.r i * DihedralGroup.r j := by
          have hinv : (DihedralGroup.r j)⁻¹ = DihedralGroup.r (-j) := rfl
          rw [hinv, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r]
          congr 1; ring
        rw [hg', mul_smul, mul_smul, heq, inv_smul_smul]
      exact h i hi hfix
    | sr j =>
      have hfix : DihedralGroup.r (-i) • S = S := by
        have hg' : DihedralGroup.r (-i) = (DihedralGroup.sr j)⁻¹ * DihedralGroup.r i * DihedralGroup.sr j := by
          have hinv : (DihedralGroup.sr j)⁻¹ = DihedralGroup.sr j := rfl
          rw [hinv, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
          congr 1; ring
        rw [hg', mul_smul, mul_smul, heq, inv_smul_smul]
      exact h (-i) (neg_ne_zero.mpr hi) hfix

private lemma burnside_chiralCount (n k : ℕ) [NeZero n] :
    ∑ i : ZMod n, Fintype.card (MulAction.fixedBy (BlackSubset n k) (DihedralGroup.sr i)) +
      2 * n * chiralCount n k =
    ∑ i : ZMod n, Fintype.card (MulAction.fixedBy (BlackSubset n k) (DihedralGroup.r i)) := by
  let : MulAction (Multiplicative (ZMod n)) (BlackSubset n k) :=
    MulAction.compHom (BlackSubset n k) (rotHom n)
  let OC := Quotient (MulAction.orbitRel (Multiplicative (ZMod n)) (BlackSubset n k))
  let OD := Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n k))
  have hburnC := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Multiplicative (ZMod n)) (BlackSubset n k)
  have hburnD := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (DihedralGroup n) (BlackSubset n k)
  have hcardC : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hcardD : Fintype.card (DihedralGroup n) = 2 * n := DihedralGroup.card
  rw [hcardC] at hburnC
  rw [hcardD] at hburnD
  have hsum_C : ∑ g : Multiplicative (ZMod n), Fintype.card (MulAction.fixedBy (BlackSubset n k) g) =
      ∑ i : ZMod n, Fintype.card (MulAction.fixedBy (BlackSubset n k) (DihedralGroup.r i)) := by
    refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun g => ?_
    rfl
  have hsum_D : ∑ g : DihedralGroup n, Fintype.card (MulAction.fixedBy (BlackSubset n k) g) =
      (∑ i : ZMod n, Fintype.card (MulAction.fixedBy (BlackSubset n k) (DihedralGroup.r i))) +
      (∑ i : ZMod n, Fintype.card (MulAction.fixedBy (BlackSubset n k) (DihedralGroup.sr i))) := by
    let heqv : DihedralGroup n ≃ ZMod n ⊕ ZMod n :=
      { toFun := fun | DihedralGroup.r i => Sum.inl i | DihedralGroup.sr i => Sum.inr i
        invFun := fun | Sum.inl i => DihedralGroup.r i | Sum.inr i => DihedralGroup.sr i
        left_inv := fun g => by cases g <;> rfl
        right_inv := fun s => by cases s <;> rfl }
    rw [Fintype.sum_equiv heqv _ (fun s => match s with
        | Sum.inl i => Fintype.card (MulAction.fixedBy (BlackSubset n k) (DihedralGroup.r i))
        | Sum.inr i => Fintype.card (MulAction.fixedBy (BlackSubset n k) (DihedralGroup.sr i)))
      (fun g => by dsimp only [heqv]; cases g <;> rfl)]
    rw [Fintype.sum_sum_type]
  -- Now relate Fintype.card OC = Fintype.card OD + chiralCount n k!
  let π : OC → OD := Quotient.lift (fun S => ⟦S⟧) (fun S₁ S₂ h => by
    rcases h with ⟨g, rfl⟩
    exact Quotient.sound ⟨rotHom n g, rfl⟩)
  have hfiber_sum : Fintype.card OC = ∑ q : OD, Fintype.card {c : OC // π c = q} := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv π).symm, Fintype.card_sigma]
  have hfiber_card : ∀ q : OD, Fintype.card {c : OC // π c = q} =
      1 + if HasNoReflection q then 1 else 0 := by
    intro q
    induction q using Quotient.inductionOn' with
    | h S =>
      by_cases hnr : HasNoReflection (⟦S⟧ : OD)
      · rw [if_pos hnr]
        have hc0 : (⟦S⟧ : OC) ≠ (⟦DihedralGroup.sr (0 : ZMod n) • S⟧ : OC) := by
          intro heq
          rcases Quotient.exact heq with ⟨g, hg⟩
          have hg' : DihedralGroup.r (Multiplicative.toAdd g) • (DihedralGroup.sr (0 : ZMod n) • S) = S := hg
          have hfix : DihedralGroup.sr (-Multiplicative.toAdd g) • S = S := by
            have hmul : DihedralGroup.r (Multiplicative.toAdd g) * DihedralGroup.sr (0 : ZMod n) =
                DihedralGroup.sr (-Multiplicative.toAdd g) := by
              rw [DihedralGroup.r_mul_sr, zero_sub]
            rw [← hmul, mul_smul]
            exact hg'
          exact (hasNoReflection_iff S).mp hnr _ hfix
        have heq_set : (Finset.univ : Finset {c : OC // π c = (⟦S⟧ : OD)}) =
            {⟨⟦S⟧, rfl⟩, ⟨⟦DihedralGroup.sr (0 : ZMod n) • S⟧,
              Quotient.sound ⟨DihedralGroup.sr (0 : ZMod n), rfl⟩⟩} := by
          ext ⟨c, hc⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, true_iff]
          induction c using Quotient.inductionOn' with
          | h S' =>
            have hrel : MulAction.orbitRel (DihedralGroup n) (BlackSubset n k) S' S := Quotient.exact hc
            rcases hrel with ⟨g, rfl⟩
            cases g with
            | r j =>
              left
              exact Quotient.sound ⟨Multiplicative.ofAdd j, rfl⟩
            | sr j =>
              right
              have hg : DihedralGroup.r (-j) • (DihedralGroup.sr (0 : ZMod n) • S) = DihedralGroup.sr j • S := by
                rw [← mul_smul, DihedralGroup.r_mul_sr, zero_sub, neg_neg]
              exact Quotient.sound ⟨Multiplicative.ofAdd (-j), hg⟩
        rw [← Finset.card_univ, heq_set, Finset.card_pair]
        intro heq_sub
        exact hc0 (congrArg Subtype.val heq_sub)
      · rw [if_neg hnr]
        have hfix : ∃ i : ZMod n, DihedralGroup.sr i • S = S := by
          by_contra hnone
          push Not at hnone
          exact hnr ((hasNoReflection_iff S).mpr hnone)
        rcases hfix with ⟨i, hi⟩
        have heq_set : (Finset.univ : Finset {c : OC // π c = (⟦S⟧ : OD)}) = {⟨⟦S⟧, rfl⟩} := by
          ext ⟨c, hc⟩
          simp only [Finset.mem_singleton, Subtype.ext_iff]
          constructor
          · intro _
            induction c using Quotient.inductionOn' with
            | h S' =>
              rcases Quotient.exact hc with ⟨g, hg⟩
              rw [← hg]
              cases g with
              | r j => exact Quotient.sound ⟨Multiplicative.ofAdd j, rfl⟩
              | sr j =>
                have hrot : DihedralGroup.r (i - j) • S = DihedralGroup.sr j • S := by
                  calc DihedralGroup.r (i - j) • S
                      = DihedralGroup.r (i - j) • (DihedralGroup.sr i • S) := by rw [hi]
                    _ = (DihedralGroup.r (i - j) * DihedralGroup.sr i) • S := (mul_smul _ _ _).symm
                    _ = DihedralGroup.sr j • S := by
                      rw [DihedralGroup.r_mul_sr]
                      congr 2; ring
                exact Quotient.sound ⟨Multiplicative.ofAdd (i - j), hrot⟩
          · intro _; exact Finset.mem_univ _
        rw [← Finset.card_univ, heq_set, Finset.card_singleton]
  have hOC_eq : Fintype.card OC = Fintype.card OD + chiralCount n k := by
    rw [hfiber_sum]
    have h1 : ∑ q : OD, Fintype.card {c : OC // π c = q} =
        ∑ q : OD, (1 + if HasNoReflection q then 1 else 0) :=
      Finset.sum_congr rfl fun q _ => hfiber_card q
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    congr 1
    dsimp [chiralCount]
    rw [Fintype.card_subtype, Finset.card_filter]
  rw [hsum_C] at hburnC
  rw [hsum_D] at hburnD
  rw [hOC_eq] at hburnC
  nlinarith

private lemma rot_fixedBy_card (n k : ℕ) [NeZero n] (i : ZMod n) :
    Fintype.card (MulAction.fixedBy (BlackSubset n k) (DihedralGroup.r i)) =
      if addOrderOf i ∣ k then (n / addOrderOf i).choose (k / addOrderOf i) else 0 := by
  let d := addOrderOf i
  let H : AddSubgroup (ZMod n) := AddSubgroup.zmultiples i
  let Q := ZMod n ⧸ H
  have hd_pos : 0 < d := by
    change 0 < addOrderOf i
    have : 0 < Fintype.card H := Fintype.card_pos
    have hcard : Nat.card H = d := Nat.card_zmultiples i
    rw [Nat.card_eq_fintype_card] at hcard
    omega
  have hH_card : Fintype.card H = d := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_zmultiples i
  have hQ_card : Fintype.card Q = n / d := by
    have hidx := AddSubgroup.card_mul_index H
    rw [Nat.card_eq_fintype_card, hH_card, Nat.card_eq_fintype_card, ZMod.card] at hidx
    have hQidx : Fintype.card Q = H.index := by
      rw [← Nat.card_eq_fintype_card]
      rfl
    rw [hQidx]
    exact Nat.eq_div_of_mul_eq_right (by omega) hidx
  have hfiber_card : ∀ q : Q, (Finset.univ.filter (fun x : ZMod n => (x : Q) = q)).card = d := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x₀ =>
      have heqv : {x : ZMod n // (x : Q) = (x₀ : Q)} ≃ H :=
        { toFun := fun ⟨x, hx⟩ => ⟨-x₀ + x, QuotientAddGroup.eq.mp hx.symm⟩
          invFun := fun ⟨h, hh⟩ => ⟨x₀ + h, QuotientAddGroup.eq.mpr (by
            simpa [add_comm] using H.neg_mem hh)⟩
          left_inv := fun ⟨x, _⟩ => by ext1; simp
          right_inv := fun ⟨h, _⟩ => by ext1; simp }
      rw [← Fintype.card_coe]
      simpa [hH_card] using Fintype.card_congr heqv
  have hmem_inv : ∀ (S : BlackSubset n k),
      (DihedralGroup.r i • S = S) ↔
        ∀ x y : ZMod n, (x : Q) = (y : Q) → (x ∈ S.1 ↔ y ∈ S.1) := by
    intro S
    have hr_iff : (DihedralGroup.r i • S = S) ↔ ∀ x : ZMod n, x ∈ S.1 ↔ x + i ∈ S.1 := by
      have himg : ∀ x : ZMod n, x ∈ (DihedralGroup.r i • S).1 ↔ x + i ∈ S.1 := by
        intro x
        change x ∈ S.1.image (fun y => y - i) ↔ x + i ∈ S.1
        simp only [Finset.mem_image]
        exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, sub_add_cancel]; exact hy,
          fun hx => ⟨x + i, hx, add_sub_cancel_right x i⟩⟩
      constructor
      · intro h x
        have h1 := congrArg (fun T : BlackSubset n k => x ∈ T.1) h
        exact ((himg x).symm.trans (iff_of_eq h1)).symm
      · intro h
        apply Subtype.ext; ext x
        exact (himg x).trans (h x).symm
    rw [hr_iff]
    constructor
    · intro hstep x y hxy
      rw [QuotientAddGroup.eq] at hxy
      rcases hxy with ⟨m, hm⟩
      have hy : y = x + m • i := by
        have hm' : m • i = -x + y := hm
        calc y = x + (-x + y) := by ring
          _ = x + m • i := by rw [← hm']
      rw [hy]
      clear hm hy
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [add_zsmul, one_zsmul, ← add_assoc]
        exact ih.trans (hstep (x + (k : ℤ) • i))
      | pred k ih =>
        rw [sub_zsmul, one_zsmul]
        have hback := hstep (x + ((-k : ℤ) • i + -i))
        rw [show x + ((-k : ℤ) • i + -i) + i = x + (-k : ℤ) • i by ring] at hback
        exact ih.trans hback.symm
    · intro hq x
      apply hq x (x + i)
      rw [QuotientAddGroup.eq]
      refine ⟨1, ?_⟩
      simp
  have hlift_card : ∀ T : Finset Q,
      (Finset.univ.filter (fun x : ZMod n => (x : Q) ∈ T)).card = T.card * d := by
    intro T
    have hbij : Finset.univ.filter (fun x : ZMod n => (x : Q) ∈ T) =
        T.biUnion (fun q => Finset.univ.filter (fun x : ZMod n => (x : Q) = q)) := by
      ext x; simp
    rw [hbij, Finset.card_biUnion]
    · simp [hfiber_card]
    · intro q₁ _ q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
  by_cases hdk : d ∣ k
  · rw [if_pos hdk]
    have heqv : MulAction.fixedBy (BlackSubset n k) (DihedralGroup.r i) ≃
        {T : Finset Q // T.card = k / d} :=
      { toFun := fun S => ⟨S.1.1.image QuotientAddGroup.mk, by
          have hinv := (hmem_inv S.1).mp S.2
          have hpre : S.1.1 = Finset.univ.filter (fun x : ZMod n => (x : Q) ∈ S.1.1.image QuotientAddGroup.mk) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
            constructor
            · intro hx; exact ⟨x, hx, rfl⟩
            · rintro ⟨y, hy, hyx⟩; exact (hinv y x hyx).mp hy
          have hc := S.1.2
          rw [hpre, hlift_card] at hc
          exact Nat.eq_div_of_mul_eq_left (by omega) hc⟩
        invFun := fun T =>
          let S' : BlackSubset n k := ⟨Finset.univ.filter (fun x : ZMod n => (x : Q) ∈ T.1), by
            rw [hlift_card, T.2]
            exact Nat.div_mul_cancel hdk⟩
          ⟨S', by
            change DihedralGroup.r i • S' = S'
            rw [hmem_inv]
            intro x y hxy
            simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, hxy]⟩
        left_inv := fun S => by
          apply Subtype.ext; apply Subtype.ext
          ext x
          have hinv := (hmem_inv S.1).mp S.2
          simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
          constructor
          · rintro ⟨y, hy, hyx⟩; exact (hinv y x hyx).mp hy
          · intro hx; exact ⟨x, hx, rfl⟩
        right_inv := fun T => by
          apply Subtype.ext
          ext q
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hq
            induction q using QuotientAddGroup.induction_on with
            | H x => exact ⟨x, hq, rfl⟩ }
    rw [Fintype.card_congr heqv]
    have heqv2 : {T : Finset Q // T.card = k / d} ≃ ↥(Finset.powersetCard (k / d) (Finset.univ : Finset Q)) :=
      { toFun := fun T => ⟨T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩⟩
        invFun := fun T => ⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heqv2, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, hQ_card]
  · rw [if_neg hdk]
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun S => ?_⟩
    have hinv := (hmem_inv S.1).mp S.2
    have hpre : S.1.1 = Finset.univ.filter (fun x : ZMod n => (x : Q) ∈ S.1.1.image QuotientAddGroup.mk) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => (hinv y x hyx).mp hy⟩
    have hc := S.1.2
    rw [hpre, hlift_card] at hc
    exact hdk ⟨(S.1.1.image QuotientAddGroup.mk).card, by linarith⟩

private lemma sum_rot_fixedBy (n k : ℕ) [NeZero n] :
    ∑ i : ZMod n, Fintype.card (MulAction.fixedBy (BlackSubset n k) (DihedralGroup.r i)) =
      ∑ d ∈ n.divisors, Nat.totient d * (if d ∣ k then (n / d).choose (k / d) else 0) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hmaps : ∀ i ∈ (Finset.univ : Finset (ZMod n)), addOrderOf i ∈ n.divisors := by
    intro i _
    rw [Nat.mem_divisors]
    refine ⟨?_, NeZero.ne n⟩
    have hcard : Nat.card (AddSubgroup.zmultiples i) = addOrderOf i := Nat.card_zmultiples i
    have hidx := AddSubgroup.card_mul_index (AddSubgroup.zmultiples i)
    rw [hcard, Nat.card_eq_fintype_card, ZMod.card] at hidx
    exact ⟨_, hidx.symm⟩
  have hfib : ∀ i : ZMod n,
      Fintype.card (MulAction.fixedBy (BlackSubset n k) (DihedralGroup.r i)) =
        (fun d => if d ∣ k then (n / d).choose (k / d) else 0) (addOrderOf i) :=
    fun i => rot_fixedBy_card n k i
  rw [Finset.sum_congr rfl (fun i _ => hfib i)]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hconst : ∑ i ∈ Finset.univ.filter (fun i : ZMod n => addOrderOf i = d),
        (if addOrderOf i ∣ k then (n / addOrderOf i).choose (k / addOrderOf i) else 0) =
      ∑ _i ∈ Finset.univ.filter (fun i : ZMod n => addOrderOf i = d),
        (if d ∣ k then (n / d).choose (k / d) else 0) :=
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [hconst, Finset.sum_const, smul_eq_mul]
  congr 1
  -- Count #{i : ZMod n | addOrderOf i = d} = Nat.totient d
  have hcard_eq : ((Finset.univ : Finset (ZMod n)).filter (fun i => addOrderOf i = d)).card =
      ((Finset.range d).filter (Nat.Coprime d)).card := by
    refine Finset.card_bij (fun i _ => i.val / (n / d)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi_ord : n / n.gcd i.val = d := by
        have h1 := ZMod.addOrderOf_coe i.val (NeZero.ne n)
        rw [ZMod.natCast_zmod_val i] at h1
        exact h1.symm.trans hi
      have hgcd : n.gcd i.val = n / d := by
        have hdvd_gcd : n.gcd i.val ∣ n := Nat.gcd_dvd_left n i.val
        have hmul : d * n.gcd i.val = n := by
          rw [← hi_ord, Nat.div_mul_cancel hdvd_gcd]
        exact Nat.eq_div_of_mul_eq_right (by omega) hmul
      have hdvd_i : n / d ∣ i.val := hgcd ▸ Nat.gcd_dvd_right n i.val
      have hil : i.val < n := ZMod.val_lt i
      have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd) hd_pos
      have hmul_eq : n / d * d = n := Nat.div_mul_cancel hd_dvd
      have hc_lt : i.val / (n / d) < d := by
        rw [Nat.div_lt_iff_lt_mul hnd_pos, Nat.mul_comm, hmul_eq]
        exact hil
      have hcop : d.Coprime (i.val / (n / d)) := by
        rcases hdvd_i with ⟨c, hceq⟩
        rw [hceq, Nat.mul_div_right c hnd_pos]
        have hg : n.gcd (n / d * c) = n / d := by rw [← hceq, hgcd]
        conv_lhs at hg => arg 1; rw [← hmul_eq]
        rw [Nat.gcd_mul_left] at hg
        exact Nat.mul_left_cancel hnd_pos (by rw [hg, mul_one])
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, hcop⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hgcd1 : n.gcd i₁.val = n / d := by
        have h1 := ZMod.addOrderOf_coe i₁.val (NeZero.ne n)
        rw [ZMod.natCast_zmod_val i₁] at h1
        have hd1 : n.gcd i₁.val ∣ n := Nat.gcd_dvd_left n i₁.val
        have hmul1 : d * n.gcd i₁.val = n := by
          rw [← hi₁, h1, Nat.div_mul_cancel hd1]
        exact Nat.eq_div_of_mul_eq_right (by omega) hmul1
      have hgcd2 : n.gcd i₂.val = n / d := by
        have h2 := ZMod.addOrderOf_coe i₂.val (NeZero.ne n)
        rw [ZMod.natCast_zmod_val i₂] at h2
        have hd2 : n.gcd i₂.val ∣ n := Nat.gcd_dvd_left n i₂.val
        have hmul2 : d * n.gcd i₂.val = n := by
          rw [← hi₂, h2, Nat.div_mul_cancel hd2]
        exact Nat.eq_div_of_mul_eq_right (by omega) hmul2
      have hd1 : n / d ∣ i₁.val := hgcd1 ▸ Nat.gcd_dvd_right n i₁.val
      have hd2 : n / d ∣ i₂.val := hgcd2 ▸ Nat.gcd_dvd_right n i₂.val
      apply ZMod.val_injective
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_range] at hc
      have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd) hd_pos
      have hmul_eq : n / d * d = n := Nat.div_mul_cancel hd_dvd
      have hval_lt : n / d * c < n := by
        calc n / d * c < n / d * d := Nat.mul_lt_mul_of_pos_left hc.1 hnd_pos
          _ = n := hmul_eq
      refine ⟨((n / d * c : ℕ) : ZMod n), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hdiv_d : n / (n / d) = d := by
          conv_lhs => arg 1; rw [← hmul_eq]
          rw [Nat.mul_div_cancel_left d hnd_pos]
        have hgcd_d : n.gcd (n / d * c) = n / d := by
          conv_lhs => arg 1; rw [← hmul_eq]
          rw [Nat.gcd_mul_left, hc.2.gcd_eq_one, mul_one]
        rw [ZMod.addOrderOf_coe _ (NeZero.ne n), hgcd_d, hdiv_d]
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hval_lt, Nat.mul_div_right c hnd_pos]
  rw [hcard_eq, Nat.totient_eq_card_coprime]

private lemma sr_fixedBy_equiv (n k : ℕ) [NeZero n] (i : ZMod n) :
    let F := Finset.univ.filter (fun x : ZMod n => i - x = x)
    let P := Finset.univ.filter (fun x : ZMod n => x.val < (i - x).val)
    F.card + 2 * P.card = n ∧
      Fintype.card (MulAction.fixedBy (BlackSubset n k) (DihedralGroup.sr i)) =
        ∑ a ∈ Finset.range (F.card + 1),
          if (k - a) % 2 = 0 ∧ a ≤ k then F.card.choose a * P.card.choose ((k - a) / 2) else 0 := by
  intro F P
  let P' := P.image (fun x : ZMod n => i - x)
  have hP'_mem : ∀ x : ZMod n, x ∈ P' ↔ (i - x).val < x.val := by
    intro x
    simp only [P', Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simpa [sub_sub_cancel] using hy
    · intro hx
      refine ⟨i - x, ?_, sub_sub_cancel i x⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [sub_sub_cancel] using hx
  have hP'_card : P'.card = P.card :=
    Finset.card_image_of_injective P (fun x y h => by simpa using congrArg (fun z => i - z) h)
  have hdisjFP : Disjoint F P := by
    rw [Finset.disjoint_left]
    intro x hxF hxP
    simp only [F, P, Finset.mem_filter, Finset.mem_univ, true_and] at hxF hxP
    rw [hxF] at hxP; omega
  have hdisjFP' : Disjoint F P' := by
    rw [Finset.disjoint_left]
    intro x hxF hxP'
    rw [hP'_mem] at hxP'
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hxF
    rw [hxF] at hxP'; omega
  have hdisjPP' : Disjoint P P' := by
    rw [Finset.disjoint_left]
    intro x hxP hxP'
    rw [hP'_mem] at hxP'
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hxP
    omega
  have hunion : F ∪ P ∪ P' = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases lt_trichotomy x.val (i - x).val with hlt | heq | hgt
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ZMod.val_injective n heq).symm⟩))
    · exact Or.inr ((hP'_mem x).mpr hgt)
  have htot : F.card + 2 * P.card = n := by
    have hu := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisjFP', hdisjPP'⟩),
      Finset.card_union_of_disjoint hdisjFP, hP'_card, Finset.card_univ, ZMod.card] at hu
    omega
  refine ⟨htot, ?_⟩
  have hsr_iff : ∀ S : BlackSubset n k,
      (DihedralGroup.sr i • S = S) ↔ ∀ x : ZMod n, x ∈ S.1 ↔ i - x ∈ S.1 := by
    intro S
    have himg : ∀ x : ZMod n, x ∈ (DihedralGroup.sr i • S).1 ↔ i - x ∈ S.1 := by
      intro x
      change x ∈ S.1.image (fun y => i - y) ↔ i - x ∈ S.1
      simp only [Finset.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, sub_sub_cancel]; exact hy,
        fun hx => ⟨i - x, hx, sub_sub_cancel i x⟩⟩
    constructor
    · intro h x
      have h1 := congrArg (fun T : BlackSubset n k => x ∈ T.1) h
      exact ((himg x).symm.trans (iff_of_eq h1)).symm
    · intro h
      apply Subtype.ext; ext x
      exact (himg x).trans (h x).symm
  have hsum_fib : Fintype.card (MulAction.fixedBy (BlackSubset n k) (DihedralGroup.sr i)) =
      ∑ a : Fin (F.card + 1),
        Fintype.card {S : MulAction.fixedBy (BlackSubset n k) (DihedralGroup.sr i) //
          (S.1.1 ∩ F).card = a.1} := by
    let f : MulAction.fixedBy (BlackSubset n k) (DihedralGroup.sr i) → Fin (F.card + 1) := fun S =>
      ⟨(S.1.1 ∩ F).card, Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)⟩
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun a _ =>
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Fin.ext_iff)
  have hsum_range : ∑ a : Fin (F.card + 1),
        Fintype.card {S : MulAction.fixedBy (BlackSubset n k) (DihedralGroup.sr i) //
          (S.1.1 ∩ F).card = a.1} =
      ∑ a ∈ Finset.range (F.card + 1),
        Fintype.card {S : MulAction.fixedBy (BlackSubset n k) (DihedralGroup.sr i) //
          (S.1.1 ∩ F).card = a} :=
    Finset.sum_bij (fun a _ => a.1)
      (fun a _ => Finset.mem_range.mpr a.2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun a ha => ⟨⟨a, Finset.mem_range.mp ha⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => Fintype.card_congr (Equiv.refl _))
  rw [hsum_fib, hsum_range]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  by_cases hcond : (k - a) % 2 = 0 ∧ a ≤ k
  · rw [if_pos hcond]
    have heqv : {S : MulAction.fixedBy (BlackSubset n k) (DihedralGroup.sr i) // (S.1.1 ∩ F).card = a} ≃
        ↥(F.powersetCard a) × ↥(P.powersetCard ((k - a) / 2)) :=
      { toFun := fun ⟨S, ha_eq⟩ =>
          let A := S.1.1 ∩ F
          let B := S.1.1 ∩ P
          have hAS : A ⊆ F := Finset.inter_subset_right
          have hBS : B ⊆ P := Finset.inter_subset_right
          have hB' : (B.image (fun x => i - x)) = S.1.1 ∩ P' := by
            ext x
            dsimp only [B, P']
            simp only [Finset.mem_image, Finset.mem_inter]
            have hinv := (hsr_iff S.1).mp S.2
            constructor
            · rintro ⟨y, ⟨hyS, hyP⟩, rfl⟩
              exact ⟨(hinv y).mp hyS, ⟨y, hyP, rfl⟩⟩
            · rintro ⟨hxS, y, hyP, hyx⟩
              refine ⟨i - x, ⟨(hinv x).mp hxS, ?_⟩, sub_sub_cancel i x⟩
              simpa [← hyx, sub_sub_cancel] using hyP
          have hpart : S.1.1 = A ∪ B ∪ B.image (fun x => i - x) := by
            rw [hB']
            ext x
            have hxU : x ∈ F ∪ P ∪ P' := by rw [hunion]; exact Finset.mem_univ x
            simp only [A, B, Finset.mem_union, Finset.mem_inter] at hxU ⊢
            tauto
          have hcard_eq : k = A.card + 2 * B.card := by
            have hc := S.1.2.symm
            rw [hpart] at hc
            have hd1 : Disjoint A B := Finset.disjoint_of_subset_left hAS (Finset.disjoint_of_subset_right hBS hdisjFP)
            have hd2 : Disjoint (A ∪ B) (B.image (fun x => i - x)) := by
              rw [hB']
              exact Finset.disjoint_union_left.mpr
                ⟨Finset.disjoint_of_subset_left hAS (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisjFP'),
                 Finset.disjoint_of_subset_left hBS (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisjPP')⟩
            have himg_card : (B.image (fun x => i - x)).card = B.card :=
              Finset.card_image_of_injective B (fun x y h => by simpa using congrArg (fun z => i - z) h)
            rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, himg_card] at hc
            omega
          have hb_card : B.card = (k - a) / 2 := by
            rw [ha_eq] at hcard_eq
            omega
          ⟨⟨A, Finset.mem_powersetCard.mpr ⟨hAS, ha_eq⟩⟩,
           ⟨B, Finset.mem_powersetCard.mpr ⟨hBS, hb_card⟩⟩⟩
        invFun := fun ⟨A, B⟩ =>
          have hA := Finset.mem_powersetCard.mp A.2
          have hB := Finset.mem_powersetCard.mp B.2
          have hd1 : Disjoint A.1 B.1 :=
            Finset.disjoint_of_subset_left hA.1 (Finset.disjoint_of_subset_right hB.1 hdisjFP)
          have hB'sub : B.1.image (fun x => i - x) ⊆ P' := Finset.image_subset_image hB.1
          have hd2 : Disjoint (A.1 ∪ B.1) (B.1.image (fun x => i - x)) :=
            Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_of_subset_left hA.1 (Finset.disjoint_of_subset_right hB'sub hdisjFP'),
               Finset.disjoint_of_subset_left hB.1 (Finset.disjoint_of_subset_right hB'sub hdisjPP')⟩
          have himg_card : (B.1.image (fun x => i - x)).card = B.1.card :=
            Finset.card_image_of_injective B.1 (fun x y h => by simpa using congrArg (fun z => i - z) h)
          have hinterA : (A.1 ∪ B.1 ∪ B.1.image (fun x => i - x)) ∩ F = A.1 := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(hxA | hxB) | hxB', hxF⟩
              · exact hxA
              · exfalso; exact Finset.disjoint_left.mp hdisjFP hxF (hB.1 hxB)
              · exfalso; exact Finset.disjoint_left.mp hdisjFP' hxF (hB'sub hxB')
            · intro hxA; exact ⟨Or.inl (Or.inl hxA), hA.1 hxA⟩
          let S' : BlackSubset n k := ⟨A.1 ∪ B.1 ∪ B.1.image (fun x => i - x), by
            rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, himg_card, hA.2, hB.2]
            omega⟩
          ⟨⟨S', by
            change DihedralGroup.sr i • S' = S'
            rw [hsr_iff]
            intro x
            dsimp only [S']
            simp only [Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ((hxA | hxB) | ⟨y, hyB, rfl⟩)
              · have hxF : i - x = x := (Finset.mem_filter.mp (hA.1 hxA)).2
                rw [hxF]; exact Or.inl (Or.inl hxA)
              · exact Or.inr ⟨x, hxB, rfl⟩
              · rw [sub_sub_cancel]; exact Or.inl (Or.inr hyB)
            · rintro ((hxA | hxB) | ⟨y, hyB, hyx⟩)
              · have hxF : i - (i - x) = i - x := (Finset.mem_filter.mp (hA.1 hxA)).2
                rw [sub_sub_cancel] at hxF
                exact Or.inl (Or.inl (hxF ▸ hxA))
              · exact Or.inr ⟨i - x, hxB, sub_sub_cancel i x⟩
              · have hy : y = x := by rw [← sub_sub_cancel i y, hyx, sub_sub_cancel]
                subst hy; exact Or.inl (Or.inr hyB)⟩, by
            dsimp only [S']; rw [hinterA, hA.2]⟩
        left_inv := fun ⟨S, ha_eq⟩ => by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          have hinv := (hsr_iff S.1).mp S.2
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image]
          have hxU : x ∈ F ∪ P ∪ P' := by rw [hunion]; exact Finset.mem_univ x
          simp only [Finset.mem_union] at hxU
          constructor
          · rintro ((⟨hxS, _⟩ | ⟨hxS, _⟩) | ⟨y, ⟨hyS, _⟩, rfl⟩)
            · exact hxS
            · exact hxS
            · exact (hinv y).mp hyS
          · intro hxS
            rcases hxU with (hxF | hxP) | hxP'
            · exact Or.inl (Or.inl ⟨hxS, hxF⟩)
            · exact Or.inl (Or.inr ⟨hxS, hxP⟩)
            · rcases Finset.mem_image.mp hxP' with ⟨y, hyP, rfl⟩
              exact Or.inr ⟨y, ⟨(hinv y).mpr hxS, hyP⟩, rfl⟩
        right_inv := fun ⟨A, B⟩ => by
          have hA := Finset.mem_powersetCard.mp A.2
          have hB := Finset.mem_powersetCard.mp B.2
          have hB'sub : B.1.image (fun x => i - x) ⊆ P' := Finset.image_subset_image hB.1
          have hinterA : (A.1 ∪ B.1 ∪ B.1.image (fun x => i - x)) ∩ F = A.1 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(hxA | hxB) | hxB', hxF⟩
              · exact hxA
              · exfalso; exact Finset.disjoint_left.mp hdisjFP hxF (hB.1 hxB)
              · exfalso; exact Finset.disjoint_left.mp hdisjFP' hxF (hB'sub hxB')
            · intro hxA; exact ⟨Or.inl (Or.inl hxA), hA.1 hxA⟩
          have hinterB : (A.1 ∪ B.1 ∪ B.1.image (fun x => i - x)) ∩ P = B.1 := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨(hxA | hxB) | hxB', hxP⟩
              · exfalso; exact Finset.disjoint_left.mp hdisjFP (hA.1 hxA) hxP
              · exact hxB
              · exfalso; exact Finset.disjoint_left.mp hdisjPP' hxP (hB'sub hxB')
            · intro hxB; exact ⟨Or.inl (Or.inr hxB), hB.1 hxB⟩
          ext <;> dsimp only
          · rw [hinterA]
          · rw [hinterB] }
    rw [Fintype.card_congr heqv, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_powersetCard]
  · rw [if_neg hcond, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨S, ha_eq⟩ => ?_⟩
    let A := S.1.1 ∩ F
    let B := S.1.1 ∩ P
    have hAS : A ⊆ F := Finset.inter_subset_right
    have hBS : B ⊆ P := Finset.inter_subset_right
    have hB' : (B.image (fun x => i - x)) = S.1.1 ∩ P' := by
      ext x; dsimp only [B, P']; simp only [Finset.mem_image, Finset.mem_inter]
      have hinv := (hsr_iff S.1).mp S.2
      constructor
      · rintro ⟨y, ⟨hyS, hyP⟩, rfl⟩; exact ⟨(hinv y).mp hyS, ⟨y, hyP, rfl⟩⟩
      · rintro ⟨hxS, y, hyP, hyx⟩
        refine ⟨i - x, ⟨(hinv x).mp hxS, ?_⟩, sub_sub_cancel i x⟩
        simpa [← hyx, sub_sub_cancel] using hyP
    have hpart : S.1.1 = A ∪ B ∪ B.image (fun x => i - x) := by
      rw [hB']; ext x
      have hxU : x ∈ F ∪ P ∪ P' := by rw [hunion]; exact Finset.mem_univ x
      simp only [A, B, Finset.mem_union, Finset.mem_inter] at hxU ⊢
      tauto
    have hcard_eq : k = A.card + 2 * B.card := by
      have hc := S.1.2.symm
      rw [hpart] at hc
      have hd1 : Disjoint A B := Finset.disjoint_of_subset_left hAS (Finset.disjoint_of_subset_right hBS hdisjFP)
      have hd2 : Disjoint (A ∪ B) (B.image (fun x => i - x)) := by
        rw [hB']
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_left hAS (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisjFP'),
           Finset.disjoint_of_subset_left hBS (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisjPP')⟩
      have himg_card : (B.image (fun x => i - x)).card = B.card :=
        Finset.card_image_of_injective B (fun x y h => by simpa using congrArg (fun z => i - z) h)
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, himg_card] at hc
      omega
    have hAa : A.card = a := ha_eq
    exact hcond ⟨by omega, by omega⟩

private lemma sr_fixedPts_card (n : ℕ) [NeZero n] (i : ZMod n) :
    let F := Finset.univ.filter (fun x : ZMod n => i - x = x)
    (¬ 2 ∣ n → F.card = 1) ∧
    (2 ∣ n → F.card = if 2 ∣ i.val then 2 else 0) := by
  intro F
  have hmem : ∀ x : ZMod n, x ∈ F ↔ 2 * x = i := by
    intro x
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; calc 2 * x = x + x := two_mul x
        _ = x + (i - x) := by conv_lhs => rhs; rw [← h]
        _ = i := add_sub_cancel x i
    · intro h; calc i - x = (2 * x) - x := by rw [h]
        _ = x := by ring
  refine ⟨fun hodd => ?_, fun heven => ?_⟩
  · have h2inv : (2 : ZMod n) * (((n + 1) / 2 : ℕ) : ZMod n) = 1 := by
      have hmul : 2 * ((n + 1) / 2) = n + 1 := by omega
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, hmul, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    have hF_eq : F = {(((n + 1) / 2 : ℕ) : ZMod n) * i} := by
      ext x
      rw [hmem, Finset.mem_singleton]
      constructor
      · intro hx
        calc x = 1 * x := (one_mul x).symm
          _ = ((2 : ZMod n) * (((n + 1) / 2 : ℕ) : ZMod n)) * x := by rw [h2inv]
          _ = (((n + 1) / 2 : ℕ) : ZMod n) * (2 * x) := by ring
          _ = (((n + 1) / 2 : ℕ) : ZMod n) * i := by rw [hx]
      · rintro rfl
        calc 2 * ((((n + 1) / 2 : ℕ) : ZMod n) * i) = ((2 : ZMod n) * (((n + 1) / 2 : ℕ) : ZMod n)) * i := by ring
          _ = i := by rw [h2inv, one_mul]
    rw [hF_eq, Finset.card_singleton]
  · rcases heven with ⟨m, rfl⟩
    have hm_pos : 0 < m := by
      have := NeZero.pos (2 * m); omega
    by_cases h2i : 2 ∣ i.val
    · rw [if_pos h2i]
      rcases h2i with ⟨a, ha⟩
      have ha_lt : a < m := by
        have := ZMod.val_lt i; omega
      have hF_eq : F = {(a : ZMod (2 * m)), ((a + m : ℕ) : ZMod (2 * m))} := by
        ext x
        rw [hmem, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          have hval := congrArg ZMod.val hx
          rw [two_mul x, ZMod.val_add] at hval
          have hxm : x.val < 2 * m := ZMod.val_lt x
          have hmod_cases : (2 * x.val < 2 * m ∧ (x.val + x.val) % (2 * m) = 2 * x.val) ∨
              (2 * m ≤ 2 * x.val ∧ (x.val + x.val) % (2 * m) = 2 * x.val - 2 * m) := by
            by_cases hlt : 2 * x.val < 2 * m
            · left; refine ⟨hlt, ?_⟩; rw [show x.val + x.val = 2 * x.val by omega, Nat.mod_eq_of_lt hlt]
            · right; refine ⟨by omega, ?_⟩; rw [show x.val + x.val = 2 * x.val by omega,
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [ha] at hval
          rcases hmod_cases with ⟨hlt, hm⟩ | ⟨hge, hm⟩
          · rw [hm] at hval
            left; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [hm] at hval
            right; apply ZMod.val_injective; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
        · rintro (rfl | rfl)
          · apply ZMod.val_injective
            simp only [two_mul (a : ZMod (2 * m)), ZMod.val_add, ZMod.val_natCast,
              Nat.mod_eq_of_lt (by omega : a < 2 * m)]
            rw [Nat.mod_eq_of_lt (by omega : a + a < 2 * m)]
            omega
          · apply ZMod.val_injective
            simp only [two_mul ((a + m : ℕ) : ZMod (2 * m)), ZMod.val_add, ZMod.val_natCast,
              Nat.mod_eq_of_lt (by omega : a + m < 2 * m)]
            rw [show (a + m) + (a + m) = 2 * a + (2 * m) * 1 by ring, Nat.add_mul_mod_self_left,
              ha, Nat.mod_eq_of_lt (by omega : 2 * a < 2 * m)]
      rw [hF_eq, Finset.card_pair]
      intro heq
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · rw [if_neg h2i]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hxF
      have hx2 : 2 * x = i := (hmem x).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxF⟩)
      have hval := congrArg ZMod.val hx2
      rw [two_mul x, ZMod.val_add] at hval
      apply h2i
      rw [← hval]
      exact (Nat.dvd_mod_iff (by omega)).mpr ⟨x.val, by omega⟩

private lemma refl_fixedBy_6 (n : ℕ) [NeZero n] :
    ∑ i : ZMod n, Fintype.card (MulAction.fixedBy (BlackSubset n 6) (DihedralGroup.sr i)) =
      n * (n / 2).choose 3 := by
  have hterm : ∀ i : ZMod n,
      Fintype.card (MulAction.fixedBy (BlackSubset n 6) (DihedralGroup.sr i)) = (n / 2).choose 3 := by
    intro i
    obtain ⟨htot, hsum⟩ := sr_fixedBy_equiv n 6 i
    have hf := sr_fixedPts_card n i
    dsimp only at htot hsum hf
    set F := Finset.univ.filter (fun x : ZMod n => i - x = x)
    set P := Finset.univ.filter (fun x : ZMod n => x.val < (i - x).val)
    rw [hsum]
    by_cases h2n : 2 ∣ n
    · have hf2 := hf.2 h2n
      by_cases h2i : 2 ∣ i.val
      · rw [if_pos h2i] at hf2
        rw [hf2] at htot ⊢
        have hP : P.card = n / 2 - 1 := by omega
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        norm_num [hP]
        have hn2 : 1 ≤ n / 2 := by
          rcases h2n with ⟨m, rfl⟩
          have := NeZero.pos (2 * m); omega
        rw [add_comm, ← Nat.choose_succ_succ (n / 2 - 1) 2]
        rw [show (n / 2 - 1).succ = n / 2 by omega, show Nat.succ 2 = 3 by rfl]
      · rw [if_neg h2i] at hf2
        rw [hf2] at htot ⊢
        have hP : P.card = n / 2 := by omega
        simp [hP]
    · have hf1 := hf.1 h2n
      rw [hf1] at htot ⊢
      have hP : P.card = n / 2 := by omega
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [hP]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

private lemma refl_fixedBy_3 (n : ℕ) [NeZero n] :
    ∑ i : ZMod n, Fintype.card (MulAction.fixedBy (BlackSubset n 3) (DihedralGroup.sr i)) =
      n * ((n - 1) / 2) := by
  have hterm : ∀ i : ZMod n,
      Fintype.card (MulAction.fixedBy (BlackSubset n 3) (DihedralGroup.sr i)) =
        if 2 ∣ n then (if 2 ∣ i.val then 2 * (n / 2 - 1) else 0) else (n - 1) / 2 := by
    intro i
    obtain ⟨htot, hsum⟩ := sr_fixedBy_equiv n 3 i
    have hf := sr_fixedPts_card n i
    dsimp only at htot hsum hf
    set F := Finset.univ.filter (fun x : ZMod n => i - x = x)
    set P := Finset.univ.filter (fun x : ZMod n => x.val < (i - x).val)
    rw [hsum]
    by_cases h2n : 2 ∣ n
    · rw [if_pos h2n]
      have hf2 := hf.2 h2n
      by_cases h2i : 2 ∣ i.val
      · rw [if_pos h2i] at hf2 ⊢
        rw [hf2] at htot ⊢
        have hP : P.card = n / 2 - 1 := by omega
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        norm_num [hP]
      · rw [if_neg h2i] at hf2 ⊢
        rw [hf2]
        simp
    · rw [if_neg h2n]
      have hf1 := hf.1 h2n
      rw [hf1] at htot ⊢
      have hP : P.card = (n - 1) / 2 := by omega
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [hP]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  by_cases h2n : 2 ∣ n
  · simp only [if_pos h2n]
    rcases h2n with ⟨m, rfl⟩
    have hm_pos : 0 < m := by have := NeZero.pos (2 * m); omega
    rw [← Finset.sum_filter (p := fun i : ZMod (2 * m) => 2 ∣ i.val)]
    have hcard_even : (Finset.univ.filter (fun i : ZMod (2 * m) => 2 ∣ i.val)).card = m := by
      trans (Finset.univ : Finset (Fin m)).card
      · refine Finset.card_bij (fun (i : ZMod (2 * m)) _ => (⟨i.val / 2, by have := ZMod.val_lt i; omega⟩ : Fin m)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have := ZMod.val_lt i
          exact Finset.mem_univ (⟨i.val / 2, by omega⟩ : Fin m)
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have h1 : (⟨i₁.val / 2, by have := ZMod.val_lt i₁; omega⟩ : Fin m).val =
              (⟨i₂.val / 2, by have := ZMod.val_lt i₂; omega⟩ : Fin m).val := congrArg Fin.val heq
          dsimp only at h1
          apply ZMod.val_injective
          omega
        · intro a _
          refine ⟨((2 * a.1 : ℕ) : ZMod (2 * m)), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := a.2; omega)]
            exact dvd_mul_right 2 a.1
          · apply Fin.ext; dsimp only
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := a.2; omega)]
            omega
      · rw [Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, hcard_even, smul_eq_mul]
    rw [show 2 * m / 2 = m by omega, show (2 * m - 1) / 2 = m - 1 by omega]
    ring
  · simp only [if_neg h2n, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]

private lemma chiralCount_eq_gf_coeff (n k : ℕ) [NeZero n] (hk : k = 3 ∨ k = 6) :
    (chiralCount n k : ℚ) = (gf k PowerSeries.X).coeff n := by
  have hk1 : 1 ≤ k := by omega
  by_cases hlt : n < k
  · rw [gf_X_coeff_lt hlt]
    have hemp : IsEmpty (BlackSubset n k) := by
      refine ⟨fun S => ?_⟩
      have hle : S.1.card ≤ Fintype.card (ZMod n) := Finset.card_le_univ S.1
      rw [ZMod.card, S.2] at hle
      omega
    have hemp_q : IsEmpty (Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n k))) :=
      ⟨fun q => q.inductionOn' fun S => IsEmpty.false S⟩
    have hc0 : chiralCount n k = 0 := by
      dsimp [chiralCount]
      have : IsEmpty {q : Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n k)) //
          HasNoReflection q} := ⟨fun q => hemp_q.false q.1⟩
      exact Fintype.card_eq_zero
    simp [hc0]
  · have hge : k ≤ n := by omega
    rw [gf_X_coeff hk1 hge]
    have hburn := burnside_chiralCount n k
    rw [sum_rot_fixedBy] at hburn
    have hsum_inter : ∑ d ∈ n.divisors, Nat.totient d * (if d ∣ k then (n / d).choose (k / d) else 0) =
        ∑ d ∈ k.divisors, Nat.totient d * (if d ∣ n then (n / d).choose (k / d) else 0) := by
      have h1 : ∀ a ∈ n.divisors, Nat.totient a * (if a ∣ k then (n / a).choose (k / a) else 0) =
          if a ∣ k then Nat.totient a * (n / a).choose (k / a) else 0 := fun a _ => by split_ifs <;> ring
      have h2 : ∀ a ∈ k.divisors, Nat.totient a * (if a ∣ n then (n / a).choose (k / a) else 0) =
          if a ∣ n then Nat.totient a * (n / a).choose (k / a) else 0 := fun a _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← Finset.sum_filter, ← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨⟨hdn, hn0⟩, hdk⟩ => ⟨⟨hdk, by omega⟩, hdn⟩,
        fun ⟨⟨hdk, _⟩, hdn⟩ => ⟨⟨hdn, NeZero.ne n⟩, hdk⟩⟩
    rw [hsum_inter] at hburn
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rcases hk with rfl | rfl
    · rw [refl_fixedBy_3] at hburn
      have hburn_q : (n : ℚ) * ((n - 1) / 2 : ℕ) + 2 * (n : ℚ) * (chiralCount n 3 : ℚ) =
          ∑ d ∈ (3 : ℕ).divisors, (Nat.totient d : ℚ) * (if d ∣ n then (Nat.choose (n / d) (3 / d) : ℚ) else 0) := by
        exact_mod_cast hburn
      have hdiv_eq : ((n - 3) / 2 + 3 / 2) = (n - 1) / 2 := by omega
      have hch1 : Nat.choose ((n - 3) / 2 + 3 / 2) (3 / 2) = (n - 1) / 2 := by
        rw [hdiv_eq, show (3 : ℕ) / 2 = 1 by decide, Nat.choose_one_right]
      rw [hch1]
      linarith [show (chiralCount n 3 : ℚ) =
        (1 / (2 * (n : ℚ))) * (∑ d ∈ (3 : ℕ).divisors,
          (Nat.totient d : ℚ) * (if d ∣ n then (Nat.choose (n / d) (3 / d) : ℚ) else 0)) -
        (1 / 2 : ℚ) * (((n - 1) / 2 : ℕ) : ℚ) by
        field_simp at hburn_q ⊢; linarith]
    · rw [refl_fixedBy_6] at hburn
      have hburn_q : (n : ℚ) * ((n / 2).choose 3 : ℕ) + 2 * (n : ℚ) * (chiralCount n 6 : ℚ) =
          ∑ d ∈ (6 : ℕ).divisors, (Nat.totient d : ℚ) * (if d ∣ n then (Nat.choose (n / d) (6 / d) : ℚ) else 0) := by
        exact_mod_cast hburn
      have hdiv_eq : ((n - 6) / 2 + 6 / 2) = n / 2 := by omega
      rw [hdiv_eq, show (6 : ℕ) / 2 = 3 by decide]
      field_simp at hburn_q ⊢
      linarith

/-! ## Section 3: Chiral periodicity reduction (`k = 6`) -/

private lemma coset1_has_refl {n : ℕ} [NeZero n] {H : AddSubgroup (ZMod n)}
    (S : BlackSubset n 6) (hH : Fintype.card H = 6)
    (hinv : ∀ x y : ZMod n, (x : ZMod n ⧸ H) = (y : ZMod n ⧸ H) → (x ∈ S.1 ↔ y ∈ S.1)) :
    ∃ i : ZMod n, DihedralGroup.sr i • S = S := by
  have hne : S.1.Nonempty := Finset.card_pos.mp (by rw [S.2]; omega)
  obtain ⟨c, hc⟩ := hne
  have hsub : Finset.univ.filter (fun x : ZMod n => (x : ZMod n ⧸ H) = (c : ZMod n ⧸ H)) ⊆ S.1 := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact (hinv c x hx.symm).mp hc
  have hfib_card : (Finset.univ.filter (fun x : ZMod n => (x : ZMod n ⧸ H) = (c : ZMod n ⧸ H))).card = 6 := by
    have heqv : {x : ZMod n // x ∈ Finset.univ.filter (fun x : ZMod n => (x : ZMod n ⧸ H) = (c : ZMod n ⧸ H))} ≃ H :=
      { toFun := fun x => ⟨-c + x.1, by
          rw [← QuotientAddGroup.eq]
          exact (Finset.mem_filter.mp x.2).2.symm⟩
        invFun := fun h => ⟨c + h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [QuotientAddGroup.eq, show -(c + h.1) + c = -h.1 by ring]
          exact H.neg_mem h.2⟩⟩
        left_inv := fun x => by ext; simp
        right_inv := fun h => by ext; simp }
    rw [← Fintype.card_coe, Fintype.card_congr heqv, hH]
  have hSeq : S.1 = Finset.univ.filter (fun x : ZMod n => (x : ZMod n ⧸ H) = (c : ZMod n ⧸ H)) :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [S.2, hfib_card])).symm
  refine ⟨2 * c, ?_⟩
  apply Subtype.ext; ext x
  change x ∈ S.1.image (fun y => 2 * c - y) ↔ x ∈ S.1
  rw [hSeq]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsym : ∀ y : ZMod n, (y : ZMod n ⧸ H) = (c : ZMod n ⧸ H) ↔ ((2 * c - y : ZMod n) : ZMod n ⧸ H) = (c : ZMod n ⧸ H) := by
    intro y
    rw [QuotientAddGroup.eq, QuotientAddGroup.eq]
    have heq : -(2 * c - y) + c = -(-y + c) := by ring
    rw [heq]
    exact (AddSubgroup.neg_mem_iff H).symm
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (hsym y).mp hy
  · intro hx; exact ⟨2 * c - x, (hsym x).mp hx, sub_sub_cancel (2 * c) x⟩

private lemma coset2_has_refl {n : ℕ} [NeZero n] {H : AddSubgroup (ZMod n)}
    (S : BlackSubset n 6) (hH : Fintype.card H = 3)
    (hinv : ∀ x y : ZMod n, (x : ZMod n ⧸ H) = (y : ZMod n ⧸ H) → (x ∈ S.1 ↔ y ∈ S.1)) :
    ∃ i : ZMod n, DihedralGroup.sr i • S = S := by
  have hfib_card : ∀ c : ZMod n, (Finset.univ.filter (fun x : ZMod n => (x : ZMod n ⧸ H) = (c : ZMod n ⧸ H))).card = 3 := by
    intro c
    have heqv : {x : ZMod n // x ∈ Finset.univ.filter (fun x : ZMod n => (x : ZMod n ⧸ H) = (c : ZMod n ⧸ H))} ≃ H :=
      { toFun := fun x => ⟨-c + x.1, by
          rw [← QuotientAddGroup.eq]
          exact (Finset.mem_filter.mp x.2).2.symm⟩
        invFun := fun h => ⟨c + h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [QuotientAddGroup.eq, show -(c + h.1) + c = -h.1 by ring]
          exact H.neg_mem h.2⟩⟩
        left_inv := fun x => by ext; simp
        right_inv := fun h => by ext; simp }
    rw [← Fintype.card_coe, Fintype.card_congr heqv, hH]
  obtain ⟨c₁, hc₁⟩ := Finset.card_pos.mp (by rw [S.2]; omega : 0 < S.1.card)
  let C₁ := Finset.univ.filter (fun x : ZMod n => (x : ZMod n ⧸ H) = (c₁ : ZMod n ⧸ H))
  have hC₁sub : C₁ ⊆ S.1 := fun x hx =>
    (hinv c₁ x (by dsimp only [C₁] at hx; exact (Finset.mem_filter.mp hx).2.symm)).mp hc₁
  have hSdiff : 0 < (S.1 \ C₁).card := by
    rw [Finset.card_sdiff_of_subset hC₁sub, S.2, hfib_card]; omega
  obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp hSdiff
  have hc₂S := (Finset.mem_sdiff.mp hc₂).1
  have hc₂C₁ := (Finset.mem_sdiff.mp hc₂).2
  let C₂ := Finset.univ.filter (fun x : ZMod n => (x : ZMod n ⧸ H) = (c₂ : ZMod n ⧸ H))
  have hC₂sub : C₂ ⊆ S.1 := fun x hx =>
    (hinv c₂ x (by dsimp only [C₂] at hx; exact (Finset.mem_filter.mp hx).2.symm)).mp hc₂S
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    apply hc₂C₁
    simp only [C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2 ⊢
    exact hx2.symm.trans hx1
  have hSeq : S.1 = C₁ ∪ C₂ := by
    refine (Finset.eq_of_subset_of_card_le (Finset.union_subset hC₁sub hC₂sub) ?_).symm
    rw [Finset.card_union_of_disjoint hdisj, hfib_card, hfib_card, S.2]
  refine ⟨c₁ + c₂, ?_⟩
  apply Subtype.ext; ext x
  change x ∈ S.1.image (fun y => (c₁ + c₂) - y) ↔ x ∈ S.1
  rw [hSeq]
  simp only [Finset.mem_image, Finset.mem_union, C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and]
  have hswap1 : ∀ y : ZMod n, (y : ZMod n ⧸ H) = (c₁ : ZMod n ⧸ H) ↔
      ((c₁ + c₂ - y : ZMod n) : ZMod n ⧸ H) = (c₂ : ZMod n ⧸ H) := by
    intro y
    rw [QuotientAddGroup.eq, QuotientAddGroup.eq]
    have heq : -(c₁ + c₂ - y) + c₂ = -(-y + c₁) := by ring
    rw [heq]; exact (AddSubgroup.neg_mem_iff H).symm
  have hswap2 : ∀ y : ZMod n, (y : ZMod n ⧸ H) = (c₂ : ZMod n ⧸ H) ↔
      ((c₁ + c₂ - y : ZMod n) : ZMod n ⧸ H) = (c₁ : ZMod n ⧸ H) := by
    intro y
    rw [QuotientAddGroup.eq, QuotientAddGroup.eq]
    have heq : -(c₁ + c₂ - y) + c₁ = -(-y + c₂) := by ring
    rw [heq]; exact (AddSubgroup.neg_mem_iff H).symm
  constructor
  · rintro ⟨y, hy1 | hy2, rfl⟩
    · exact Or.inr ((hswap1 y).mp hy1)
    · exact Or.inl ((hswap2 y).mp hy2)
  · rintro (hx1 | hx2)
    · exact ⟨c₁ + c₂ - x, Or.inr ((hswap2 (c₁ + c₂ - x)).mpr (by simpa [sub_sub_cancel] using hx1)),
        sub_sub_cancel (c₁ + c₂) x⟩
    · exact ⟨c₁ + c₂ - x, Or.inl ((hswap1 (c₁ + c₂ - x)).mpr (by simpa [sub_sub_cancel] using hx2)),
        sub_sub_cancel (c₁ + c₂) x⟩

private lemma chiral_nonaperiodic_implies_half {n : ℕ} [NeZero n] (S : BlackSubset n 6)
    (hnr : ∀ i : ZMod n, DihedralGroup.sr i • S ≠ S)
    (hnap : ∃ i : ZMod n, i ≠ 0 ∧ DihedralGroup.r i • S = S) :
    2 ∣ n ∧ DihedralGroup.r ((n / 2 : ℕ) : ZMod n) • S = S := by
  let H : AddSubgroup (ZMod n) :=
    { carrier := {j : ZMod n | DihedralGroup.r j • S = S}
      zero_mem' := one_smul (DihedralGroup n) S
      add_mem' := fun {a b} ha hb => by
        show DihedralGroup.r (a + b) • S = S
        rw [← DihedralGroup.r_mul_r, mul_smul, hb, ha]
      neg_mem' := fun {a} ha => by
        show DihedralGroup.r (-a) • S = S
        have hinv : DihedralGroup.r (-a) = (DihedralGroup.r a)⁻¹ := rfl
        rw [hinv]
        exact inv_smul_eq_iff.mpr ha.symm }
  rcases hnap with ⟨i₀, hi0_ne, hi0_mem⟩
  have hH_gt1 : 1 < Fintype.card H := by
    refine Fintype.one_lt_card_iff.mpr ⟨⟨0, H.zero_mem⟩, ⟨i₀, hi0_mem⟩, ?_⟩
    intro h; exact hi0_ne (congrArg Subtype.val h).symm
  have hH_dvd_n : Fintype.card H ∣ n := by
    have hidx := AddSubgroup.card_mul_index H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card] at hidx
    exact ⟨H.index, hidx.symm⟩
  have hinv : ∀ x y : ZMod n, (x : ZMod n ⧸ H) = (y : ZMod n ⧸ H) → (x ∈ S.1 ↔ y ∈ S.1) := by
    intro x y hxy
    rw [QuotientAddGroup.eq] at hxy
    have hmem : DihedralGroup.r (-x + y) • S = S := hxy
    have hy : y = x + (-x + y) := by ring
    rw [hy]
    have himg : ∀ z : ZMod n, DihedralGroup.r z • S = S → ∀ w : ZMod n, w ∈ S.1 ↔ w + z ∈ S.1 := by
      intro z hz w
      have h' : w ∈ (DihedralGroup.r z • S).1 ↔ w ∈ S.1 := by rw [hz]
      change w ∈ S.1.image (fun u => u - z) ↔ w ∈ S.1 at h'
      simp only [Finset.mem_image] at h'
      have him : (∃ u ∈ S.1, u - z = w) ↔ w + z ∈ S.1 :=
        ⟨fun ⟨u, hu, huw⟩ => by rw [← huw, sub_add_cancel]; exact hu,
         fun hw => ⟨w + z, hw, add_sub_cancel_right w z⟩⟩
      rw [← him, h']
    exact himg (-x + y) hmem x
  have hfib_card : ∀ q : ZMod n ⧸ H,
      (Finset.univ.filter (fun x : ZMod n => (x : ZMod n ⧸ H) = q)).card = Fintype.card H := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      have heqv : {y : ZMod n // y ∈ Finset.univ.filter (fun y : ZMod n => (y : ZMod n ⧸ H) = (x : ZMod n ⧸ H))} ≃ H :=
        ⟨fun y => ⟨-x + y.1, by rw [← QuotientAddGroup.eq]; exact (Finset.mem_filter.mp y.2).2.symm⟩,
         fun h => ⟨x + h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
           rw [QuotientAddGroup.eq, show -(x + h.1) + x = -h.1 by ring]
           exact H.neg_mem h.2⟩⟩,
         fun y => by ext; simp, fun h => by ext; simp⟩
      rw [← Fintype.card_coe]
      exact Fintype.card_congr heqv
  have hH_dvd_6 : Fintype.card H ∣ 6 := by
    let T : Finset (ZMod n ⧸ H) := S.1.image QuotientAddGroup.mk
    have hpre : S.1 = T.biUnion (fun q => Finset.univ.filter (fun x : ZMod n => (x : ZMod n ⧸ H) = q)) := by
      ext x
      simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx; exact ⟨(x : ZMod n ⧸ H), ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨q, ⟨y, hy, rfl⟩, hxy⟩; exact (hinv y x hxy.symm).mp hy
    have hc := S.2
    rw [hpre, Finset.card_biUnion] at hc
    · simp only [hfib_card, Finset.sum_const, smul_eq_mul] at hc
      exact ⟨T.card, by linarith⟩
    · intro q₁ _ q₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)
  have hH_le6 : Fintype.card H ≤ 6 := Nat.le_of_dvd (by decide) hH_dvd_6
  have hH_ne6 : Fintype.card H ≠ 6 := by
    intro h6
    obtain ⟨j, hj⟩ := coset1_has_refl S h6 hinv
    exact hnr j hj
  have hH_ne3 : Fintype.card H ≠ 3 := by
    intro h3
    obtain ⟨j, hj⟩ := coset2_has_refl S h3 hinv
    exact hnr j hj
  have hH_eq2 : Fintype.card H = 2 := by
    rcases hH_dvd_6 with ⟨t, ht⟩
    have ht_le : t ≤ 6 := by nlinarith
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h2n : 2 ∣ n := hH_eq2 ▸ hH_dvd_n
  refine ⟨h2n, ?_⟩
  obtain ⟨⟨h, hh_mem⟩, hne0⟩ := Fintype.exists_ne_of_one_lt_card hH_gt1 ⟨0, H.zero_mem⟩
  have hne0' : h ≠ 0 := fun h0 => hne0 (Subtype.ext h0)
  have h2h : (2 : ℕ) • h = 0 := by
    have hord : addOrderOf (⟨h, hh_mem⟩ : H) ∣ Fintype.card H := addOrderOf_dvd_card
    rw [hH_eq2] at hord
    have h1 : (2 : ℕ) • (⟨h, hh_mem⟩ : H) = 0 := by
      rcases hord with ⟨k, hk⟩
      have hpow := addOrderOf_nsmul_eq_zero (⟨h, hh_mem⟩ : H)
      rw [hk, mul_nsmul, hpow, smul_zero]
    exact congrArg Subtype.val h1
  have hval_eq : h = ((n / 2 : ℕ) : ZMod n) := by
    rcases h2n with ⟨m, rfl⟩
    rw [Nat.mul_div_right m (by decide : 0 < 2)]
    have hval := congrArg ZMod.val h2h
    rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, ZMod.val_zero] at hval
    have hvlt : h.val < 2 * m := ZMod.val_lt h
    have hvpos : 0 < h.val := by
      by_contra h0
      apply hne0'
      apply ZMod.val_injective
      rw [ZMod.val_zero]
      omega
    have hdvd : 2 * m ∣ 2 * h.val := Nat.dvd_of_mod_eq_zero hval
    rcases hdvd with ⟨q, hq⟩
    have hq1 : q = 1 := by nlinarith
    rw [hq1, mul_one] at hq
    have hvm : h.val = m := by omega
    apply ZMod.val_injective
    rw [hvm, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := NeZero.pos (2 * m); omega)]
  rw [← hval_eq]
  exact hh_mem

private noncomputable def castDihedral (m : ℕ) : DihedralGroup (2 * m) →* DihedralGroup m where
  toFun
    | DihedralGroup.r i => DihedralGroup.r (ZMod.castHom (dvd_mul_left m 2) (ZMod m) i)
    | DihedralGroup.sr i => DihedralGroup.sr (ZMod.castHom (dvd_mul_left m 2) (ZMod m) i)
  map_one' := by
    change DihedralGroup.r (ZMod.castHom (dvd_mul_left m 2) (ZMod m) 0) = DihedralGroup.r 0
    simp
  map_mul' g₁ g₂ := by
    cases g₁ <;> cases g₂ <;> simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
      DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]

private lemma chiralCount_eq_of_eq {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (h : n₁ = n₂) (k : ℕ) :
    chiralCount n₁ k = chiralCount n₂ k := by
  subst h
  rfl

private lemma chiralCount_6_split (n : ℕ) [NeZero n] :
    chiralCount n 6 = a n + if hn2 : 2 ∣ n then
      letI : NeZero (n / 2) := ⟨by rcases hn2 with ⟨m, rfl⟩; have := NeZero.pos (2 * m); omega⟩
      chiralCount (n / 2) 3
    else 0 := by
  have ha_eq : a n = Fintype.card {q : Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n 6)) //
      IsAperiodicOrbit q ∧ HasNoReflection q} := by
    simp only [a, dif_neg (NeZero.ne n), Nat.card_eq_fintype_card]
  rw [ha_eq]
  have hsplit : chiralCount n 6 =
      Fintype.card {q : Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n 6)) //
        IsAperiodicOrbit q ∧ HasNoReflection q} +
      Fintype.card {q : Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n 6)) //
        ¬ IsAperiodicOrbit q ∧ HasNoReflection q} := by
    dsimp [chiralCount]
    have hsum : ∑ q : Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n 6)),
          (if HasNoReflection q then 1 else 0) =
        ∑ q : Quotient (MulAction.orbitRel (DihedralGroup n) (BlackSubset n 6)),
          ((if IsAperiodicOrbit q ∧ HasNoReflection q then 1 else 0) +
          (if ¬ IsAperiodicOrbit q ∧ HasNoReflection q then 1 else 0)) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases ha : IsAperiodicOrbit q <;> by_cases hnr : HasNoReflection q <;> simp [ha, hnr]
    rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
    simp only [Finset.card_filter]
    rw [hsum, Finset.sum_add_distrib]
  rw [hsplit]
  congr 1
  by_cases hn2 : 2 ∣ n
  · rw [dif_pos hn2]
    rcases hn2 with ⟨m, rfl⟩
    have hm_pos : 0 < m := by have := NeZero.pos (2 * m); omega
    have : NeZero m := ⟨by omega⟩
    have : NeZero ((2 * m) / 2) := ⟨by omega⟩
    have hdiv_m : (2 * m) / 2 = m := Nat.mul_div_right m (by decide : 0 < 2)
    rw [chiralCount_eq_of_eq hdiv_m 3]
    let π : ZMod (2 * m) →+* ZMod m := ZMod.castHom (dvd_mul_left m 2) (ZMod m)
    have hπ_val : ∀ x : ZMod (2 * m), (π x).val = x.val % m := by
      intro x
      have hx : x = ((x.val : ℕ) : ZMod (2 * m)) := (ZMod.natCast_zmod_val x).symm
      conv_lhs => rw [hx]
      rw [map_natCast, ZMod.val_natCast]
    have hπ_m : π (m : ZMod (2 * m)) = 0 := by
      rw [map_natCast, ZMod.natCast_self]
    have hπ_surj : Function.Surjective π := by
      intro y
      refine ⟨(y.val : ZMod (2 * m)), ?_⟩
      have hylt : y.val < m := ZMod.val_lt y
      apply ZMod.val_injective
      rw [hπ_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : y.val < 2 * m),
        Nat.mod_eq_of_lt hylt]
    have hπ_fib : ∀ y : ZMod m,
        (Finset.univ.filter (fun x : ZMod (2 * m) => π x = y)).card = 2 := by
      intro y
      have hylt : y.val < m := ZMod.val_lt y
      have heq : Finset.univ.filter (fun x : ZMod (2 * m) => π x = y) =
          {(y.val : ZMod (2 * m)), ((y.val + m : ℕ) : ZMod (2 * m))} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          have hv : x.val % m = y.val := by
            rw [← hπ_val x, hx]
          have hxlt : x.val < 2 * m := ZMod.val_lt x
          have hdiv_lt : x.val / m < 2 := Nat.div_lt_of_lt_mul (by omega : x.val < m * 2)
          have hdecomp : x.val = m * (x.val / m) + x.val % m := (Nat.div_add_mod x.val m).symm
          have hq : x.val / m = 0 ∨ x.val / m = 1 := lt_two_eq (x.val / m) hdiv_lt
          rcases hq with hq0 | hq1
          · left
            apply ZMod.val_injective
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : y.val < 2 * m)]
            rw [hq0, mul_zero, zero_add, hv] at hdecomp
            exact hdecomp
          · right
            apply ZMod.val_injective
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : y.val + m < 2 * m)]
            rw [hq1, mul_one, hv, add_comm] at hdecomp
            exact hdecomp
        · rintro (rfl | rfl)
          · apply ZMod.val_injective
            rw [hπ_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : y.val < 2 * m),
              Nat.mod_eq_of_lt hylt]
          · rw [Nat.cast_add, map_add, hπ_m, add_zero]
            apply ZMod.val_injective
            rw [hπ_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : y.val < 2 * m),
              Nat.mod_eq_of_lt hylt]
      have hne : (y.val : ZMod (2 * m)) ≠ ((y.val + m : ℕ) : ZMod (2 * m)) := by
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega : y.val < 2 * m),
          Nat.mod_eq_of_lt (by omega : y.val + m < 2 * m)] at hv
        omega
      rw [heq, Finset.card_pair hne]
    let liftT : BlackSubset m 3 → BlackSubset (2 * m) 6 := fun T =>
      ⟨Finset.univ.filter (fun x : ZMod (2 * m) => π x ∈ T.1), by
        have hbi : Finset.univ.filter (fun x : ZMod (2 * m) => π x ∈ T.1) =
            T.1.biUnion (fun y => Finset.univ.filter (fun x : ZMod (2 * m) => π x = y)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          exact ⟨fun hx => ⟨π x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ => hxy ▸ hy⟩
        rw [hbi, Finset.card_biUnion]
        · simp only [hπ_fib, Finset.sum_const, smul_eq_mul, T.2]
        · intro y₁ _ y₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          exact hne (hx1.symm.trans hx2)⟩
    have hπ_act : ∀ (g : DihedralGroup (2 * m)) (x : ZMod (2 * m)),
        π (dihedralActZMod (2 * m) g x) = dihedralActZMod m (castDihedral m g) (π x) := by
      intro g x
      cases g with
      | r i => simp [dihedralActZMod, castDihedral, π, map_sub]
      | sr i => simp [dihedralActZMod, castDihedral, π, map_sub]
    have hcast_surj : Function.Surjective (castDihedral m) := by
      intro g
      cases g with
      | r i =>
        obtain ⟨i', hi'⟩ := hπ_surj i
        exact ⟨DihedralGroup.r i', by dsimp [castDihedral]; rw [← hi']; rfl⟩
      | sr i =>
        obtain ⟨i', hi'⟩ := hπ_surj i
        exact ⟨DihedralGroup.sr i', by dsimp [castDihedral]; rw [← hi']; rfl⟩
    have hlift_smul : ∀ (g : DihedralGroup (2 * m)) (T : BlackSubset m 3),
        g • liftT T = liftT (castDihedral m g • T) := by
      intro g T
      apply Subtype.ext; ext x
      change x ∈ (g • liftT T).1 ↔ x ∈ (liftT (castDihedral m g • T)).1
      rw [smul_blackSubset_mem]
      dsimp only [liftT]
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      have hact : g⁻¹ • x = dihedralActZMod (2 * m) g⁻¹ x := rfl
      rw [hact, hπ_act g⁻¹ x, map_inv]
      change (castDihedral m g)⁻¹ • π x ∈ T.1 ↔ π x ∈ (castDihedral m g • T).1
      rw [smul_blackSubset_mem]
    have hlift_inj : Function.Injective liftT := by
      intro T₁ T₂ h
      apply Subtype.ext; ext y
      obtain ⟨x, rfl⟩ := hπ_surj y
      have := congrArg (fun S : BlackSubset (2 * m) 6 => x ∈ S.1) h
      simpa [liftT] using this
    have hlift_nr : ∀ T : BlackSubset m 3,
        HasNoReflection (⟦liftT T⟧ : Quotient (MulAction.orbitRel (DihedralGroup (2 * m)) (BlackSubset (2 * m) 6))) ↔
          HasNoReflection (⟦T⟧ : Quotient (MulAction.orbitRel (DihedralGroup m) (BlackSubset m 3))) := by
      intro T
      rw [hasNoReflection_iff (liftT T), hasNoReflection_iff T]
      constructor
      · intro h j hjt
        obtain ⟨j', hj'⟩ := hπ_surj j
        apply h j'
        rw [hlift_smul, show castDihedral m (DihedralGroup.sr j') = DihedralGroup.sr j by
          dsimp [castDihedral]; rw [← hj']; rfl]
        exact congrArg liftT hjt
      · intro h j' hj'
        apply h (π j')
        have := hj'
        rw [hlift_smul] at this
        exact hlift_inj this
    have hlift_nap : ∀ T : BlackSubset m 3,
        ¬ IsAperiodicOrbit (⟦liftT T⟧ : Quotient (MulAction.orbitRel (DihedralGroup (2 * m)) (BlackSubset (2 * m) 6))) := by
      intro T h
      have h0 := (isAperiodic_iff (liftT T)).mp h (m : ZMod (2 * m))
      have hm_ne : (m : ZMod (2 * m)) ≠ 0 := by
        intro h0m
        have hv := congrArg ZMod.val h0m
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : m < 2 * m), ZMod.val_zero] at hv
        omega
      exact h0 hm_ne (by
        rw [hlift_smul, show castDihedral m (DihedralGroup.r (m : ZMod (2 * m))) = 1 by
          change DihedralGroup.r (π (m : ZMod (2 * m))) = DihedralGroup.r 0
          rw [hπ_m], one_smul])
    have hsurj_lift : ∀ S : BlackSubset (2 * m) 6,
        DihedralGroup.r (m : ZMod (2 * m)) • S = S → ∃ T : BlackSubset m 3, liftT T = S := by
      intro S hmS
      have hinv_m : ∀ x : ZMod (2 * m), x ∈ S.1 ↔ x + (m : ZMod (2 * m)) ∈ S.1 := by
        intro x
        have h1 : x ∈ (DihedralGroup.r (m : ZMod (2 * m)) • S).1 ↔ x ∈ S.1 := by rw [hmS]
        rw [smul_blackSubset_mem] at h1
        have hinv : (DihedralGroup.r (m : ZMod (2 * m)))⁻¹ • x = x + (m : ZMod (2 * m)) := by
          change dihedralActZMod (2 * m) (DihedralGroup.r (-(m : ZMod (2 * m)))) x = x + (m : ZMod (2 * m))
          simp [dihedralActZMod]
        rw [hinv] at h1
        exact h1.symm
      have hπ_in : ∀ x : ZMod (2 * m), x ∈ S.1 ↔ ∃ x' ∈ S.1, π x' = π x := by
        intro x
        constructor
        · intro hx; exact ⟨x, hx, rfl⟩
        · rintro ⟨x', hx', hxx'⟩
          have hsub : π (x - x') = 0 := by rw [map_sub, hxx', sub_self]
          have hdiff : x - x' = 0 ∨ x - x' = (m : ZMod (2 * m)) := by
            have hd := hπ_val (x - x')
            rw [hsub, ZMod.val_zero] at hd
            have hlt : (x - x').val < 2 * m := ZMod.val_lt (x - x')
            have hdiv_lt : (x - x').val / m < 2 := Nat.div_lt_of_lt_mul (by omega : (x - x').val < m * 2)
            have hdec : (x - x').val = m * ((x - x').val / m) + (x - x').val % m :=
              (Nat.div_add_mod (x - x').val m).symm
            have hq : (x - x').val / m = 0 ∨ (x - x').val / m = 1 :=
              lt_two_eq ((x - x').val / m) hdiv_lt
            rcases hq with hq0 | hq1
            · left; apply ZMod.val_injective; rw [ZMod.val_zero]
              rw [hq0, mul_zero, zero_add, ← hd] at hdec; exact hdec
            · right; apply ZMod.val_injective
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : m < 2 * m)]
              rw [hq1, mul_one, ← hd, add_zero] at hdec; exact hdec
          rcases hdiff with hd0 | hdm
          · have : x = x' := sub_eq_zero.mp hd0
            exact this ▸ hx'
          · have : x = x' + (m : ZMod (2 * m)) := by
              rw [add_comm]
              exact sub_eq_iff_eq_add.mp hdm
            exact this ▸ (hinv_m x').mp hx'
      have hbi_S : S.1 = (S.1.image π).biUnion
          (fun y => Finset.univ.filter (fun x : ZMod (2 * m) => π x = y)) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hπ_in x]
        constructor
        · rintro ⟨x', hx', hxx'⟩; exact ⟨π x', ⟨x', hx', rfl⟩, hxx'.symm⟩
        · rintro ⟨y, ⟨x', hx', rfl⟩, hyx⟩; exact ⟨x', hx', hyx.symm⟩
      have hcard_img : (S.1.image π).card = 3 := by
        have h6 : S.1.card = 6 := S.2
        rw [hbi_S, Finset.card_biUnion] at h6
        · simp only [hπ_fib, Finset.sum_const, smul_eq_mul] at h6
          omega
        · intro y₁ _ y₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          exact hne (hx1.symm.trans hx2)
      refine ⟨⟨S.1.image π, hcard_img⟩, ?_⟩
      apply Subtype.ext; ext x
      simp only [liftT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact (hπ_in x).symm
    let Q6 := Quotient (MulAction.orbitRel (DihedralGroup (2 * m)) (BlackSubset (2 * m) 6))
    let Q3 := Quotient (MulAction.orbitRel (DihedralGroup m) (BlackSubset m 3))
    let liftQ : Q3 → Q6 := Quotient.lift (fun T => ⟦liftT T⟧) (by
      intro T₁ T₂ hrel
      rw [Quotient.eq]
      obtain ⟨g, hg⟩ := hrel
      change g • T₂ = T₁ at hg
      obtain ⟨g', rfl⟩ := hcast_surj g
      refine ⟨g', ?_⟩
      change g' • liftT T₂ = liftT T₁
      rw [hlift_smul, hg])
    have hbij : Function.Bijective (fun q : {q' : Q3 // HasNoReflection q'} =>
        (⟨liftQ q.1, by
          rcases q with ⟨q', hnr'⟩
          induction q' using Quotient.inductionOn' with
          | h T => exact ⟨hlift_nap T, (hlift_nr T).mpr hnr'⟩⟩ :
          {q : Q6 // ¬ IsAperiodicOrbit q ∧ HasNoReflection q})) := by
      constructor
      · rintro ⟨q₁, hnr₁⟩ ⟨q₂, hnr₂⟩ heq
        ext1
        induction q₁ using Quotient.inductionOn' with
        | h T₁ =>
          induction q₂ using Quotient.inductionOn' with
          | h T₂ =>
            have hq : (⟦liftT T₁⟧ : Q6) = ⟦liftT T₂⟧ := congrArg Subtype.val heq
            rw [Quotient.eq] at hq ⊢
            obtain ⟨g, hg⟩ := hq
            change g • liftT T₂ = liftT T₁ at hg
            rw [hlift_smul] at hg
            exact ⟨castDihedral m g, hlift_inj hg⟩
      · rintro ⟨q, hnap, hnr⟩
        induction q using Quotient.inductionOn' with
        | h S =>
          have hnap' : ∃ i : ZMod (2 * m), i ≠ 0 ∧ DihedralGroup.r i • S = S := by
            by_contra hnone
            push Not at hnone
            exact hnap ((isAperiodic_iff S).mpr hnone)
          have hnr' := (hasNoReflection_iff S).mp hnr
          have hhalf := (chiral_nonaperiodic_implies_half S hnr' hnap').2
          rw [Nat.mul_div_right m (by decide : 0 < 2)] at hhalf
          obtain ⟨T, rfl⟩ := hsurj_lift S hhalf
          refine ⟨⟨⟦T⟧, (hlift_nr T).mp hnr⟩, rfl⟩
    dsimp only [chiralCount]
    exact (Fintype.card_of_bijective hbij).symm
  · rw [dif_neg hn2]
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨q, hnap, hnr⟩ => ?_⟩
    induction q using Quotient.inductionOn' with
    | h S =>
      have hnap' : ∃ i : ZMod n, i ≠ 0 ∧ DihedralGroup.r i • S = S := by
        by_contra hnone
        push Not at hnone
        exact hnap ((isAperiodic_iff S).mpr hnone)
      have hnr' := (hasNoReflection_iff S).mp hnr
      exact hn2 (chiral_nonaperiodic_implies_half S hnr' hnap').1

private lemma main_proof : ∀ n : ℕ,
    (a n : ℚ) = (gf 6 PowerSeries.X - gf 3 (PowerSeries.X ^ 2)).coeff n := by
  intro n
  rw [map_sub, gf_X_sq_coeff (by decide : 1 ≤ 3)]
  rcases n with _ | n'
  · dsimp [a]
    rw [gf_X_coeff_lt (by decide : 0 < 6), gf_X_coeff_lt (by decide : 0 < 3), sub_zero]
  · have : NeZero (n' + 1) := ⟨Nat.succ_ne_zero n'⟩
    have hsplit := chiralCount_6_split (n' + 1)
    have h6 := chiralCount_eq_gf_coeff (n' + 1) 6 (Or.inr rfl)
    by_cases hn2 : 2 ∣ n' + 1
    · rw [dif_pos hn2] at hsplit
      rw [if_pos hn2]
      have : NeZero ((n' + 1) / 2) := ⟨by rcases hn2 with ⟨m, hm⟩; rw [hm]; omega⟩
      have h3 := chiralCount_eq_gf_coeff ((n' + 1) / 2) 3 (Or.inl rfl)
      have hsplit_q : (chiralCount (n' + 1) 6 : ℚ) = (a (n' + 1) : ℚ) + (chiralCount ((n' + 1) / 2) 3 : ℚ) := by
        exact_mod_cast hsplit
      linarith
    · rw [dif_neg hn2, add_zero] at hsplit
      rw [if_neg hn2, ← hsplit, h6, sub_zero]

end OMA.Proof_oeis_a032247

theorem OMA.solution : type_of% @OMA.S_oeis_a032247.main :=
  OMA.Proof_oeis_a032247.main_proof



