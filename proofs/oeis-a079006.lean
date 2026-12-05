import OMAStatements.S_oeis_a079006

open OMA.S_oeis_a079006

namespace A079006Proof

open PowerSeries
open Classical

/-! ## Part 1: Properties of `substPow` and `eqMod` -/

lemma coeff_substPow (s : ℕ) (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (substPow s f) =
      if s ∣ n then PowerSeries.coeff (n / s) f else 0 := by
  simp [substPow]

lemma coeff_substPow_mul (s : ℕ) (hs : 0 < s) (f : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.coeff (s * m) (substPow s f) = PowerSeries.coeff m f := by
  rw [coeff_substPow, if_pos (dvd_mul_right s m), Nat.mul_div_cancel_left m hs]

lemma constantCoeff_substPow (s : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.constantCoeff (substPow s f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_substPow]
  simp

lemma substPow_one (s : ℕ) (hs : 0 < s) : substPow s (1 : PowerSeries ℤ) = 1 := by
  ext n
  rw [coeff_substPow, PowerSeries.coeff_one, PowerSeries.coeff_one]
  by_cases h0 : n = 0
  · subst h0; simp
  · rw [if_neg h0]
    split_ifs with hd hdiv
    · rcases hd with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k hs] at hdiv
      subst hdiv; simp at h0
    · rfl
    · rfl

lemma substPow_add (s : ℕ) (f g : PowerSeries ℤ) :
    substPow s (f + g) = substPow s f + substPow s g := by
  ext n
  simp only [map_add, coeff_substPow]
  split_ifs <;> ring

lemma substPow_mul (s : ℕ) (hs : 0 < s) (f g : PowerSeries ℤ) :
    substPow s (f * g) = substPow s f * substPow s g := by
  ext n
  rw [coeff_substPow, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  by_cases hdiv : s ∣ n
  · rw [if_pos hdiv]
    rcases hdiv with ⟨m, rfl⟩
    rw [Nat.mul_div_cancel_left m hs]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i f * PowerSeries.coeff j g)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (substPow s f) * PowerSeries.coeff j (substPow s g))]
    have hfilt :
        ∑ x ∈ Finset.range (s * m + 1),
            PowerSeries.coeff x (substPow s f) *
              PowerSeries.coeff (s * m - x) (substPow s g) =
          ∑ x ∈ (Finset.range (s * m + 1)).filter (fun x => s ∣ x),
            PowerSeries.coeff x (substPow s f) *
              PowerSeries.coeff (s * m - x) (substPow s g) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro x _
      by_cases hx : s ∣ x
      · rw [if_pos hx]
      · rw [if_neg hx, coeff_substPow, if_neg hx, zero_mul]
    rw [hfilt]
    refine Finset.sum_bij (fun k _ => s * k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by nlinarith, dvd_mul_right s k⟩
    · intro k1 _ k2 _ h
      exact Nat.eq_of_mul_eq_mul_left hs h
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      rcases hx.2 with ⟨k, rfl⟩
      refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
      have : s * k ≤ s * m := Nat.le_of_lt_succ hx.1
      have : k ≤ m := Nat.le_of_mul_le_mul_left this hs
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      have hsub : s * m - s * k = s * (m - k) := (Nat.mul_sub s m k).symm
      rw [hsub, coeff_substPow_mul s hs, coeff_substPow_mul s hs]
  · rw [if_neg hdiv]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (substPow s f) * PowerSeries.coeff j (substPow s g))]
    symm
    refine Finset.sum_eq_zero ?_
    intro x hx
    rw [Finset.mem_range] at hx
    by_cases h1 : s ∣ x
    · have h2 : ¬ s ∣ n - x := by
        intro h2
        have hsum : x + (n - x) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ hx)
        exact hdiv (hsum ▸ dvd_add h1 h2)
      rw [coeff_substPow s g (n - x), if_neg h2, mul_zero]
    · rw [coeff_substPow, if_neg h1, zero_mul]

lemma substPow_comp (s t : ℕ) (hs : 0 < s) (ht : 0 < t) (f : PowerSeries ℤ) :
    substPow s (substPow t f) = substPow (s * t) f := by
  ext n
  simp only [coeff_substPow]
  by_cases hst : s * t ∣ n
  · rcases hst with ⟨m, rfl⟩
    have hs' : s ∣ s * t * m := ⟨t * m, by ring⟩
    have ht' : t ∣ s * t * m / s := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ hs]
      exact dvd_mul_right t m
    rw [if_pos hs', if_pos ht', if_pos (dvd_mul_right (s * t) m)]
    rw [mul_assoc, Nat.mul_div_cancel_left _ hs, Nat.mul_div_cancel_left _ ht,
        ← mul_assoc, Nat.mul_div_cancel_left _ (Nat.mul_pos hs ht)]
  · rw [if_neg hst]
    split_ifs with h1 h2
    · exfalso
      rcases h1 with ⟨a, rfl⟩
      rw [Nat.mul_div_cancel_left a hs] at h2
      rcases h2 with ⟨b, rfl⟩
      exact hst ⟨b, by ring⟩
    · rfl
    · rfl

lemma isUnit_of_constantCoeff_one {f : PowerSeries ℤ}
    (hf : PowerSeries.constantCoeff f = 1) : IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff, hf]
  exact isUnit_one

lemma substPow_inverse (s : ℕ) (hs : 0 < s) {f : PowerSeries ℤ}
    (hf : IsUnit f) :
    substPow s (Ring.inverse f) = Ring.inverse (substPow s f) := by
  have hsf : IsUnit (substPow s f) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_substPow]
    exact PowerSeries.isUnit_iff_constantCoeff.mp hf
  have hmul : substPow s f * substPow s (Ring.inverse f) = 1 := by
    rw [← substPow_mul s hs, Ring.mul_inverse_cancel f hf, substPow_one s hs]
  calc
    substPow s (Ring.inverse f)
        = Ring.inverse (substPow s f) * (substPow s f * substPow s (Ring.inverse f)) := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hsf, one_mul]
    _ = Ring.inverse (substPow s f) := by rw [hmul, mul_one]

/-! ## Part 2: Elementary Theta-Function Algebra (Part A) -/

lemma constantCoeff_phiPS : PowerSeries.constantCoeff phiPS = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [phiPS]

lemma constantCoeff_phiNegPS : PowerSeries.constantCoeff phiNegPS = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [phiNegPS]

lemma isUnit_phiPS : IsUnit phiPS := isUnit_of_constantCoeff_one constantCoeff_phiPS
lemma isUnit_phiNegPS : IsUnit phiNegPS := isUnit_of_constantCoeff_one constantCoeff_phiNegPS

lemma isUnit_substPow_phiPS (s : ℕ) : IsUnit (substPow s phiPS) :=
  isUnit_of_constantCoeff_one (by rw [constantCoeff_substPow, constantCoeff_phiPS])

lemma phiPS_split :
    phiPS = substPow 4 phiPS + 2 • (PowerSeries.X * substPow 8 psiPS) := by
  ext n
  simp only [map_add, map_nsmul, coeff_substPow]
  by_cases h0 : n = 0
  · subst h0
    have hX0 : PowerSeries.coeff 0 (PowerSeries.X * substPow 8 psiPS) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
          zero_mul]
    rw [hX0]
    simp [phiPS]
  · have hpos : 0 < n := Nat.pos_of_ne_zero h0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [PowerSeries.coeff_succ_X_mul, coeff_substPow]
    have hphi : PowerSeries.coeff (m + 1) phiPS =
        if ∃ k : ℕ, k * k = m + 1 then 2 else 0 := by
      simp [phiPS]
    rw [hphi]
    by_cases hsq : ∃ k : ℕ, k * k = m + 1
    · rw [if_pos hsq]
      rcases hsq with ⟨k, hk⟩
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hm1 : m + 1 = 4 * (r * r) := by nlinarith
        have hdiv4 : 4 ∣ m + 1 := ⟨r * r, hm1⟩
        have hdiv_eq : (m + 1) / 4 = r * r := by
          rw [hm1, Nat.mul_div_cancel_left _ (by omega)]
        have hrne : r * r ≠ 0 := by nlinarith
        have hnot8 : ¬ 8 ∣ m := by omega
        rw [if_pos hdiv4, if_neg hnot8, hdiv_eq]
        have : PowerSeries.coeff (r * r) phiPS = 2 := by
          simp [phiPS, hrne]
        rw [this]; norm_num
      · have hnot4 : ¬ 4 ∣ m + 1 := by
          have : m + 1 = 4 * (r * r + r) + 1 := by nlinarith
          omega
        have heven : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
        have hm_eq : m = 8 * (r * (r + 1) / 2) := by
          have h2 : 2 * (r * (r + 1) / 2) = r * (r + 1) := Nat.mul_div_cancel' heven
          nlinarith
        have hdiv8 : 8 ∣ m := ⟨r * (r + 1) / 2, hm_eq⟩
        have hdiv8_eq : m / 8 = r * (r + 1) / 2 := by
          rw [hm_eq, Nat.mul_div_cancel_left _ (by omega)]
        rw [if_neg hnot4, if_pos hdiv8, hdiv8_eq]
        have hpsi : PowerSeries.coeff (r * (r + 1) / 2) psiPS = 1 := by
          simp [psiPS]
        rw [hpsi]; norm_num
    · rw [if_neg hsq]
      have h1 : (if 4 ∣ m + 1 then PowerSeries.coeff ((m + 1) / 4) phiPS else 0) = 0 := by
        split_ifs with hdiv4
        · rcases hdiv4 with ⟨q, hq⟩
          rw [hq, Nat.mul_div_cancel_left q (by omega)]
          have hqne : q ≠ 0 := by omega
          have hnsq : ¬ ∃ r : ℕ, r * r = q := by
            rintro ⟨r, rfl⟩
            exact hsq ⟨2 * r, by nlinarith⟩
          simp [phiPS, hqne, hnsq]
        · rfl
      have h2 : (if 8 ∣ m then PowerSeries.coeff (m / 8) psiPS else 0) = 0 := by
        split_ifs with hdiv8
        · rcases hdiv8 with ⟨q, hq⟩
          rw [hq, Nat.mul_div_cancel_left q (by omega)]
          have hntri : ¬ ∃ r : ℕ, r * (r + 1) / 2 = q := by
            rintro ⟨r, hr⟩
            have heven : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
            have h2' : 2 * q = r * (r + 1) := by
              rw [← hr]; exact Nat.mul_div_cancel' heven
            exact hsq ⟨2 * r + 1, by nlinarith⟩
          simp [psiPS, hntri]
        · rfl
      rw [h1, h2]; norm_num

lemma phiNegPS_split :
    phiNegPS = substPow 4 phiPS - 2 • (PowerSeries.X * substPow 8 psiPS) := by
  ext n
  simp only [map_sub, map_nsmul, coeff_substPow]
  by_cases h0 : n = 0
  · subst h0
    have hX0 : PowerSeries.coeff 0 (PowerSeries.X * substPow 8 psiPS) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
          zero_mul]
    rw [hX0]
    simp [phiNegPS, phiPS]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [PowerSeries.coeff_succ_X_mul, coeff_substPow]
    have hphi : PowerSeries.coeff (m + 1) phiNegPS =
        if ∃ k : ℕ, k * k = m + 1 then 2 * (-1 : ℤ) ^ (m + 1) else 0 := by
      simp [phiNegPS]
    rw [hphi]
    by_cases hsq : ∃ k : ℕ, k * k = m + 1
    · rw [if_pos hsq]
      rcases hsq with ⟨k, hk⟩
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hm1 : m + 1 = 4 * (r * r) := by nlinarith
        have hdiv4 : 4 ∣ m + 1 := ⟨r * r, hm1⟩
        have hdiv_eq : (m + 1) / 4 = r * r := by
          rw [hm1, Nat.mul_div_cancel_left _ (by omega)]
        have hrne : r * r ≠ 0 := by nlinarith
        have hnot8 : ¬ 8 ∣ m := by omega
        have hev : Even (m + 1) := ⟨2 * (r * r), by nlinarith⟩
        rw [if_pos hdiv4, if_neg hnot8, hdiv_eq, hev.neg_one_pow]
        have : PowerSeries.coeff (r * r) phiPS = 2 := by
          simp [phiPS, hrne]
        rw [this]; norm_num
      · have hnot4 : ¬ 4 ∣ m + 1 := by
          have : m + 1 = 4 * (r * r + r) + 1 := by nlinarith
          omega
        have heven : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
        have hm_eq : m = 8 * (r * (r + 1) / 2) := by
          have h2 : 2 * (r * (r + 1) / 2) = r * (r + 1) := Nat.mul_div_cancel' heven
          nlinarith
        have hdiv8 : 8 ∣ m := ⟨r * (r + 1) / 2, hm_eq⟩
        have hdiv8_eq : m / 8 = r * (r + 1) / 2 := by
          rw [hm_eq, Nat.mul_div_cancel_left _ (by omega)]
        have hodd : Odd (m + 1) := ⟨2 * r * r + 2 * r, by nlinarith⟩
        rw [if_neg hnot4, if_pos hdiv8, hdiv8_eq, hodd.neg_one_pow]
        have hpsi : PowerSeries.coeff (r * (r + 1) / 2) psiPS = 1 := by
          simp [psiPS]
        rw [hpsi]; norm_num
    · rw [if_neg hsq]
      have h1 : (if 4 ∣ m + 1 then PowerSeries.coeff ((m + 1) / 4) phiPS else 0) = 0 := by
        split_ifs with hdiv4
        · rcases hdiv4 with ⟨q, hq⟩
          rw [hq, Nat.mul_div_cancel_left q (by omega)]
          have hqne : q ≠ 0 := by omega
          have hnsq : ¬ ∃ r : ℕ, r * r = q := by
            rintro ⟨r, rfl⟩
            exact hsq ⟨2 * r, by nlinarith⟩
          simp [phiPS, hqne, hnsq]
        · rfl
      have h2 : (if 8 ∣ m then PowerSeries.coeff (m / 8) psiPS else 0) = 0 := by
        split_ifs with hdiv8
        · rcases hdiv8 with ⟨q, hq⟩
          rw [hq, Nat.mul_div_cancel_left q (by omega)]
          have hntri : ¬ ∃ r : ℕ, r * (r + 1) / 2 = q := by
            rintro ⟨r, hr⟩
            have heven : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
            have h2' : 2 * q = r * (r + 1) := by
              rw [← hr]; exact Nat.mul_div_cancel' heven
            exact hsq ⟨2 * r + 1, by nlinarith⟩
          simp [psiPS, hntri]
        · rfl
      rw [h1, h2]; norm_num

lemma gf_diff_identity :
    gfA208933 - gfA215348 =
      1 + PowerSeries.X * substPow 8 psiPS * Ring.inverse (substPow 4 phiPS) := by
  set A := substPow 4 phiPS
  set B := PowerSeries.X * substPow 8 psiPS
  have hA : IsUnit A := isUnit_substPow_phiPS 4
  have hN : IsUnit phiNegPS := isUnit_phiNegPS
  have hNA : IsUnit (phiNegPS * A) := hN.mul hA
  have hphi : phiPS = A + 2 • B := phiPS_split
  have hphiN : phiNegPS = A - 2 • B := phiNegPS_split
  have hmul : (gfA208933 - gfA215348) * (phiNegPS * A) =
      (1 + B * Ring.inverse A) * (phiNegPS * A) := by
    have h1 : gfA208933 * (phiNegPS * A) = A * A := by
      dsimp only [gfA208933]
      calc
        A * Ring.inverse phiNegPS * (phiNegPS * A)
            = A * (Ring.inverse phiNegPS * phiNegPS) * A := by ring
        _ = A * 1 * A := by rw [Ring.inverse_mul_cancel phiNegPS hN]
        _ = A * A := by ring
    have h2 : gfA215348 * (phiNegPS * A) = B * phiPS := by
      dsimp only [gfA215348]
      calc
        PowerSeries.X * phiPS * substPow 8 psiPS * Ring.inverse (phiNegPS * A) * (phiNegPS * A)
            = B * phiPS * (Ring.inverse (phiNegPS * A) * (phiNegPS * A)) := by
              dsimp only [B]; ring
        _ = B * phiPS * 1 := by rw [Ring.inverse_mul_cancel _ hNA]
        _ = B * phiPS := by ring
    have h3 : (1 + B * Ring.inverse A) * (phiNegPS * A) = phiNegPS * (A + B) := by
      calc
        (1 + B * Ring.inverse A) * (phiNegPS * A)
            = phiNegPS * A + phiNegPS * B * (Ring.inverse A * A) := by ring
        _ = phiNegPS * A + phiNegPS * B * 1 := by rw [Ring.inverse_mul_cancel A hA]
        _ = phiNegPS * (A + B) := by ring
    rw [sub_mul, h1, h2, h3, hphi, hphiN]
    simp only [two_smul]
    ring
  calc
    gfA208933 - gfA215348
        = (gfA208933 - gfA215348) * (phiNegPS * A) * Ring.inverse (phiNegPS * A) := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ hNA, mul_one]
    _ = (1 + B * Ring.inverse A) * (phiNegPS * A) * Ring.inverse (phiNegPS * A) := by
          rw [hmul]
    _ = 1 + B * Ring.inverse A := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ hNA, mul_one]

lemma coeff_4n1_diff (n : ℕ) :
    PowerSeries.coeff (4 * n + 1) gfA208933 - PowerSeries.coeff (4 * n + 1) gfA215348 =
      PowerSeries.coeff n (substPow 2 psiPS * Ring.inverse phiPS) := by
  rw [← map_sub, gf_diff_identity, map_add]
  have h1 : PowerSeries.coeff (4 * n + 1) (1 : PowerSeries ℤ) = 0 := by
    rw [PowerSeries.coeff_one, if_neg (by omega)]
  rw [h1, zero_add, mul_assoc, PowerSeries.coeff_succ_X_mul]
  have h8 : substPow 8 psiPS = substPow 4 (substPow 2 psiPS) := by
    rw [substPow_comp 4 2 (by omega) (by omega)]
  have hinv : Ring.inverse (substPow 4 phiPS) = substPow 4 (Ring.inverse phiPS) :=
    (substPow_inverse 4 (by omega) isUnit_phiPS).symm
  rw [h8, hinv, ← substPow_mul 4 (by omega), coeff_substPow_mul 4 (by omega)]

/-! ## Part 3: Congruence mod `X^(n+1)` and `etaFin` Identities -/

def eqMod (n : ℕ) (f g : PowerSeries ℤ) : Prop :=
  ∀ k ≤ n, PowerSeries.coeff k f = PowerSeries.coeff k g

lemma eqMod_refl (n : ℕ) (f : PowerSeries ℤ) : eqMod n f f := fun _ _ => rfl

lemma eqMod_symm {n : ℕ} {f g : PowerSeries ℤ} (h : eqMod n f g) : eqMod n g f :=
  fun k hk => (h k hk).symm

lemma eqMod_trans {n : ℕ} {f g h : PowerSeries ℤ}
    (h1 : eqMod n f g) (h2 : eqMod n g h) : eqMod n f h :=
  fun k hk => (h1 k hk).trans (h2 k hk)

lemma eqMod_add {n : ℕ} {f1 f2 g1 g2 : PowerSeries ℤ}
    (h1 : eqMod n f1 g1) (h2 : eqMod n f2 g2) : eqMod n (f1 + f2) (g1 + g2) := by
  intro k hk
  simp only [map_add, h1 k hk, h2 k hk]

lemma eqMod_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f g : ι → PowerSeries ℤ)
    (h : ∀ i ∈ s, eqMod n (f i) (g i)) :
    eqMod n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro k hk
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi k hk

lemma eqMod_mul {n : ℕ} {f1 f2 g1 g2 : PowerSeries ℤ}
    (h1 : eqMod n f1 g1) (h2 : eqMod n f2 g2) : eqMod n (f1 * f2) (g1 * g2) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i f1 * PowerSeries.coeff j f2),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i g1 * PowerSeries.coeff j g2)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  rw [h1 i (by omega), h2 (k - i) (by omega)]

lemma eqMod_pow {n : ℕ} {f g : PowerSeries ℤ} (h : eqMod n f g) (m : ℕ) :
    eqMod n (f ^ m) (g ^ m) := by
  induction m with
  | zero => simp [eqMod_refl]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact eqMod_mul ih h

lemma eqMod_prod {ι : Type*} (s : Finset ι) (n : ℕ) (f g : ι → PowerSeries ℤ)
    (h : ∀ i ∈ s, eqMod n (f i) (g i)) :
    eqMod n (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eqMod_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact eqMod_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma eqMod_X_pow_zero {n m : ℕ} (hm : n < m) :
    eqMod n (PowerSeries.X ^ m) 0 := by
  intro k hk
  rw [PowerSeries.coeff_X_pow, if_neg (by omega), map_zero]

lemma eqMod_one_sub_X_pow {n m : ℕ} (hm : n < m) :
    eqMod n (1 - PowerSeries.X ^ m) 1 := by
  intro k hk
  rw [map_sub, PowerSeries.coeff_X_pow, if_neg (by omega), sub_zero]

lemma eqMod_one_add_X_pow {n m : ℕ} (hm : n < m) :
    eqMod n (1 + PowerSeries.X ^ m) 1 := by
  intro k hk
  rw [map_add, PowerSeries.coeff_X_pow, if_neg (by omega), add_zero]

lemma eqMod_cancel_unit {n : ℕ} {u f g : PowerSeries ℤ}
    (hu : IsUnit u) (h : eqMod n (u * f) (u * g)) : eqMod n f g := by
  have h1 := eqMod_mul (eqMod_refl n (Ring.inverse u)) h
  rw [← mul_assoc, ← mul_assoc, Ring.inverse_mul_cancel u hu, one_mul, one_mul] at h1
  exact h1

lemma constantCoeff_one_sub_X_pow {m : ℕ} (hm : 0 < m) :
    PowerSeries.constantCoeff ((1 : PowerSeries ℤ) - PowerSeries.X ^ m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_X_pow, if_pos rfl, if_neg (by omega), sub_zero]

lemma constantCoeff_etaFin (s N : ℕ) (hs : 0 < s) :
    PowerSeries.constantCoeff (etaFin s N) = 1 := by
  dsimp only [etaFin]
  rw [map_prod]
  refine Finset.prod_eq_one ?_
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact constantCoeff_one_sub_X_pow (Nat.mul_pos hs hk.1)

lemma isUnit_etaFin (s N : ℕ) (hs : 0 < s) : IsUnit (etaFin s N) :=
  isUnit_of_constantCoeff_one (constantCoeff_etaFin s N hs)

lemma etaFin_zero (s : ℕ) : etaFin s 0 = 1 := by
  simp [etaFin]

lemma etaFin_succ (s N : ℕ) :
    etaFin s (N + 1) = etaFin s N * (1 - PowerSeries.X ^ (s * (N + 1))) := by
  dsimp only [etaFin]
  have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp), mul_comm]

lemma eqMod_etaFin_of_ge {s n N : ℕ} (hs : 0 < s) (hN : n ≤ N) :
    eqMod n (etaFin s N) (etaFin s n) := by
  induction N, hN using Nat.le_induction with
  | base => exact eqMod_refl n _
  | succ m hm ih =>
    rw [etaFin_succ]
    have hgt : n < s * (m + 1) := by nlinarith
    exact eqMod_trans (eqMod_mul ih (eqMod_one_sub_X_pow hgt))
      (by rw [mul_one]; exact eqMod_refl n _)

lemma etaFin_mul_etaFinInv (s N : ℕ) (hs : 0 < s) :
    etaFin s N * etaFinInv s N = 1 := by
  dsimp only [etaFin, etaFinInv]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one ?_
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hd : 0 < s * k := Nat.mul_pos hs hk.1
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  set g : PowerSeries ℤ := PowerSeries.mk fun r => if s * k ∣ r then (1 : ℤ) else 0
  have hX : PowerSeries.coeff m (PowerSeries.X ^ (s * k) * g) =
      if s * k ≤ m then PowerSeries.coeff (m - s * k) g else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
  rw [hX]
  by_cases hle : s * k ≤ m
  · rw [if_pos hle, if_neg (by omega : m ≠ 0)]
    simp only [g, PowerSeries.coeff_mk]
    have hiff : s * k ∣ m ↔ s * k ∣ m - s * k := by
      constructor
      · intro h
        exact Nat.dvd_sub h (dvd_refl _)
      · intro h
        have hsum : m - s * k + s * k = m := Nat.sub_add_cancel hle
        rw [← hsum]
        exact dvd_add h (dvd_refl _)
    by_cases hdiv : s * k ∣ m
    · rw [if_pos hdiv, if_pos (hiff.mp hdiv), sub_self]
    · rw [if_neg hdiv, if_neg (mt hiff.mpr hdiv), sub_self]
  · rw [if_neg hle, sub_zero]
    simp only [g, PowerSeries.coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [if_neg hm0]
      have hndiv : ¬ s * k ∣ m := by
        intro h
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
        omega
      rw [if_neg hndiv]

/-! ## Part 4: Cauchy's Finite Polynomial Proof of Jacobi's Triple Product (Part B) -/

noncomputable def cauchyA (N : ℕ) : Polynomial (PowerSeries ℤ) :=
  ∏ k ∈ Finset.range N, (1 + Polynomial.C (PowerSeries.X ^ (2 * k + 1)) * Polynomial.X)

noncomputable def cauchyB (N : ℕ) : Polynomial (PowerSeries ℤ) :=
  ∏ k ∈ Finset.range N, (Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * k + 1)))

noncomputable def cauchyQ (N : ℕ) : Polynomial (PowerSeries ℤ) :=
  cauchyA N * cauchyB N

lemma coeff_comp_C_mul_X (p : Polynomial (PowerSeries ℤ)) (c : PowerSeries ℤ) (r : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X)).coeff r = c ^ r * p.coeff r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; ring
    · rw [mul_zero]

lemma cauchyA_comp (N : ℕ) :
    (1 + Polynomial.C PowerSeries.X * Polynomial.X) *
        (cauchyA N).comp (Polynomial.C (PowerSeries.X ^ 2) * Polynomial.X) =
      (1 + Polynomial.C (PowerSeries.X ^ (2 * N + 1)) * Polynomial.X) * cauchyA N := by
  dsimp only [cauchyA]
  rw [Polynomial.prod_comp]
  have hterm : ∀ k ∈ Finset.range N,
      ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1)) * Polynomial.X).comp
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) * Polynomial.X)) =
      (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * (k + 1) + 1)) * Polynomial.X) := by
    intro k _
    rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul, ← pow_add]
    congr 2
  rw [Finset.prod_congr rfl hterm]
  clear hterm
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc
      (1 + Polynomial.C PowerSeries.X * Polynomial.X) *
          ((∏ x ∈ Finset.range N,
            (1 + Polynomial.C (PowerSeries.X ^ (2 * (x + 1) + 1)) * Polynomial.X)) *
            (1 + Polynomial.C (PowerSeries.X ^ (2 * (N + 1) + 1)) * Polynomial.X))
          = ((1 + Polynomial.C PowerSeries.X * Polynomial.X) *
              ∏ x ∈ Finset.range N,
                (1 + Polynomial.C (PowerSeries.X ^ (2 * (x + 1) + 1)) * Polynomial.X)) *
              (1 + Polynomial.C (PowerSeries.X ^ (2 * (N + 1) + 1)) * Polynomial.X) := by ring
      _ = ((1 + Polynomial.C (PowerSeries.X ^ (2 * N + 1)) * Polynomial.X) *
              ∏ x ∈ Finset.range N,
                (1 + Polynomial.C (PowerSeries.X ^ (2 * x + 1)) * Polynomial.X)) *
              (1 + Polynomial.C (PowerSeries.X ^ (2 * (N + 1) + 1)) * Polynomial.X) := by
                rw [ih]
      _ = (1 + Polynomial.C (PowerSeries.X ^ (2 * (N + 1) + 1)) * Polynomial.X) *
              ((∏ x ∈ Finset.range N,
                (1 + Polynomial.C (PowerSeries.X ^ (2 * x + 1)) * Polynomial.X)) *
                (1 + Polynomial.C (PowerSeries.X ^ (2 * N + 1)) * Polynomial.X)) := by ring

lemma cauchyB_comp (N : ℕ) (hN : 1 ≤ N) :
    (Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * N - 1))) *
        (cauchyB N).comp (Polynomial.C (PowerSeries.X ^ 2) * Polynomial.X) =
      Polynomial.C (PowerSeries.X ^ (2 * N - 1)) *
        (1 + Polynomial.C PowerSeries.X * Polynomial.X) * cauchyB N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  dsimp only [cauchyB]
  rw [Polynomial.prod_comp, Finset.prod_range_succ']
  have h0 :
      (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * 0 + 1))).comp
          (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) * Polynomial.X) =
        Polynomial.C (PowerSeries.X : PowerSeries ℤ) *
          (1 + Polynomial.C (PowerSeries.X : PowerSeries ℤ) * Polynomial.X) := by
    rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    simp only [Nat.mul_zero, zero_add, pow_one, pow_two, map_mul]
    ring
  have hshift :
      ∏ k ∈ Finset.range M,
          (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * (k + 1) + 1))).comp
            (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) * Polynomial.X) =
        Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * M)) *
          ∏ k ∈ Finset.range M,
            (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1))) := by
    have h1 : ∀ k ∈ Finset.range M,
        (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * (k + 1) + 1))).comp
            (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) * Polynomial.X) =
          Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) *
            (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1))) := by
      intro k _
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          mul_add (Polynomial.C _), ← map_mul, ← pow_add]
      congr 2; congr 1; omega
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← map_pow, ← pow_mul]
  rw [h0, hshift, Finset.prod_range_succ]
  have hexp : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
  rw [hexp]
  have hpow : Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * M)) *
      Polynomial.C (PowerSeries.X : PowerSeries ℤ) =
      Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * M + 1)) := by
    rw [← map_mul, pow_succ]
  rw [← hpow]
  ring

lemma cauchyQ_func_eq (N : ℕ) (hN : 1 ≤ N) :
    (Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * N - 1))) *
        (cauchyQ N).comp (Polynomial.C (PowerSeries.X ^ 2) * Polynomial.X) =
      Polynomial.C (PowerSeries.X ^ (2 * N - 1)) *
        (1 + Polynomial.C (PowerSeries.X ^ (2 * N + 1)) * Polynomial.X) * cauchyQ N := by
  have hne : (1 + Polynomial.C PowerSeries.X * Polynomial.X : Polynomial (PowerSeries ℤ)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun p => p.coeff 0) h
    simp at h0
  apply mul_left_cancel₀ hne
  dsimp only [cauchyQ]
  rw [Polynomial.mul_comp]
  have hA := cauchyA_comp N
  have hB := cauchyB_comp N hN
  calc
    (1 + Polynomial.C PowerSeries.X * Polynomial.X) *
        ((Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * N - 1))) *
          ((cauchyA N).comp (Polynomial.C (PowerSeries.X ^ 2) * Polynomial.X) *
            (cauchyB N).comp (Polynomial.C (PowerSeries.X ^ 2) * Polynomial.X)))
        = ((1 + Polynomial.C PowerSeries.X * Polynomial.X) *
            (cauchyA N).comp (Polynomial.C (PowerSeries.X ^ 2) * Polynomial.X)) *
          ((Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * N - 1))) *
            (cauchyB N).comp (Polynomial.C (PowerSeries.X ^ 2) * Polynomial.X)) := by ring
    _ = ((1 + Polynomial.C (PowerSeries.X ^ (2 * N + 1)) * Polynomial.X) * cauchyA N) *
          (Polynomial.C (PowerSeries.X ^ (2 * N - 1)) *
            (1 + Polynomial.C PowerSeries.X * Polynomial.X) * cauchyB N) := by rw [hA, hB]
    _ = (1 + Polynomial.C PowerSeries.X * Polynomial.X) *
          (Polynomial.C (PowerSeries.X ^ (2 * N - 1)) *
            (1 + Polynomial.C (PowerSeries.X ^ (2 * N + 1)) * Polynomial.X) *
            (cauchyA N * cauchyB N)) := by ring

lemma cauchyQ_coeff_rec (N : ℕ) (hN : 1 ≤ N) (j : ℕ) (hj : j < 2 * N) :
    PowerSeries.X ^ (2 * j) * (1 - PowerSeries.X ^ (2 * (2 * N - j))) * (cauchyQ N).coeff j =
      PowerSeries.X ^ (2 * N - 1) * (1 - PowerSeries.X ^ (2 * (j + 1))) *
        (cauchyQ N).coeff (j + 1) := by
  have hfe := congrArg (fun p => p.coeff (j + 1)) (cauchyQ_func_eq N hN)
  have hlhs :
      ((Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * N - 1))) *
          (cauchyQ N).comp (Polynomial.C (PowerSeries.X ^ 2) * Polynomial.X)).coeff (j + 1) =
        PowerSeries.X ^ (2 * j) * (cauchyQ N).coeff j +
          PowerSeries.X ^ (2 * N - 1) * PowerSeries.X ^ (2 * (j + 1)) *
            (cauchyQ N).coeff (j + 1) := by
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        coeff_comp_C_mul_X, coeff_comp_C_mul_X, ← pow_mul, ← pow_mul, mul_assoc]
  have hrhs :
      (Polynomial.C (PowerSeries.X ^ (2 * N - 1)) *
          (1 + Polynomial.C (PowerSeries.X ^ (2 * N + 1)) * Polynomial.X) *
          cauchyQ N).coeff (j + 1) =
        PowerSeries.X ^ (2 * N - 1) * (cauchyQ N).coeff (j + 1) +
          PowerSeries.X ^ (4 * N) * (cauchyQ N).coeff j := by
    have hre :
        Polynomial.C (PowerSeries.X ^ (2 * N - 1)) *
            (1 + Polynomial.C (PowerSeries.X ^ (2 * N + 1)) * Polynomial.X) * cauchyQ N =
          Polynomial.C (PowerSeries.X ^ (2 * N - 1)) * cauchyQ N +
            Polynomial.C (PowerSeries.X ^ (4 * N)) * (Polynomial.X * cauchyQ N) := by
      have hexp : PowerSeries.X ^ (2 * N - 1) * PowerSeries.X ^ (2 * N + 1) =
          (PowerSeries.X : PowerSeries ℤ) ^ (4 * N) := by
        rw [← pow_add]; congr 1; omega
      calc
        Polynomial.C (PowerSeries.X ^ (2 * N - 1)) *
            (1 + Polynomial.C (PowerSeries.X ^ (2 * N + 1)) * Polynomial.X) * cauchyQ N
            = Polynomial.C (PowerSeries.X ^ (2 * N - 1)) * cauchyQ N +
              (Polynomial.C (PowerSeries.X ^ (2 * N - 1)) *
                Polynomial.C (PowerSeries.X ^ (2 * N + 1))) *
                (Polynomial.X * cauchyQ N) := by ring
        _ = _ := by rw [← map_mul, hexp]
    rw [hre, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
  rw [hlhs, hrhs] at hfe
  have h4N : PowerSeries.X ^ (2 * j) * PowerSeries.X ^ (2 * (2 * N - j)) =
      (PowerSeries.X : PowerSeries ℤ) ^ (4 * N) := by
    rw [← pow_add]; congr 1; omega
  calc
    PowerSeries.X ^ (2 * j) * (1 - PowerSeries.X ^ (2 * (2 * N - j))) * (cauchyQ N).coeff j
        = PowerSeries.X ^ (2 * j) * (cauchyQ N).coeff j -
          (PowerSeries.X ^ (2 * j) * PowerSeries.X ^ (2 * (2 * N - j))) *
            (cauchyQ N).coeff j := by ring
    _ = PowerSeries.X ^ (2 * j) * (cauchyQ N).coeff j -
          PowerSeries.X ^ (4 * N) * (cauchyQ N).coeff j := by rw [h4N]
    _ = PowerSeries.X ^ (2 * N - 1) * (cauchyQ N).coeff (j + 1) -
          PowerSeries.X ^ (2 * N - 1) * PowerSeries.X ^ (2 * (j + 1)) *
            (cauchyQ N).coeff (j + 1) := by
              linear_combination hfe
    _ = PowerSeries.X ^ (2 * N - 1) * (1 - PowerSeries.X ^ (2 * (j + 1))) *
          (cauchyQ N).coeff (j + 1) := by ring

def sqDist (N j : ℕ) : ℕ := if j ≤ N then (N - j) ^ 2 else (j - N) ^ 2

lemma sqDist_step (N j : ℕ) (hN : 1 ≤ N) :
    sqDist N j + 2 * j = sqDist N (j + 1) + (2 * N - 1) := by
  have h2N : 1 ≤ 2 * N := by omega
  dsimp only [sqDist]
  by_cases h1 : j + 1 ≤ N
  · have h0 : j ≤ N := by omega
    rw [if_pos h0, if_pos h1]
    zify [h0, h1, h2N]
    ring
  · by_cases h0 : j ≤ N
    · have hjN : j = N := by omega
      subst hjN
      rw [if_pos (le_refl _), if_neg (by omega)]
      simp only [Nat.sub_self, Nat.add_sub_cancel_left]
      norm_num
      omega
    · rw [if_neg h0, if_neg h1]
      have hge : N ≤ j := by omega
      have hge1 : N ≤ j + 1 := by omega
      zify [hge, hge1, h2N]
      ring

lemma cauchyQ_coeff_zero (N : ℕ) :
    (cauchyQ N).coeff 0 = PowerSeries.X ^ (N ^ 2) := by
  dsimp only [cauchyQ, cauchyA, cauchyB]
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_prod]
  have hA : ∏ k ∈ Finset.range N,
      Polynomial.eval (0 : PowerSeries ℤ)
        (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1)) * Polynomial.X) = 1 := by
    refine Finset.prod_eq_one ?_
    intro k _
    simp
  have hB : ∏ k ∈ Finset.range N,
      Polynomial.eval (0 : PowerSeries ℤ)
        (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1))) =
        (PowerSeries.X : PowerSeries ℤ) ^ (N ^ 2) := by
    have hterm : ∀ k ∈ Finset.range N,
        Polynomial.eval (0 : PowerSeries ℤ)
          (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1))) =
          (PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1) := by
      intro k _; simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
    congr 1
    clear hA hterm
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; ring
  rw [hA, hB, one_mul]

lemma cauchyQ_coeff_formula (N : ℕ) (hN : 1 ≤ N) :
    ∀ j ≤ 2 * N,
      etaFin 2 j * etaFin 2 (2 * N - j) * (cauchyQ N).coeff j =
        PowerSeries.X ^ (sqDist N j) * etaFin 2 (2 * N) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [etaFin_zero, one_mul, Nat.sub_zero, cauchyQ_coeff_zero]
    simp [sqDist, mul_comm]
  | succ j ih =>
    intro hj1
    have hj : j < 2 * N := by omega
    have hih := ih (by omega)
    have hrec := cauchyQ_coeff_rec N hN j hj
    have hsub : 2 * N - j = (2 * N - (j + 1)) + 1 := by omega
    have heta1 : etaFin 2 (2 * N - j) =
        etaFin 2 (2 * N - (j + 1)) * (1 - PowerSeries.X ^ (2 * (2 * N - j))) := by
      conv_lhs => rw [hsub, etaFin_succ]
      rw [← hsub]
    have heta2 : etaFin 2 (j + 1) =
        etaFin 2 j * (1 - PowerSeries.X ^ (2 * (j + 1))) := etaFin_succ 2 j
    have hstep :
        PowerSeries.X ^ (2 * N - 1) *
            (etaFin 2 (j + 1) * etaFin 2 (2 * N - (j + 1)) * (cauchyQ N).coeff (j + 1)) =
          PowerSeries.X ^ (2 * N - 1) *
            (PowerSeries.X ^ (sqDist N (j + 1)) * etaFin 2 (2 * N)) := by
      calc
        PowerSeries.X ^ (2 * N - 1) *
            (etaFin 2 (j + 1) * etaFin 2 (2 * N - (j + 1)) * (cauchyQ N).coeff (j + 1))
            = etaFin 2 j * etaFin 2 (2 * N - (j + 1)) *
                (PowerSeries.X ^ (2 * N - 1) * (1 - PowerSeries.X ^ (2 * (j + 1))) *
                  (cauchyQ N).coeff (j + 1)) := by rw [heta2]; ring
        _ = etaFin 2 j * etaFin 2 (2 * N - (j + 1)) *
                (PowerSeries.X ^ (2 * j) * (1 - PowerSeries.X ^ (2 * (2 * N - j))) *
                  (cauchyQ N).coeff j) := by rw [← hrec]
        _ = PowerSeries.X ^ (2 * j) *
                (etaFin 2 j * etaFin 2 (2 * N - j) * (cauchyQ N).coeff j) := by
                  rw [heta1]; ring
        _ = PowerSeries.X ^ (2 * j) *
                (PowerSeries.X ^ (sqDist N j) * etaFin 2 (2 * N)) := by rw [hih]
        _ = PowerSeries.X ^ (sqDist N j + 2 * j) * etaFin 2 (2 * N) := by
              rw [← mul_assoc, ← pow_add, add_comm (2 * j)]
        _ = PowerSeries.X ^ (sqDist N (j + 1) + (2 * N - 1)) * etaFin 2 (2 * N) := by
              rw [sqDist_step N j hN]
        _ = PowerSeries.X ^ (2 * N - 1) *
                (PowerSeries.X ^ (sqDist N (j + 1)) * etaFin 2 (2 * N)) := by
              rw [pow_add]; ring
    exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) hstep

lemma cauchyQ_natDegree_le (N : ℕ) : (cauchyQ N).natDegree ≤ 2 * N := by
  have hA : (cauchyA N).natDegree ≤ N := by
    dsimp only [cauchyA]
    calc
      (∏ k ∈ Finset.range N,
          ((1 : Polynomial (PowerSeries ℤ)) +
            Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1)) * Polynomial.X)).natDegree
          ≤ ∑ k ∈ Finset.range N,
              ((1 : Polynomial (PowerSeries ℤ)) +
                Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1)) * Polynomial.X).natDegree :=
            Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, 1 := by
            refine Finset.sum_le_sum fun k _ => ?_
            refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
            exact le_trans Polynomial.natDegree_mul_le (by simp)
      _ = N := by simp
  have hB : (cauchyB N).natDegree ≤ N := by
    dsimp only [cauchyB]
    calc
      (∏ k ∈ Finset.range N,
          ((Polynomial.X : Polynomial (PowerSeries ℤ)) +
            Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1)))).natDegree
          ≤ ∑ k ∈ Finset.range N,
              ((Polynomial.X : Polynomial (PowerSeries ℤ)) +
                Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1))).natDegree :=
            Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, 1 := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
      _ = N := by simp
  dsimp only [cauchyQ]
  exact le_trans (Polynomial.natDegree_mul_le) (by omega)

lemma cauchyQ_eval_eq_sum (N : ℕ) (z : PowerSeries ℤ) :
    (cauchyQ N).eval z = ∑ j ∈ Finset.range (2 * N + 1), (cauchyQ N).coeff j * z ^ j := by
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (cauchyQ_natDegree_le N) (Nat.lt_succ_self _))]

/-! ## Part 5: Evaluating `cauchyQ` at `z = 1` (for `phiPS`) and `z = q` (for `psiPS`) -/

lemma eta2_mul_phi_prod (n : ℕ) :
    eqMod n
      (etaFin 2 n * (∏ k ∈ Finset.range n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k + 1))) ^ 2)
      phiPS := by
  set N := 2 * n + 2
  have hN : 1 ≤ N := by omega
  have hterm : ∀ j ∈ Finset.range (2 * N + 1),
      eqMod n (etaFin 2 n * (cauchyQ N).coeff j) (PowerSeries.X ^ (sqDist N j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjle : j ≤ 2 * N := by omega
    have hform := cauchyQ_coeff_formula N hN j hjle
    by_cases hle : sqDist N j ≤ n
    · have hjge : n ≤ j := by
        dsimp only [sqDist] at hle
        by_cases h : j ≤ N
        · rw [if_pos h] at hle
          have : N - j ≤ n := by nlinarith
          omega
        · omega
      have h2Nj : n ≤ 2 * N - j := by
        dsimp only [sqDist] at hle
        by_cases h : j ≤ N
        · omega
        · rw [if_neg h] at hle
          have : j - N ≤ n := by nlinarith
          omega
      have h2N : n ≤ 2 * N := by omega
      have he1 := eqMod_etaFin_of_ge (s := 2) (by omega) hjge
      have he2 := eqMod_etaFin_of_ge (s := 2) (by omega) h2Nj
      have he3 := eqMod_etaFin_of_ge (s := 2) (by omega) h2N
      have hmul : eqMod n
          (etaFin 2 n * (etaFin 2 n * (cauchyQ N).coeff j))
          (etaFin 2 n * PowerSeries.X ^ (sqDist N j)) := by
        have h1 : eqMod n (etaFin 2 n * etaFin 2 n * (cauchyQ N).coeff j)
            (etaFin 2 j * etaFin 2 (2 * N - j) * (cauchyQ N).coeff j) :=
          eqMod_mul (eqMod_mul (eqMod_symm he1) (eqMod_symm he2)) (eqMod_refl n _)
        rw [mul_assoc (etaFin 2 n), hform, mul_comm (PowerSeries.X ^ (sqDist N j))] at h1
        exact eqMod_trans h1 (eqMod_mul he3 (eqMod_refl n _))
      exact eqMod_cancel_unit (isUnit_etaFin 2 n (by omega)) hmul
    · have hgt : n < sqDist N j := by omega
      have hz : eqMod n (etaFin 2 j * etaFin 2 (2 * N - j) * (cauchyQ N).coeff j) 0 := by
        rw [hform]
        have := eqMod_mul (eqMod_X_pow_zero hgt) (eqMod_refl n (etaFin 2 (2 * N)))
        rwa [zero_mul] at this
      have ha0 : eqMod n ((cauchyQ N).coeff j) 0 := by
        apply eqMod_cancel_unit ((isUnit_etaFin 2 j (by omega)).mul (isUnit_etaFin 2 (2 * N - j) (by omega)))
        rwa [mul_zero]
      have h1 : eqMod n (etaFin 2 n * (cauchyQ N).coeff j) 0 := by
        have := eqMod_mul (eqMod_refl n (etaFin 2 n)) ha0
        rwa [mul_zero] at this
      exact eqMod_trans h1 (eqMod_symm (eqMod_X_pow_zero hgt))
  have hsum : eqMod n
      (etaFin 2 n * (cauchyQ N).eval 1)
      (∑ j ∈ Finset.range (2 * N + 1), PowerSeries.X ^ (sqDist N j)) := by
    rw [cauchyQ_eval_eq_sum, Finset.mul_sum]
    refine eqMod_sum _ _ _ _ ?_
    intro j hj
    rw [one_pow, mul_one]
    exact hterm j hj
  have heval1 : (cauchyQ N).eval 1 =
      (∏ k ∈ Finset.range N, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k + 1))) ^ 2 := by
    dsimp only [cauchyQ, cauchyA, cauchyB]
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod, pow_two]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_; simp
    · refine Finset.prod_congr rfl fun k _ => ?_; simp
  have hprod_eq : eqMod n
      (∏ k ∈ Finset.range N, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k + 1)))
      (∏ k ∈ Finset.range n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k + 1))) := by
    have hsplit : Finset.range N = Finset.range n ∪ Finset.Ico n N := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range n) (Finset.Ico n N) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have htail : eqMod n
        (∏ k ∈ Finset.Ico n N, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k + 1))) 1 := by
      have := eqMod_prod (Finset.Ico n N) n
        (fun k => (1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k + 1)) (fun _ => 1)
        (fun k hk => by
          rw [Finset.mem_Ico] at hk
          exact eqMod_one_add_X_pow (by omega))
      simpa using this
    have := eqMod_mul
      (eqMod_refl n (∏ k ∈ Finset.range n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k + 1)))) htail
    rwa [mul_one] at this
  have hphi_eq : eqMod n (∑ j ∈ Finset.range (2 * N + 1), PowerSeries.X ^ (sqDist N j)) phiPS := by
    intro m hm
    rw [map_sum]
    simp only [PowerSeries.coeff_X_pow]
    by_cases hm0 : m = 0
    · subst hm0
      have hphi0 : PowerSeries.coeff 0 phiPS = 1 := by simp [phiPS]
      rw [hphi0, Finset.sum_eq_single N]
      · simp [sqDist]
      · intro j hj hne
        rw [if_neg]
        dsimp only [sqDist]
        split_ifs with hle <;> intro h
        · have : 1 ≤ N - j := by omega
          nlinarith
        · have : 1 ≤ j - N := by omega
          nlinarith
      · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))
    · have hphim : PowerSeries.coeff m phiPS = if ∃ k : ℕ, k * k = m then 2 else 0 := by
        simp [phiPS, hm0]
      rw [hphim]
      by_cases hsq : ∃ k : ℕ, k * k = m
      · rw [if_pos hsq]
        rcases hsq with ⟨k, hk⟩
        have hkpos : 1 ≤ k := by
          by_contra h
          have hk0 : k = 0 := by omega
          subst hk0; simp at hk; exact hm0 hk.symm
        have hkle : k ≤ n := by nlinarith
        have hpair : (Finset.range (2 * N + 1)).filter (fun j => m = sqDist N j) =
            {N - k, N + k} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hsqj⟩
            have hsqj := hsqj.symm
            dsimp only [sqDist] at hsqj
            by_cases h : j ≤ N
            · rw [if_pos h] at hsqj
              have : N - j = k := by nlinarith
              left; omega
            · rw [if_neg h] at hsqj
              have : j - N = k := by nlinarith
              right; omega
          · rintro (rfl | rfl)
            · refine ⟨by omega, ?_⟩
              dsimp only [sqDist]; rw [if_pos (by omega)]
              have : N - (N - k) = k := by omega
              rw [this, sq, hk]
            · refine ⟨by omega, ?_⟩
              dsimp only [sqDist]; rw [if_neg (by omega)]
              have : N + k - N = k := by omega
              rw [this, sq, hk]
        rw [← Finset.sum_filter, hpair, Finset.sum_pair (by omega : N - k ≠ N + k)]
        norm_num
      · rw [if_neg hsq]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]
        intro hsqj
        have hsqj := hsqj.symm
        dsimp only [sqDist] at hsqj
        split_ifs at hsqj with h
        · exact hsq ⟨N - j, by rw [← sq]; exact hsqj⟩
        · exact hsq ⟨j - N, by rw [← sq]; exact hsqj⟩
  have h1 := eqMod_mul (eqMod_refl n (etaFin 2 n)) (eqMod_pow (eqMod_symm hprod_eq) 2)
  rw [← heval1] at h1
  exact eqMod_trans (eqMod_trans h1 hsum) hphi_eq

def tri2 (N j : ℕ) : ℕ :=
  if j ≤ N then (N - j) * (N - j - 1) else (j - N) * (j - N + 1)

lemma sqDist_add_j (N j : ℕ) : sqDist N j + j = N + tri2 N j := by
  dsimp only [sqDist, tri2]
  by_cases h : j ≤ N
  · rw [if_pos h, if_pos h]
    by_cases hjN : j = N
    · subst hjN; simp
    · have h1 : 1 ≤ N - j := by omega
      zify [h, h1]
      ring
  · rw [if_neg h, if_neg h]
    have hge : N ≤ j := by omega
    zify [hge]
    ring

lemma eta2_mul_psi_prod (n : ℕ) :
    eqMod n
      (etaFin 2 n * (∏ k ∈ Finset.Icc 1 n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k))) ^ 2)
      (substPow 2 psiPS) := by
  set N := 2 * n + 2
  have hN : 1 ≤ N := by omega
  -- Define shifted term P'_j so that a_j * q^j = q^N * P'_j
  let P' : ℕ → PowerSeries ℤ := fun j =>
    Ring.inverse (etaFin 2 j * etaFin 2 (2 * N - j)) *
      (PowerSeries.X ^ (tri2 N j) * etaFin 2 (2 * N))
  have hP'_eq : ∀ j ≤ 2 * N,
      etaFin 2 j * etaFin 2 (2 * N - j) * P' j =
        PowerSeries.X ^ (tri2 N j) * etaFin 2 (2 * N) := by
    intro j _
    dsimp only [P']
    have hu : IsUnit (etaFin 2 j * etaFin 2 (2 * N - j)) :=
      (isUnit_etaFin 2 j (by omega)).mul (isUnit_etaFin 2 (2 * N - j) (by omega))
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  have hshift_term : ∀ j ≤ 2 * N,
      (cauchyQ N).coeff j * PowerSeries.X ^ j = PowerSeries.X ^ N * P' j := by
    intro j hj
    have hu : IsUnit (etaFin 2 j * etaFin 2 (2 * N - j)) :=
      (isUnit_etaFin 2 j (by omega)).mul (isUnit_etaFin 2 (2 * N - j) (by omega))
    have hmul :
        etaFin 2 j * etaFin 2 (2 * N - j) * ((cauchyQ N).coeff j * PowerSeries.X ^ j) =
          etaFin 2 j * etaFin 2 (2 * N - j) * (PowerSeries.X ^ N * P' j) := by
      calc
        etaFin 2 j * etaFin 2 (2 * N - j) * ((cauchyQ N).coeff j * PowerSeries.X ^ j)
            = (etaFin 2 j * etaFin 2 (2 * N - j) * (cauchyQ N).coeff j) * PowerSeries.X ^ j := by
              ring
        _ = (PowerSeries.X ^ (sqDist N j) * etaFin 2 (2 * N)) * PowerSeries.X ^ j := by
              rw [cauchyQ_coeff_formula N hN j hj]
        _ = PowerSeries.X ^ (sqDist N j + j) * etaFin 2 (2 * N) := by rw [pow_add]; ring
        _ = PowerSeries.X ^ N * (PowerSeries.X ^ (tri2 N j) * etaFin 2 (2 * N)) := by
              rw [sqDist_add_j, pow_add, mul_assoc]
        _ = PowerSeries.X ^ N * (etaFin 2 j * etaFin 2 (2 * N - j) * P' j) := by
              rw [← hP'_eq j hj]
        _ = etaFin 2 j * etaFin 2 (2 * N - j) * (PowerSeries.X ^ N * P' j) := by ring
    exact hu.mul_left_cancel hmul
  have hevalq :
      (cauchyQ N).eval PowerSeries.X =
        PowerSeries.X ^ N *
          (2 * (1 + PowerSeries.X ^ (2 * N)) *
            (∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k))) ^ 2) := by
    dsimp only [cauchyQ, cauchyA, cauchyB]
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod]
    have hA :
        ∏ k ∈ Finset.range N,
            Polynomial.eval PowerSeries.X
              (1 + Polynomial.C (PowerSeries.X ^ (2 * k + 1)) * Polynomial.X) =
          (1 + PowerSeries.X ^ (2 * N)) *
            ∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k)) := by
      have h1 : ∀ k ∈ Finset.range N,
          Polynomial.eval PowerSeries.X
            (1 + Polynomial.C (PowerSeries.X ^ (2 * k + 1)) * Polynomial.X) =
          (1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * (k + 1)) := by
        intro k _
        simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, ← pow_succ]
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      rw [Finset.prod_congr rfl h1]
      have hbij :
          ∏ k ∈ Finset.range N, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * (k + 1))) =
            ∏ m ∈ Finset.Icc 1 N, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * m)) := by
        refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro m hm; rw [Finset.mem_Icc] at hm
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      rw [hbij]
      have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp; omega)]
    have hB :
        ∏ k ∈ Finset.range N,
            Polynomial.eval PowerSeries.X
              (Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * k + 1))) =
          PowerSeries.X ^ N * 2 *
            ∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k)) := by
      have h1 : ∀ k ∈ Finset.range N,
          Polynomial.eval PowerSeries.X
            (Polynomial.X + Polynomial.C (PowerSeries.X ^ (2 * k + 1))) =
          PowerSeries.X * ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k)) := by
        intro k _
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        rw [mul_add, mul_one, ← pow_succ']
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hsplit : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      simp only [Nat.mul_zero, pow_zero]
      have h2 : (1 : PowerSeries ℤ) + 1 = 2 := by ring
      rw [h2, mul_assoc]
    rw [hA, hB]; ring
  have hsum_eq :
      2 * (1 + PowerSeries.X ^ (2 * N)) *
          (∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k))) ^ 2 =
        ∑ j ∈ Finset.range (2 * N + 1), P' j := by
    apply mul_left_cancel₀ (pow_ne_zero N PowerSeries.X_ne_zero)
    rw [← hevalq, cauchyQ_eval_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact hshift_term j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hP'_mod : ∀ j ∈ Finset.range (2 * N + 1),
      eqMod n (etaFin 2 n * P' j) (PowerSeries.X ^ (tri2 N j)) := by
    intro j hj
    have hjle : j ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hform := hP'_eq j hjle
    by_cases hle : tri2 N j ≤ n
    · have hjge : n ≤ j := by
        dsimp only [tri2] at hle
        by_cases h : j ≤ N
        · rw [if_pos h] at hle
          have : N - j ≤ n + 1 := by
            by_contra hbig
            have hge2 : n + 2 ≤ N - j := by omega
            have hge1 : n + 1 ≤ N - j - 1 := by omega
            have hprod : (n + 2) * (n + 1) ≤ (N - j) * (N - j - 1) := Nat.mul_le_mul hge2 hge1
            nlinarith
          omega
        · omega
      have h2Nj : n ≤ 2 * N - j := by
        dsimp only [tri2] at hle
        by_cases h : j ≤ N
        · omega
        · rw [if_neg h] at hle
          have : j - N ≤ n := by
            by_contra hbig
            have hge1 : n + 1 ≤ j - N := by omega
            have hprod : (n + 1) * (n + 2) ≤ (j - N) * (j - N + 1) :=
              Nat.mul_le_mul hge1 (by omega)
            nlinarith
          omega
      have h2N : n ≤ 2 * N := by omega
      have he1 := eqMod_etaFin_of_ge (s := 2) (by omega) hjge
      have he2 := eqMod_etaFin_of_ge (s := 2) (by omega) h2Nj
      have he3 := eqMod_etaFin_of_ge (s := 2) (by omega) h2N
      have hmul : eqMod n
          (etaFin 2 n * (etaFin 2 n * P' j))
          (etaFin 2 n * PowerSeries.X ^ (tri2 N j)) := by
        have h1 : eqMod n (etaFin 2 n * etaFin 2 n * P' j)
            (etaFin 2 j * etaFin 2 (2 * N - j) * P' j) :=
          eqMod_mul (eqMod_mul (eqMod_symm he1) (eqMod_symm he2)) (eqMod_refl n _)
        rw [mul_assoc (etaFin 2 n), hform, mul_comm (PowerSeries.X ^ (tri2 N j))] at h1
        exact eqMod_trans h1 (eqMod_mul he3 (eqMod_refl n _))
      exact eqMod_cancel_unit (isUnit_etaFin 2 n (by omega)) hmul
    · have hgt : n < tri2 N j := by omega
      have hz : eqMod n (etaFin 2 j * etaFin 2 (2 * N - j) * P' j) 0 := by
        rw [hform]
        have := eqMod_mul (eqMod_X_pow_zero hgt) (eqMod_refl n (etaFin 2 (2 * N)))
        rwa [zero_mul] at this
      have hp0 : eqMod n (P' j) 0 := by
        apply eqMod_cancel_unit ((isUnit_etaFin 2 j (by omega)).mul (isUnit_etaFin 2 (2 * N - j) (by omega)))
        rwa [mul_zero]
      have h1 : eqMod n (etaFin 2 n * P' j) 0 := by
        have := eqMod_mul (eqMod_refl n (etaFin 2 n)) hp0
        rwa [mul_zero] at this
      exact eqMod_trans h1 (eqMod_symm (eqMod_X_pow_zero hgt))
  have h2lhs : eqMod n
      (2 * (etaFin 2 n * (∏ k ∈ Finset.Icc 1 n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k))) ^ 2))
      (∑ j ∈ Finset.range (2 * N + 1), PowerSeries.X ^ (tri2 N j)) := by
    have hprod_eq : eqMod n
        (∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k)))
        (∏ k ∈ Finset.Icc 1 n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k))) := by
      have hsplit : Finset.Icc 1 (N - 1) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (N - 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (N - 1)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_Icc] at hk1 hk2; omega
      rw [hsplit, Finset.prod_union hdisj]
      have htail : eqMod n
          (∏ k ∈ Finset.Icc (n + 1) (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k))) 1 := by
        have := eqMod_prod (Finset.Icc (n + 1) (N - 1)) n
          (fun k => (1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k)) (fun _ => 1)
          (fun k hk => by
            rw [Finset.mem_Icc] at hk
            exact eqMod_one_add_X_pow (by omega))
        simpa using this
      have := eqMod_mul
        (eqMod_refl n (∏ k ∈ Finset.Icc 1 n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k)))) htail
      rwa [mul_one] at this
    have hfactor : eqMod n
        (2 * (etaFin 2 n * (∏ k ∈ Finset.Icc 1 n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k))) ^ 2))
        (etaFin 2 n * (2 * (1 + PowerSeries.X ^ (2 * N)) *
          (∏ k ∈ Finset.Icc 1 (N - 1), ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k))) ^ 2)) := by
      have h1 : eqMod n (1 : PowerSeries ℤ) (1 + PowerSeries.X ^ (2 * N)) :=
        eqMod_symm (eqMod_one_add_X_pow (by omega))
      have h2 := eqMod_mul (eqMod_refl n (etaFin 2 n * 2))
        (eqMod_mul h1 (eqMod_pow (eqMod_symm hprod_eq) 2))
      convert h2 using 1 <;> ring
    have hsum_mod : eqMod n
        (etaFin 2 n * (∑ j ∈ Finset.range (2 * N + 1), P' j))
        (∑ j ∈ Finset.range (2 * N + 1), PowerSeries.X ^ (tri2 N j)) := by
      rw [Finset.mul_sum]
      exact eqMod_sum _ _ _ _ hP'_mod
    rw [hsum_eq] at hfactor
    exact eqMod_trans hfactor hsum_mod
  have h2rhs : eqMod n
      (∑ j ∈ Finset.range (2 * N + 1), PowerSeries.X ^ (tri2 N j))
      (2 * substPow 2 psiPS) := by
    intro m hm
    rw [map_sum]
    have hrhs : PowerSeries.coeff m (2 * substPow 2 psiPS) =
        2 * PowerSeries.coeff m (substPow 2 psiPS) := by
      have : (2 : PowerSeries ℤ) = PowerSeries.C 2 := rfl
      rw [this, PowerSeries.coeff_C_mul]
    rw [hrhs, coeff_substPow]
    simp only [PowerSeries.coeff_X_pow]
    by_cases htri : ∃ k : ℕ, k * (k + 1) = m
    · rcases htri with ⟨k, hk⟩
      have hev : 2 ∣ m := by
        rw [← hk]; exact (Nat.even_mul_succ_self k).two_dvd
      have hdiv2 : m / 2 = k * (k + 1) / 2 := by rw [hk]
      rw [if_pos hev, hdiv2]
      have hpsi : PowerSeries.coeff (k * (k + 1) / 2) psiPS = 1 := by
        simp [psiPS]
      rw [hpsi, mul_one]
      have hkle : k < N := by
        have hNdef : N = 2 * n + 2 := rfl
        nlinarith
      have hpair : (Finset.range (2 * N + 1)).filter (fun j => m = tri2 N j) =
          {N - 1 - k, N + k} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, htj⟩
          have htj := htj.symm
          dsimp only [tri2] at htj
          by_cases h : j ≤ N
          · rw [if_pos h] at htj
            by_cases hjN : j = N
            · subst hjN
              simp only [Nat.sub_self, zero_mul] at htj
              have hk0 : k = 0 := by nlinarith
              subst hk0; right; omega
            · have hge1 : 1 ≤ N - j := by omega
              have hEq : (N - j - 1) * (N - j) = k * (k + 1) := by
                rw [mul_comm, hk]; exact htj
              have hkn : N - j - 1 = k := by
                have h1 : N - j = (N - j - 1) + 1 := by omega
                rw [h1] at hEq
                nlinarith
              left; omega
          · rw [if_neg h] at htj
            have hkn : j - N = k := by nlinarith
            right; omega
        · rintro (rfl | rfl)
          · refine ⟨by omega, ?_⟩
            dsimp only [tri2]; rw [if_pos (by omega)]
            have h1 : N - (N - 1 - k) = k + 1 := by omega
            rw [h1]; simp only [Nat.add_sub_cancel]; rw [mul_comm, hk]
          · refine ⟨by omega, ?_⟩
            dsimp only [tri2]
            by_cases hk0 : k = 0
            · subst hk0; rw [add_zero, if_pos (le_refl _)]; simp [← hk]
            · rw [if_neg (by omega)]
              have h1 : N + k - N = k := by omega
              rw [h1, hk]
      rw [← Finset.sum_filter, hpair, Finset.sum_pair (by omega : N - 1 - k ≠ N + k)]
      norm_num
    · have hzero : (if 2 ∣ m then PowerSeries.coeff (m / 2) psiPS else 0) = 0 := by
        split_ifs with hev
        · have hntri : ¬ ∃ k : ℕ, k * (k + 1) / 2 = m / 2 := by
            rintro ⟨k, hk⟩
            have hevk : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
            have h1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' hevk
            have h2 : 2 * (m / 2) = m := Nat.mul_div_cancel' hev
            exact htri ⟨k, by omega⟩
          simp [psiPS, hntri]
        · rfl
      rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro htj
      have htj := htj.symm
      dsimp only [tri2] at htj
      split_ifs at htj with h
      · by_cases hjN : j = N
        · subst hjN; simp at htj; exact htri ⟨0, by omega⟩
        · exact htri ⟨N - j - 1, by
            have : N - j - 1 + 1 = N - j := by omega
            rw [this, mul_comm]; exact htj⟩
      · exact htri ⟨j - N, htj⟩
  have h2 := eqMod_trans h2lhs h2rhs
  intro m hm
  have h2m := h2 m hm
  have hc : ∀ f : PowerSeries ℤ, PowerSeries.coeff m (2 * f) = 2 * PowerSeries.coeff m f := by
    intro f
    have : (2 : PowerSeries ℤ) = PowerSeries.C 2 := rfl
    rw [this, PowerSeries.coeff_C_mul]
  rw [hc, hc] at h2m
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2m

/-! ## Part 6: Combining the Two Product Identities -/

lemma eta2_mul_plus2 (n : ℕ) :
    etaFin 2 n * (∏ k ∈ Finset.Icc 1 n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k))) =
      etaFin 4 n := by
  dsimp only [etaFin]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h4 : (PowerSeries.X : PowerSeries ℤ) ^ (4 * k) =
      PowerSeries.X ^ (2 * k) * PowerSeries.X ^ (2 * k) := by
    rw [← pow_add]; congr 1; omega
  rw [h4]; ring

lemma eqMod_psi_eta (n : ℕ) :
    eqMod n (etaFin 4 n ^ 2) (etaFin 2 n * substPow 2 psiPS) := by
  have h := eqMod_mul (eqMod_refl n (etaFin 2 n)) (eta2_mul_psi_prod n)
  have hlhs : etaFin 2 n * (etaFin 2 n *
      (∏ k ∈ Finset.Icc 1 n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k))) ^ 2) =
      etaFin 4 n ^ 2 := by
    rw [← eta2_mul_plus2 n]; ring
  rw [hlhs] at h
  exact h

lemma eta1_mul_plus1 (n : ℕ) :
    etaFin 1 (2 * n) * (∏ k ∈ Finset.Icc 1 (2 * n), ((1 : PowerSeries ℤ) + PowerSeries.X ^ k)) =
      etaFin 2 (2 * n) := by
  dsimp only [etaFin]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h2 : (PowerSeries.X : PowerSeries ℤ) ^ (2 * k) =
      PowerSeries.X ^ k * PowerSeries.X ^ k := by
    rw [← pow_add]; congr 1; omega
  simp only [one_mul, h2]; ring

lemma plus1_split_even_odd (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 (2 * n), ((1 : PowerSeries ℤ) + PowerSeries.X ^ k) =
      (∏ k ∈ Finset.Icc 1 n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k))) *
        (∏ k ∈ Finset.range n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k + 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (2 * (n + 1)) =
        insert (2 * n + 2) (insert (2 * n + 1) (Finset.Icc 1 (2 * n))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc' : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        ih, hIcc', Finset.prod_insert (by simp), Finset.prod_range_succ]
    have h2n2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2n2]; ring

lemma eqMod_phi_eta (n : ℕ) :
    eqMod n (etaFin 1 n ^ 2 * etaFin 4 n ^ 2 * phiPS) (etaFin 2 n ^ 5) := by
  have hrel :
      etaFin 1 (2 * n) * etaFin 4 n *
          (∏ k ∈ Finset.range n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k + 1))) =
        etaFin 2 (2 * n) * etaFin 2 n := by
    rw [← eta2_mul_plus2 n, ← eta1_mul_plus1 n, plus1_split_even_odd n]
    ring
  have hrel_mod : eqMod n
      (etaFin 1 n * etaFin 4 n *
        (∏ k ∈ Finset.range n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k + 1))))
      (etaFin 2 n ^ 2) := by
    have he1 := eqMod_etaFin_of_ge (s := 1) (n := n) (N := 2 * n) (by omega) (by omega)
    have he2 := eqMod_etaFin_of_ge (s := 2) (n := n) (N := 2 * n) (by omega) (by omega)
    have hl := eqMod_mul (eqMod_mul (eqMod_symm he1) (eqMod_refl n (etaFin 4 n)))
      (eqMod_refl n (∏ k ∈ Finset.range n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k + 1))))
    rw [hrel] at hl
    have hr := eqMod_mul he2 (eqMod_refl n (etaFin 2 n))
    rw [← pow_two] at hr
    exact eqMod_trans hl hr
  have hsq := eqMod_mul (eqMod_refl n (etaFin 2 n)) (eqMod_pow hrel_mod 2)
  have hphi := eqMod_mul (eqMod_refl n (etaFin 1 n ^ 2 * etaFin 4 n ^ 2)) (eta2_mul_phi_prod n)
  have hl1 :
      etaFin 2 n * (etaFin 1 n * etaFin 4 n *
          ∏ k ∈ Finset.range n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k + 1))) ^ 2 =
        etaFin 1 n ^ 2 * etaFin 4 n ^ 2 *
          (etaFin 2 n * (∏ k ∈ Finset.range n, ((1 : PowerSeries ℤ) + PowerSeries.X ^ (2 * k + 1))) ^ 2) := by
    ring
  have hr1 : etaFin 2 n * (etaFin 2 n ^ 2) ^ 2 = etaFin 2 n ^ 5 := by ring
  rw [hl1, hr1] at hsq
  exact eqMod_trans (eqMod_symm hphi) hsq

lemma A079006_eq_psi_div_phi (n : ℕ) :
    A079006 n = PowerSeries.coeff n (substPow 2 psiPS * Ring.inverse phiPS) := by
  have hcomb : eqMod n
      (etaFin 1 n ^ 2 * etaFin 4 n ^ 4 * phiPS)
      (etaFin 2 n ^ 6 * substPow 2 psiPS) := by
    have h1 := eqMod_mul (eqMod_phi_eta n) (eqMod_psi_eta n)
    have hl :
        etaFin 1 n ^ 2 * etaFin 4 n ^ 2 * phiPS * etaFin 4 n ^ 2 =
          etaFin 1 n ^ 2 * etaFin 4 n ^ 4 * phiPS := by ring
    have hr :
        etaFin 2 n ^ 5 * (etaFin 2 n * substPow 2 psiPS) =
          etaFin 2 n ^ 6 * substPow 2 psiPS := by ring
    rw [hl, hr] at h1
    exact h1
  have hfin := eqMod_mul hcomb (eqMod_refl n (etaFinInv 2 n ^ 6 * Ring.inverse phiPS))
  have hl :
      etaFin 1 n ^ 2 * etaFin 4 n ^ 4 * phiPS * (etaFinInv 2 n ^ 6 * Ring.inverse phiPS) =
        etaFin 1 n ^ 2 * etaFin 4 n ^ 4 * etaFinInv 2 n ^ 6 := by
    calc
      etaFin 1 n ^ 2 * etaFin 4 n ^ 4 * phiPS * (etaFinInv 2 n ^ 6 * Ring.inverse phiPS)
          = etaFin 1 n ^ 2 * etaFin 4 n ^ 4 * etaFinInv 2 n ^ 6 *
              (phiPS * Ring.inverse phiPS) := by ring
      _ = etaFin 1 n ^ 2 * etaFin 4 n ^ 4 * etaFinInv 2 n ^ 6 * 1 := by
            rw [Ring.mul_inverse_cancel phiPS isUnit_phiPS]
      _ = etaFin 1 n ^ 2 * etaFin 4 n ^ 4 * etaFinInv 2 n ^ 6 := by ring
  have hr :
      etaFin 2 n ^ 6 * substPow 2 psiPS * (etaFinInv 2 n ^ 6 * Ring.inverse phiPS) =
        substPow 2 psiPS * Ring.inverse phiPS := by
    calc
      etaFin 2 n ^ 6 * substPow 2 psiPS * (etaFinInv 2 n ^ 6 * Ring.inverse phiPS)
          = (etaFin 2 n * etaFinInv 2 n) ^ 6 * (substPow 2 psiPS * Ring.inverse phiPS) := by
            rw [mul_pow]; ring
      _ = 1 ^ 6 * (substPow 2 psiPS * Ring.inverse phiPS) := by
            rw [etaFin_mul_etaFinInv 2 n (by omega)]
      _ = substPow 2 psiPS * Ring.inverse phiPS := by simp
  rw [hl, hr] at hfin
  exact hfin n (le_refl n)

end A079006Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a079006.main := by
  intro n
  rw [A079006Proof.A079006_eq_psi_div_phi n, A079006Proof.coeff_4n1_diff n]
