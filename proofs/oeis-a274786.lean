import OMAStatements.S_oeis_a274786
import Mathlib

namespace OMA.S_oeis_a274786.Proof

/-! ### Part 1: Diagonal of `(1 - P)⁻¹` -/

private noncomputable def A_mv : MvPowerSeries (Fin 4) ℚ :=
  MvPowerSeries.X 0 + MvPowerSeries.X 1 + 1

private noncomputable def B_mv : MvPowerSeries (Fin 4) ℚ :=
  (MvPowerSeries.X 0 + 1) * (MvPowerSeries.X 1 + 1)

private lemma P_eq :
    P = MvPowerSeries.X 2 * A_mv + MvPowerSeries.X 3 * B_mv := by
  unfold P A_mv B_mv
  ring

private def yzDeg (d : Fin 4 →₀ ℕ) : ℕ := d 2 + d 3

private def IsYZHomog (f : MvPowerSeries (Fin 4) ℚ) (m : ℕ) : Prop :=
  ∀ d : Fin 4 →₀ ℕ, MvPowerSeries.coeff d f ≠ 0 → yzDeg d = m

private lemma isYZHomog_one : IsYZHomog 1 0 := by
  intro d hd
  have h1 : MvPowerSeries.coeff d (1 : MvPowerSeries (Fin 4) ℚ) = if d = 0 then 1 else 0 := by
    rw [MvPowerSeries.coeff_one]
  rw [h1] at hd
  have hd0 : d = 0 := by by_contra h; simp [h] at hd
  subst hd0; simp [yzDeg]

private lemma isYZHomog_X (i : Fin 4) :
    IsYZHomog (MvPowerSeries.X i) (if i = 2 ∨ i = 3 then 1 else 0) := by
  intro d hd
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial] at hd
  have hd_eq : d = Finsupp.single i 1 := by by_contra h; simp [h] at hd
  subst hd_eq
  fin_cases i <;> simp [yzDeg]

private lemma isYZHomog_add {f g : MvPowerSeries (Fin 4) ℚ} {m : ℕ}
    (hf : IsYZHomog f m) (hg : IsYZHomog g m) : IsYZHomog (f + g) m := by
  intro d hd
  rw [map_add] at hd
  by_cases h1 : MvPowerSeries.coeff d f = 0
  · rw [h1, zero_add] at hd; exact hg d hd
  · exact hf d h1

private lemma isYZHomog_mul {f g : MvPowerSeries (Fin 4) ℚ} {m k : ℕ}
    (hf : IsYZHomog f m) (hg : IsYZHomog g k) : IsYZHomog (f * g) (m + k) := by
  intro d hd
  rw [MvPowerSeries.coeff_mul] at hd
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have h1 : MvPowerSeries.coeff p.1 f ≠ 0 := left_ne_zero_of_mul hpne
  have h2 : MvPowerSeries.coeff p.2 g ≠ 0 := right_ne_zero_of_mul hpne
  have hadd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hyz : yzDeg d = yzDeg p.1 + yzDeg p.2 := by
    rw [← hadd]; simp only [yzDeg, Finsupp.add_apply]; omega
  rw [hyz, hf p.1 h1, hg p.2 h2]

private lemma isYZHomog_pow {f : MvPowerSeries (Fin 4) ℚ} {m : ℕ}
    (hf : IsYZHomog f m) : ∀ k : ℕ, IsYZHomog (f ^ k) (m * k)
  | 0 => by simpa using isYZHomog_one
  | k + 1 => by
    rw [pow_succ, Nat.mul_succ]
    exact isYZHomog_mul (isYZHomog_pow hf k) hf

private lemma isYZHomog_A : IsYZHomog A_mv 0 :=
  isYZHomog_add (isYZHomog_add (isYZHomog_X 0) (isYZHomog_X 1)) isYZHomog_one

private lemma isYZHomog_B : IsYZHomog B_mv 0 :=
  isYZHomog_mul (isYZHomog_add (isYZHomog_X 0) isYZHomog_one)
    (isYZHomog_add (isYZHomog_X 1) isYZHomog_one)

private lemma isYZHomog_P : IsYZHomog P 1 := by
  rw [P_eq]
  exact isYZHomog_add (isYZHomog_mul (isYZHomog_X 2) isYZHomog_A)
    (isYZHomog_mul (isYZHomog_X 3) isYZHomog_B)

private lemma coeff_mul_eq_zero_of_yzDeg_lt {f g : MvPowerSeries (Fin 4) ℚ} {m : ℕ}
    (hg : IsYZHomog g m) {d : Fin 4 →₀ ℕ} (hd : yzDeg d < m) :
    MvPowerSeries.coeff d (f * g) = 0 := by
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hadd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hyz : yzDeg p.2 ≤ yzDeg d := by
    rw [← hadd]; simp only [yzDeg, Finsupp.add_apply]; omega
  have h0 : MvPowerSeries.coeff p.2 g = 0 := by
    by_contra hne
    have := hg p.2 hne
    omega
  rw [h0, mul_zero]

private lemma constantCoeff_one_sub_P : MvPowerSeries.constantCoeff (1 - P) = 1 := by
  have hP0 : MvPowerSeries.constantCoeff P = 0 := by
    have : MvPowerSeries.constantCoeff P = MvPowerSeries.coeff 0 P := rfl
    rw [this]
    by_contra hne
    have := isYZHomog_P 0 hne
    simp [yzDeg] at this
  rw [map_sub, map_one, hP0, sub_zero]

private lemma a_eq_coeff_P_pow (n : ℕ) :
    a n = MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (fun _ => n)) (P ^ (2 * n)) := by
  set d := Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n)
  have hdyz : yzDeg d = 2 * n := by
    simp [d, yzDeg]; omega
  have hinv : (1 - P)⁻¹ * (1 - P) = 1 :=
    MvPowerSeries.inv_mul_cancel (1 - P) (by rw [constantCoeff_one_sub_P]; norm_num)
  have hgeom : (1 - P) * (∑ m ∈ Finset.range (2 * n + 1), P ^ m) = 1 - P ^ (2 * n + 1) := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    have h1 : ∀ m, P * P ^ m = P ^ (m + 1) := fun m => (pow_succ' P m).symm
    simp_rw [h1]
    have hsub := Finset.sum_range_sub (fun m => P ^ m) (2 * n + 1)
    rw [pow_zero] at hsub
    have hneg : (∑ x ∈ Finset.range (2 * n + 1), P ^ x) -
        ∑ x ∈ Finset.range (2 * n + 1), P ^ (x + 1) =
        -(∑ x ∈ Finset.range (2 * n + 1), (P ^ (x + 1) - P ^ x)) := by
      rw [Finset.sum_sub_distrib]; abel
    rw [hneg, hsub]; abel
  have hdecomp : (1 - P)⁻¹ = (∑ m ∈ Finset.range (2 * n + 1), P ^ m) +
      (1 - P)⁻¹ * P ^ (2 * n + 1) := by
    have hmul : (1 - P)⁻¹ * ((1 - P) * (∑ m ∈ Finset.range (2 * n + 1), P ^ m)) =
        (1 - P)⁻¹ * (1 - P ^ (2 * n + 1)) := congrArg ((1 - P)⁻¹ * ·) hgeom
    rw [← mul_assoc, hinv, one_mul, mul_sub, mul_one] at hmul
    linear_combination -hmul
  unfold a
  rw [hdecomp, map_add]
  have hrem : MvPowerSeries.coeff d ((1 - P)⁻¹ * P ^ (2 * n + 1)) = 0 := by
    apply coeff_mul_eq_zero_of_yzDeg_lt (m := 2 * n + 1)
    · simpa using isYZHomog_pow isYZHomog_P (2 * n + 1)
    · omega
  rw [hrem, add_zero, map_sum]
  rw [Finset.sum_eq_single (2 * n)]
  · intro m hm hne
    have hhom : IsYZHomog (P ^ m) m := by simpa using isYZHomog_pow isYZHomog_P m
    by_contra hc
    have := hhom d hc
    omega
  · intro hnot
    exfalso; exact hnot (Finset.mem_range.mpr (by omega))

private lemma mv_X_pow_eq_monomial (i : Fin 4) (k : ℕ) :
    (MvPowerSeries.X i : MvPowerSeries (Fin 4) ℚ) ^ k =
      MvPowerSeries.monomial (Finsupp.single i k) 1 := by
  induction k with
  | zero => simp [MvPowerSeries.monomial_zero_eq_C]
  | succ k ih =>
    rw [pow_succ, ih, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one,
      ← Finsupp.single_add]

private lemma coeff_monomial_mul_one {s d : Fin 4 →₀ ℕ} (f : MvPowerSeries (Fin 4) ℚ) :
    MvPowerSeries.coeff d (MvPowerSeries.monomial s (1 : ℚ) * f) =
      if s ≤ d then MvPowerSeries.coeff (d - s) f else 0 := by
  rw [MvPowerSeries.coeff_mul]
  by_cases hle : s ≤ d
  · rw [if_pos hle]
    rw [Finset.sum_eq_single (s, d - s)]
    · rw [MvPowerSeries.coeff_monomial_same, one_mul]
    · intro p hp hne
      by_cases hp1 : p.1 = s
      · have hadd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hp2 : p.2 = d - s := by
          ext i; have := Finsupp.ext_iff.mp hadd i
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, hp1] at this ⊢
          omega
        exact absurd (Prod.ext hp1 hp2) hne
      · rw [MvPowerSeries.coeff_monomial_ne hp1, zero_mul]
    · intro hnot
      exfalso; apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      exact add_tsub_cancel_of_le hle
  · rw [if_neg hle]
    apply Finset.sum_eq_zero
    intro p hp
    by_cases hp1 : p.1 = s
    · exfalso; apply hle
      have hadd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [← hadd, hp1]; exact le_self_add
    · rw [MvPowerSeries.coeff_monomial_ne hp1, zero_mul]

private lemma coeff_monomial_mul_monomial_coeff (s1 s2 d : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff d
      (MvPowerSeries.monomial s1 (1 : ℚ) * MvPowerSeries.monomial s2 (1 : ℚ)) =
      if d = s1 + s2 then 1 else 0 := by
  rw [MvPowerSeries.monomial_mul_monomial, mul_one, MvPowerSeries.coeff_monomial]

private lemma diag_eq_product_sum (n : ℕ) :
    a n = (Nat.choose (2 * n) n : ℚ) *
      ∑ k ∈ Finset.range (n + 1),
        ((Nat.choose n k : ℚ) ^ 2 * (Nat.choose (n + k) k : ℚ)) := by
  rw [a_eq_coeff_P_pow, P_eq, add_pow]
  set d := Finsupp.equivFunOnFinite.symm (fun _ : Fin 4 => n)
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range (2 * n + 1),
      MvPowerSeries.coeff d
        ((MvPowerSeries.X 2 * A_mv) ^ j * (MvPowerSeries.X 3 * B_mv) ^ (2 * n - j) *
          (((2 * n).choose j : ℕ) : MvPowerSeries (Fin 4) ℚ)) =
      if j = n then
        ((2 * n).choose n : ℚ) *
          MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 n) (A_mv ^ n * B_mv ^ n)
      else 0 := by
    intro j hj
    have hjle : j ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hre : (MvPowerSeries.X 2 * A_mv) ^ j * (MvPowerSeries.X 3 * B_mv) ^ (2 * n - j) *
        (((2 * n).choose j : ℕ) : MvPowerSeries (Fin 4) ℚ) =
        ((2 * n).choose j : ℚ) •
          (MvPowerSeries.monomial (Finsupp.single 2 j + Finsupp.single 3 (2 * n - j)) (1 : ℚ) *
            (A_mv ^ j * B_mv ^ (2 * n - j))) := by
      have hsm : ∀ (c : ℕ) (x : MvPowerSeries (Fin 4) ℚ),
          x * (c : MvPowerSeries (Fin 4) ℚ) = (c : ℚ) • x := fun c x => by
        rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
      rw [hsm]
      congr 1
      rw [mul_pow, mul_pow, mv_X_pow_eq_monomial, mv_X_pow_eq_monomial]
      calc (MvPowerSeries.monomial (Finsupp.single 2 j) 1 * A_mv ^ j) *
            (MvPowerSeries.monomial (Finsupp.single 3 (2 * n - j)) 1 * B_mv ^ (2 * n - j))
          = (MvPowerSeries.monomial (Finsupp.single 2 j) 1 *
              MvPowerSeries.monomial (Finsupp.single 3 (2 * n - j)) 1) *
            (A_mv ^ j * B_mv ^ (2 * n - j)) := by ring
        _ = MvPowerSeries.monomial (Finsupp.single 2 j + Finsupp.single 3 (2 * n - j)) 1 *
            (A_mv ^ j * B_mv ^ (2 * n - j)) := by
            rw [MvPowerSeries.monomial_mul_monomial, mul_one]
    rw [hre, map_smul, coeff_monomial_mul_one]
    set s := Finsupp.single (2 : Fin 4) j + Finsupp.single (3 : Fin 4) (2 * n - j)
    have hs_le : s ≤ d ↔ j = n := by
      constructor
      · intro hle
        have h2 : s 2 ≤ d 2 := hle 2
        have h3 : s 3 ≤ d 3 := hle 3
        have hd2 : d 2 = n := by simp [d]
        have hd3 : d 3 = n := by simp [d]
        simp only [s, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3)] at h2 h3
        omega
      · intro hjn i
        fin_cases i <;> simp [s, d, hjn]
        omega
    by_cases hjn : j = n
    · rw [if_pos (hs_le.mpr hjn), if_pos hjn]
      have hsub : d - s = Finsupp.single 0 n + Finsupp.single 1 n := by
        ext i; fin_cases i <;> simp [s, d, hjn]
        omega
      rw [hsub, hjn, show 2 * n - n = n by omega, smul_eq_mul]
    · rw [if_neg (fun h => hjn (hs_le.mp h)), if_neg hjn, smul_zero]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_range, show n < 2 * n + 1 by omega, ↓reduceIte]
  congr 1
  -- Compute coeff (single 0 n + single 1 n) (A_mv^n * B_mv^n)
  set d01 : Fin 4 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 n
  have hA_exp : A_mv ^ n = ∑ r ∈ Finset.range (n + 1),
      ∑ a ∈ Finset.range (r + 1),
        ((n.choose r * r.choose a : ℕ) : ℚ) •
          MvPowerSeries.monomial (Finsupp.single 0 a + Finsupp.single 1 (r - a)) (1 : ℚ) := by
    unfold A_mv
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro r _
    rw [one_pow, mul_one, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [mv_X_pow_eq_monomial, mv_X_pow_eq_monomial, MvPowerSeries.monomial_mul_monomial, mul_one]
    have hsm : ∀ (c : ℕ) (x : MvPowerSeries (Fin 4) ℚ),
        x * (c : MvPowerSeries (Fin 4) ℚ) = (c : ℚ) • x := fun c x => by
      rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
    rw [hsm, hsm, smul_smul, Nat.cast_mul]
  have hB_exp : B_mv ^ n = ∑ i ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.range (n + 1),
        ((n.choose i * n.choose j : ℕ) : ℚ) •
          MvPowerSeries.monomial (Finsupp.single 0 i + Finsupp.single 1 j) (1 : ℚ) := by
    unfold B_mv
    rw [mul_pow, add_pow, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [one_pow, mul_one, one_pow, mul_one, mv_X_pow_eq_monomial, mv_X_pow_eq_monomial]
    have hsm : ∀ (c : ℕ) (x : MvPowerSeries (Fin 4) ℚ),
        x * (c : MvPowerSeries (Fin 4) ℚ) = (c : ℚ) • x := fun c x => by
      rw [mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
    rw [hsm, hsm, smul_mul_smul_comm, MvPowerSeries.monomial_mul_monomial, mul_one, Nat.cast_mul]
  rw [hA_exp, hB_exp, Finset.sum_mul, map_sum]
  have hinner : ∀ r ∈ Finset.range (n + 1),
      MvPowerSeries.coeff d01
        ((∑ a ∈ Finset.range (r + 1),
            ((n.choose r * r.choose a : ℕ) : ℚ) •
              MvPowerSeries.monomial (Finsupp.single 0 a + Finsupp.single 1 (r - a)) 1) *
          ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            ((n.choose i * n.choose j : ℕ) : ℚ) •
              MvPowerSeries.monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1) =
      ∑ a ∈ Finset.range (r + 1),
        ((n.choose r * r.choose a * n.choose (n - a) * n.choose (n - (r - a)) : ℕ) : ℚ) := by
    intro r hr
    have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hale : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Finset.mul_sum, map_sum]
    have hi_term : ∀ i ∈ Finset.range (n + 1),
        MvPowerSeries.coeff d01
          (((n.choose r * r.choose a : ℕ) : ℚ) •
            MvPowerSeries.monomial (Finsupp.single 0 a + Finsupp.single 1 (r - a)) 1 *
            ∑ j ∈ Finset.range (n + 1),
              ((n.choose i * n.choose j : ℕ) : ℚ) •
                MvPowerSeries.monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1) =
        if i = n - a then
          ((n.choose r * r.choose a * n.choose (n - a) * n.choose (n - (r - a)) : ℕ) : ℚ)
        else 0 := by
      intro i _
      rw [Finset.mul_sum, map_sum]
      have hj_term : ∀ j ∈ Finset.range (n + 1),
          MvPowerSeries.coeff d01
            (((n.choose r * r.choose a : ℕ) : ℚ) •
              MvPowerSeries.monomial (Finsupp.single 0 a + Finsupp.single 1 (r - a)) 1 *
              ((n.choose i * n.choose j : ℕ) : ℚ) •
                MvPowerSeries.monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1) =
          if i = n - a ∧ j = n - (r - a) then
            ((n.choose r * r.choose a * n.choose i * n.choose j : ℕ) : ℚ)
          else 0 := by
        intro j _
        rw [smul_mul_smul_comm, map_smul, coeff_monomial_mul_monomial_coeff]
        have heq_iff : d01 = Finsupp.single 0 a + Finsupp.single 1 (r - a) +
            (Finsupp.single 0 i + Finsupp.single 1 j) ↔ i = n - a ∧ j = n - (r - a) := by
          constructor
          · intro h
            have h0 := Finsupp.ext_iff.mp h 0
            have h1 := Finsupp.ext_iff.mp h 1
            simp only [d01, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0)] at h0 h1
            omega
          · rintro ⟨rfl, rfl⟩
            ext m; fin_cases m <;> simp [d01] <;> omega
        rw [if_congr heq_iff rfl rfl]
        split_ifs
        · simp [smul_eq_mul, Nat.cast_mul]; ring
        · simp
      rw [Finset.sum_congr rfl hj_term]
      by_cases hi : i = n - a
      · subst hi
        simp only [true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_range,
          show n - (r - a) < n + 1 by omega]
      · simp [hi]
    rw [Finset.sum_congr rfl hi_term]
    simp only [Finset.sum_ite_eq', Finset.mem_range, show n - a < n + 1 by omega, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner]
  -- Swap sum: ∑_{r=0}^n ∑_{a=0}^r ... = ∑_{a=0}^n ∑_{b=0}^{n-a} ...
  have hnat : (∑ r ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (r + 1),
        n.choose r * r.choose a * n.choose (n - a) * n.choose (n - (r - a))) =
      ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * (n + k).choose k := by
    have hswap : (∑ r ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (r + 1),
          n.choose r * r.choose a * n.choose (n - a) * n.choose (n - (r - a))) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - a + 1),
          n.choose a * n.choose (n - a) * ((n - a).choose b * n.choose (n - b)) := by
      have h1 : ∀ a ∈ Finset.range (n + 1), ∀ b ∈ Finset.range (n - a + 1),
          n.choose (a + b) * (a + b).choose a * n.choose (n - a) * n.choose (n - (a + b - a)) =
          n.choose a * n.choose (n - a) * ((n - a).choose b * n.choose (n - b)) := by
        intro a ha b hb
        have hale : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hble : a + b ≤ n := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb); omega
        have hcm : n.choose (a + b) * (a + b).choose a = n.choose a * (n - a).choose b := by
          have := Nat.choose_mul (n := n) (Nat.le_add_right a b)
          simpa [Nat.add_sub_cancel_left] using this
        rw [Nat.add_sub_cancel_left, hcm]; ring
      trans (∑ p ∈ (Finset.range (n + 1)).sigma (fun r => Finset.range (r + 1)),
          n.choose p.1 * p.1.choose p.2 * n.choose (n - p.2) * n.choose (n - (p.1 - p.2)))
      · rw [Finset.sum_sigma]
      trans (∑ q ∈ (Finset.range (n + 1)).sigma (fun a => Finset.range (n - a + 1)),
          n.choose (q.1 + q.2) * (q.1 + q.2).choose q.1 * n.choose (n - q.1) *
            n.choose (n - (q.1 + q.2 - q.1)))
      · refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 - p.2⟩) (fun q => ⟨q.1 + q.2, q.1⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
        · rintro ⟨r, a⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
        · rintro ⟨a, b⟩ hq
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
          dsimp only; rw [hadd]
      · rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h1 a ha b hb
    rw [hswap]
    have hvand : ∀ a ∈ Finset.range (n + 1),
        (∑ b ∈ Finset.range (n - a + 1),
          n.choose a * n.choose (n - a) * ((n - a).choose b * n.choose (n - b))) =
        n.choose (n - a) ^ 2 * (n + (n - a)).choose (n - a) := by
      intro a ha
      have hale : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [← Finset.mul_sum, Nat.choose_symm hale, ← sq]
      have hsum : (∑ b ∈ Finset.range (n - a + 1), (n - a).choose b * n.choose (n - b)) =
          ((n - a) + n).choose n := by
        rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y => (n - a).choose x * n.choose y) n, Nat.succ_eq_add_one]
        apply Finset.sum_subset (Finset.range_mono (by omega : n - a + 1 ≤ n + 1))
        intro b _ hbnot
        have hgt : n - a < b := by simp only [Finset.mem_range] at hbnot; omega
        rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
      rw [hsum, add_comm (n - a) n]
      congr 1
      rw [← Nat.choose_symm (Nat.le_add_right n (n - a)), Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl hvand]
    refine Finset.sum_nbij' (fun a => n - a) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [Finset.mem_range] at ha ⊢; omega
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro a ha; simp only [Finset.mem_range] at ha; omega
    · intro k hk; simp only [Finset.mem_range] at hk; omega
    · intro a ha; rfl
  have hcast : (∑ r ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (r + 1),
      ((n.choose r * r.choose a * n.choose (n - a) * n.choose (n - (r - a)) : ℕ) : ℚ)) =
      ((∑ r ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (r + 1),
        n.choose r * r.choose a * n.choose (n - a) * n.choose (n - (r - a)) : ℕ) : ℚ) := by
    push_cast; rfl
  rw [hcast, hnat]
  push_cast; rfl

/-! ### Part 2: Legendre ODE and Clausen's square identity -/

private lemma legendre_rec (n : ℕ) :
    Polynomial.C ((n + 2 : ℕ) : ℚ) * legendrePoly (n + 2) =
      Polynomial.C ((2 * n + 3 : ℕ) : ℚ) * Polynomial.X * legendrePoly (n + 1) -
      Polynomial.C ((n + 1 : ℕ) : ℚ) * legendrePoly n := by
  have hne : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  simp only [legendrePoly, mul_sub, ← mul_assoc, ← map_mul]
  congr 1
  · congr 2; exact congrArg Polynomial.C (mul_div_cancel₀ _ hne)
  · congr 1; exact congrArg Polynomial.C (mul_div_cancel₀ _ hne)

private lemma legendre_eval_one : ∀ n : ℕ, (legendrePoly n).eval 1 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [legendrePoly]
    | 1 => simp [legendrePoly]
    | n + 2 =>
      have hrec := congrArg (Polynomial.eval 1) (legendre_rec n)
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, mul_one] at hrec
      rw [ih (n + 1) (by omega), ih n (by omega)] at hrec
      have hne : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have h1 : ((n + 2 : ℕ) : ℚ) * (legendrePoly (n + 2)).eval 1 = ((n + 2 : ℕ) : ℚ) * 1 := by
        push_cast at hrec ⊢; linarith
      exact mul_left_cancel₀ hne h1

private lemma legendre_comp_neg_X :
    ∀ n : ℕ, (legendrePoly n).comp (-Polynomial.X) = (-1) ^ n * legendrePoly n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [legendrePoly]
    | 1 => simp [legendrePoly]
    | n + 2 =>
      have hrec := congrArg (fun p => p.comp (-Polynomial.X)) (legendre_rec n)
      simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.C_comp,
        Polynomial.X_comp] at hrec
      rw [ih (n + 1) (by omega), ih n (by omega)] at hrec
      have hne : Polynomial.C ((n + 2 : ℕ) : ℚ) ≠ 0 := by
        rw [ne_eq, Polynomial.C_eq_zero]; positivity
      have h1 : Polynomial.C ((n + 2 : ℕ) : ℚ) * (legendrePoly (n + 2)).comp (-Polynomial.X) =
          Polynomial.C ((n + 2 : ℕ) : ℚ) * ((-1) ^ (n + 2) * legendrePoly (n + 2)) := by
        rw [hrec, mul_left_comm (Polynomial.C ((n + 2 : ℕ) : ℚ)), legendre_rec n, pow_succ, pow_succ]
        ring
      exact mul_left_cancel₀ hne h1

private lemma legendre_deriv_ab :
    ∀ n : ℕ,
      Polynomial.derivative (legendrePoly (n + 1)) -
          Polynomial.X * Polynomial.derivative (legendrePoly n) =
        Polynomial.C ((n + 1 : ℕ) : ℚ) * legendrePoly n ∧
      Polynomial.X * Polynomial.derivative (legendrePoly (n + 1)) -
          Polynomial.derivative (legendrePoly n) =
        Polynomial.C ((n + 1 : ℕ) : ℚ) * legendrePoly (n + 1) := by
  intro n
  induction n with
  | zero =>
    simp [legendrePoly]
  | succ n ih =>
    rcases ih with ⟨hA, hB⟩
    have hd := congrArg Polynomial.derivative (legendre_rec n)
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_mul, zero_add, mul_one] at hd
    have hne : Polynomial.C ((n + 2 : ℕ) : ℚ) ≠ 0 := by
      rw [ne_eq, Polynomial.C_eq_zero]; positivity
    have hC1 : Polynomial.C ((2 * n + 3 : ℕ) : ℚ) =
        Polynomial.C ((n + 2 : ℕ) : ℚ) + Polynomial.C ((n + 1 : ℕ) : ℚ) := by
      rw [← map_add]; congr 1; push_cast; ring
    have hC2 : Polynomial.C ((n + 2 : ℕ) : ℚ) * Polynomial.C ((n + 2 : ℕ) : ℚ) =
        Polynomial.C ((2 * n + 3 : ℕ) : ℚ) +
          Polynomial.C ((n + 1 : ℕ) : ℚ) * Polynomial.C ((n + 1 : ℕ) : ℚ) := by
      rw [← map_mul, ← map_mul, ← map_add]; congr 1; push_cast; ring
    have hA' : Polynomial.derivative (legendrePoly (n + 2)) -
        Polynomial.X * Polynomial.derivative (legendrePoly (n + 1)) =
        Polynomial.C ((n + 2 : ℕ) : ℚ) * legendrePoly (n + 1) := by
      apply mul_left_cancel₀ hne
      linear_combination hd + Polynomial.C ((n + 1 : ℕ) : ℚ) * hB +
        hC1 * Polynomial.X * Polynomial.derivative (legendrePoly (n + 1)) -
        hC2 * legendrePoly (n + 1)
    have hB' : Polynomial.X * Polynomial.derivative (legendrePoly (n + 2)) -
        Polynomial.derivative (legendrePoly (n + 1)) =
        Polynomial.C ((n + 2 : ℕ) : ℚ) * legendrePoly (n + 2) := by
      have hrec := legendre_rec n
      linear_combination Polynomial.X * hA' + Polynomial.X * hB - hA - hrec -
        hC1 * Polynomial.X * legendrePoly (n + 1)
    exact ⟨hA', hB'⟩

private lemma legendre_ode (n : ℕ) :
    (1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.derivative (legendrePoly n)) -
      2 * Polynomial.X * Polynomial.derivative (legendrePoly n) +
      Polynomial.C ((n * (n + 1) : ℕ) : ℚ) * legendrePoly n = 0 := by
  cases n with
  | zero => simp [legendrePoly]
  | succ n =>
    rcases legendre_deriv_ab n with ⟨hA, hB⟩
    have h1 : (1 - Polynomial.X ^ 2) * Polynomial.derivative (legendrePoly (n + 1)) =
        Polynomial.C ((n + 1 : ℕ) : ℚ) * (legendrePoly n - Polynomial.X * legendrePoly (n + 1)) := by
      linear_combination hA - Polynomial.X * hB
    have hd := congrArg Polynomial.derivative h1
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
      zero_mul, zero_add, mul_one, Nat.cast_ofNat, zero_sub, map_ofNat] at hd
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hd
    have hC : Polynomial.C (((n + 1) * (n + 2) : ℕ) : ℚ) =
        Polynomial.C ((n + 1 : ℕ) : ℚ) * Polynomial.C ((n + 1 : ℕ) : ℚ) +
        Polynomial.C ((n + 1 : ℕ) : ℚ) := by
      rw [← map_mul, ← map_add]; congr 1; push_cast; ring
    linear_combination hd - Polynomial.C ((n + 1 : ℕ) : ℚ) * hB + hC * legendrePoly (n + 1)

private noncomputable def uPoly : Polynomial ℚ :=
  Polynomial.C (1 / 4 : ℚ) * (Polynomial.X ^ 2 - 1)

private noncomputable def diffOp (n : ℕ) (z : Polynomial ℚ) : Polynomial ℚ :=
  let lam := Polynomial.C ((n * (n + 1) : ℕ) : ℚ)
  let d1 := Polynomial.derivative z
  let d2 := Polynomial.derivative d1
  let d3 := Polynomial.derivative d2
  (1 - Polynomial.X ^ 2) ^ 2 * d3 -
    6 * Polynomial.X * (1 - Polynomial.X ^ 2) * d2 +
    (4 * Polynomial.X ^ 2 + (4 * lam - 2) * (1 - Polynomial.X ^ 2)) * d1 -
    4 * lam * Polynomial.X * z

private lemma diffOp_add (n : ℕ) (z1 z2 : Polynomial ℚ) :
    diffOp n (z1 + z2) = diffOp n z1 + diffOp n z2 := by
  unfold diffOp; simp only [map_add]; ring

private lemma diffOp_sub (n : ℕ) (z1 z2 : Polynomial ℚ) :
    diffOp n (z1 - z2) = diffOp n z1 - diffOp n z2 := by
  unfold diffOp; simp only [map_sub]; ring

private lemma diffOp_C_mul (n : ℕ) (c : ℚ) (z : Polynomial ℚ) :
    diffOp n (Polynomial.C c * z) = Polynomial.C c * diffOp n z := by
  unfold diffOp
  simp only [Polynomial.derivative_C_mul]
  ring

private lemma diffOp_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → Polynomial ℚ) :
    diffOp n (∑ i ∈ s, f i) = ∑ i ∈ s, diffOp n (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [diffOp]
  | insert a s ha ih => rw [Finset.sum_insert ha, diffOp_add, ih, Finset.sum_insert ha]

private lemma diffOp_legendre_sq (n : ℕ) : diffOp n (legendrePoly n ^ 2) = 0 := by
  set y := legendrePoly n
  set y1 := Polynomial.derivative y
  set y2 := Polynomial.derivative y1
  set y3 := Polynomial.derivative y2
  set lam := Polynomial.C ((n * (n + 1) : ℕ) : ℚ)
  have hode : (1 - Polynomial.X ^ 2) * y2 - 2 * Polynomial.X * y1 + lam * y = 0 := legendre_ode n
  have hode' : (1 - Polynomial.X ^ 2) * y3 - 4 * Polynomial.X * y2 + (lam - 2) * y1 = 0 := by
    have hd := congrArg Polynomial.derivative hode
    have hdlam : Polynomial.derivative lam = 0 := Polynomial.derivative_C
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_one, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_ofNat, hdlam, zero_mul, zero_add, mul_one,
      Nat.cast_ofNat, map_ofNat, zero_sub, map_zero] at hd
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hd
    linear_combination hd
  have hd1 : Polynomial.derivative (y ^ 2) = 2 * y * y1 := by
    rw [Polynomial.derivative_pow, show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat,
      map_ofNat]
  have hd2 : Polynomial.derivative (Polynomial.derivative (y ^ 2)) = 2 * y1 ^ 2 + 2 * y * y2 := by
    rw [hd1]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add]
    change (2 * y1) * y1 + (2 * y) * y2 = 2 * y1 ^ 2 + 2 * y * y2
    ring
  have hd3 : Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (y ^ 2))) =
      6 * y1 * y2 + 2 * y * y3 := by
    rw [hd2]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_ofNat, zero_mul, zero_add, Nat.cast_ofNat, map_ofNat]
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    change 2 * (2 * y1 * y2) + (2 * y1 * y2 + 2 * y * y3) = 6 * y1 * y2 + 2 * y * y3
    ring
  unfold diffOp
  dsimp only
  rw [hd3, hd2, hd1]
  linear_combination
    2 * (1 - Polynomial.X ^ 2) * y * hode' +
    (6 * (1 - Polynomial.X ^ 2) * y1 - 4 * Polynomial.X * y) * hode

private lemma derivative_uPoly :
    Polynomial.derivative uPoly = Polynomial.C (1 / 2 : ℚ) * Polynomial.X := by
  unfold uPoly
  simp only [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_X, Polynomial.derivative_one, mul_one, sub_zero, Nat.cast_ofNat]
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, ← mul_assoc, ← map_mul]
  congr 1; norm_num

private lemma diffOp_uPoly_pow (n k : ℕ) :
    diffOp n (uPoly ^ k) =
      2 * Polynomial.X *
        (Polynomial.C ((k : ℚ) ^ 3) * uPoly ^ (k - 1) -
          Polynomial.C (2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) * ((n : ℚ) + (k : ℚ) + 1)) *
            uPoly ^ k) := by
  have h4 : (4 : Polynomial ℚ) * Polynomial.C (1 / 4 : ℚ) = 1 := by
    rw [← map_ofNat Polynomial.C 4, ← map_mul]; norm_num
  have h1sub : (1 - Polynomial.X ^ 2 : Polynomial ℚ) = -4 * uPoly := by
    unfold uPoly; linear_combination (Polynomial.X ^ 2 - 1) * h4
  have hXsq : (Polynomial.X ^ 2 : Polynomial ℚ) = 1 + 4 * uPoly := by
    linear_combination -h1sub
  have hlam : Polynomial.C ((n * (n + 1) : ℕ) : ℚ) =
      Polynomial.C ((n : ℚ) * ((n : ℚ) + 1)) := by push_cast; rfl
  cases k with
  | zero =>
    unfold diffOp; dsimp only
    simp only [pow_zero, Polynomial.derivative_one, map_zero, mul_zero, sub_zero, add_zero,
      Nat.cast_zero, sub_self, mul_one, zero_add, zero_pow (by decide : 3 ≠ 0), zero_sub, hlam]
    have hc : -4 * Polynomial.C ((n : ℚ) * ((n : ℚ) + 1)) =
        2 * (-Polynomial.C (2 * (n : ℚ) * ((n : ℚ) + 1))) := by
      simp only [← map_ofNat Polynomial.C, ← map_neg, ← map_mul]
      congr 1; ring
    linear_combination Polynomial.X * hc
  | succ k =>
    cases k with
    | zero =>
      unfold diffOp; dsimp only
      simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero, derivative_uPoly,
        Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, Polynomial.derivative_C,
        mul_zero, zero_sub, hXsq, hlam]
      have hC1 : Polynomial.C (1 / 2 : ℚ) * 2 = 1 := by
        rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
      have h2 : Polynomial.C (2 * (2 * ((1 : ℕ) : ℚ) + 1) * ((n : ℚ) - ((1 : ℕ) : ℚ)) *
          ((n : ℚ) + ((1 : ℕ) : ℚ) + 1)) =
          6 * Polynomial.C ((n : ℚ) * ((n : ℚ) + 1)) - 12 := by
        simp only [← map_ofNat Polynomial.C, ← map_mul, ← map_sub]
        congr 1; push_cast; ring
      have h13 : Polynomial.C (((1 : ℕ) : ℚ) ^ 3) = 1 := by simp
      rw [h2, h13]
      linear_combination
        (2 * Polynomial.X + 24 * Polynomial.X * uPoly -
          8 * Polynomial.X * Polynomial.C ((n : ℚ) * ((n : ℚ) + 1)) * uPoly) * hC1
    | succ k =>
      cases k with
      | zero =>
        -- k + 2 = 2
        have hd1 : Polynomial.derivative (uPoly ^ 2) = Polynomial.X * uPoly := by
          rw [Polynomial.derivative_pow, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
            Nat.cast_ofNat, map_ofNat, derivative_uPoly]
          have hC : (2 : Polynomial ℚ) * Polynomial.C (1 / 2 : ℚ) = 1 := by
            rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
          linear_combination Polynomial.X * uPoly * hC
        have hd2 : Polynomial.derivative (Polynomial.derivative (uPoly ^ 2)) =
            uPoly + Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 := by
          rw [hd1, Polynomial.derivative_mul, Polynomial.derivative_X, derivative_uPoly]
          ring
        have hd3 : Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (uPoly ^ 2))) =
            Polynomial.C (3 / 2 : ℚ) * Polynomial.X := by
          rw [hd2, Polynomial.derivative_add, derivative_uPoly, Polynomial.derivative_C_mul,
            Polynomial.derivative_pow, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
            Nat.cast_ofNat, map_ofNat, Polynomial.derivative_X, mul_one]
          have hC : Polynomial.C (1 / 2 : ℚ) + Polynomial.C (1 / 2 : ℚ) * 2 =
              Polynomial.C (3 / 2 : ℚ) := by
            rw [← map_ofNat Polynomial.C 2, ← map_mul, ← map_add]; congr 1; norm_num
          linear_combination Polynomial.X * hC
        unfold diffOp; dsimp only
        rw [hd3, hd2, hd1, h1sub, hXsq, hlam]
        have h32 : Polynomial.C (3 / 2 : ℚ) * 2 = 3 := by
          rw [← map_ofNat Polynomial.C 2, ← map_mul, ← map_ofNat Polynomial.C 3]
          congr 1; norm_num
        have h12 : Polynomial.C (1 / 2 : ℚ) * 2 = 1 := by
          rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num
        have hCval : Polynomial.C (2 * (2 * ((2 : ℕ) : ℚ) + 1) * ((n : ℚ) - ((2 : ℕ) : ℚ)) *
            ((n : ℚ) + ((2 : ℕ) : ℚ) + 1)) =
            10 * Polynomial.C ((n : ℚ) * ((n : ℚ) + 1)) - 60 := by
          simp only [← map_ofNat Polynomial.C, ← map_mul, ← map_sub]
          congr 1; push_cast; ring
        have h23 : Polynomial.C (((2 : ℕ) : ℚ) ^ 3) = 8 := by
          rw [← map_ofNat Polynomial.C 8]; norm_num
        rw [show (0 : ℕ) + 1 + 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl, pow_one, hCval, h23]
        linear_combination
          (8 * uPoly ^ 2 * Polynomial.X) * h32 +
          (12 * Polynomial.X * uPoly * (1 + 4 * uPoly)) * h12
      | succ m =>
        -- General case k = m + 3 ≥ 3
        set K : ℕ := m + 3
        have hK1 : K - 1 = m + 2 := rfl
        have hd1 : Polynomial.derivative (uPoly ^ K) =
            Polynomial.C ((K : ℚ) / 2) * Polynomial.X * uPoly ^ (m + 2) := by
          rw [Polynomial.derivative_pow, hK1, derivative_uPoly]
          have hC : Polynomial.C (K : ℚ) * Polynomial.C (1 / 2 : ℚ) =
              Polynomial.C ((K : ℚ) / 2) := by
            rw [← map_mul]; congr 1; ring
          linear_combination uPoly ^ (m + 2) * Polynomial.X * hC
        have hd2 : Polynomial.derivative (Polynomial.derivative (uPoly ^ K)) =
            Polynomial.C ((K : ℚ) * ((K : ℚ) - 1) / 4) * Polynomial.X ^ 2 * uPoly ^ (m + 1) +
            Polynomial.C ((K : ℚ) / 2) * uPoly ^ (m + 2) := by
          rw [hd1, Polynomial.derivative_mul, Polynomial.derivative_C_mul, Polynomial.derivative_X,
            Polynomial.derivative_pow, show m + 2 - 1 = m + 1 from rfl, derivative_uPoly]
          have hC : Polynomial.C ((K : ℚ) / 2) * Polynomial.C ((m + 2 : ℕ) : ℚ) *
              Polynomial.C (1 / 2 : ℚ) = Polynomial.C ((K : ℚ) * ((K : ℚ) - 1) / 4) := by
            rw [← map_mul, ← map_mul]; congr 1; dsimp only [K]; push_cast; ring
          linear_combination Polynomial.X ^ 2 * uPoly ^ (m + 1) * hC
        have hd3 : Polynomial.derivative (Polynomial.derivative (Polynomial.derivative (uPoly ^ K))) =
            Polynomial.C ((K : ℚ) * ((K : ℚ) - 1) * ((K : ℚ) - 2) / 8) *
              Polynomial.X ^ 3 * uPoly ^ m +
            Polynomial.C (3 * (K : ℚ) * ((K : ℚ) - 1) / 4) *
              Polynomial.X * uPoly ^ (m + 1) := by
          rw [hd2, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C_mul,
            Polynomial.derivative_pow, show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat,
            map_ofNat, Polynomial.derivative_X, mul_one, Polynomial.derivative_pow,
            show m + 1 - 1 = m from rfl, Polynomial.derivative_C_mul, Polynomial.derivative_pow,
            show m + 2 - 1 = m + 1 from rfl, derivative_uPoly]
          have hC1 : Polynomial.C ((K : ℚ) * ((K : ℚ) - 1) / 4) * Polynomial.C ((m + 1 : ℕ) : ℚ) *
              Polynomial.C (1 / 2 : ℚ) =
              Polynomial.C ((K : ℚ) * ((K : ℚ) - 1) * ((K : ℚ) - 2) / 8) := by
            rw [← map_mul, ← map_mul]; congr 1; dsimp only [K]; push_cast; ring
          have hC2 : Polynomial.C ((K : ℚ) * ((K : ℚ) - 1) / 4) * 2 +
              Polynomial.C ((K : ℚ) / 2) * Polynomial.C ((m + 2 : ℕ) : ℚ) *
                Polynomial.C (1 / 2 : ℚ) =
              Polynomial.C (3 * (K : ℚ) * ((K : ℚ) - 1) / 4) := by
            rw [← map_ofNat Polynomial.C 2, ← map_mul, ← map_mul, ← map_mul, ← map_add]
            congr 1; dsimp only [K]; push_cast; ring
          linear_combination
            Polynomial.X ^ 3 * uPoly ^ m * hC1 +
            Polynomial.X * uPoly ^ (m + 1) * hC2
        unfold diffOp; dsimp only
        rw [hd3, hd2, hd1, h1sub, hlam]
        have hu1 : uPoly ^ (m + 1) = uPoly ^ m * uPoly := pow_succ uPoly m
        have hu2 : uPoly ^ (m + 2) = uPoly ^ m * uPoly ^ 2 := by rw [pow_succ, pow_succ]; ring
        have hu3 : uPoly ^ K = uPoly ^ m * uPoly ^ 3 := by
          dsimp only [K]; rw [pow_succ, pow_succ, pow_succ]; ring
        rw [hK1, hu3, hu2, hu1]
        have hX3 : Polynomial.X ^ 3 = Polynomial.X * (1 + 4 * uPoly) := by
          rw [pow_succ', hXsq]
        have hcoeff1 :
            16 * Polynomial.C ((K : ℚ) * ((K : ℚ) - 1) * ((K : ℚ) - 2) / 8) +
            24 * Polynomial.C ((K : ℚ) * ((K : ℚ) - 1) / 4) +
            4 * Polynomial.C ((K : ℚ) / 2) =
            2 * Polynomial.C ((K : ℚ) ^ 3) := by
          simp only [← map_ofNat Polynomial.C, ← map_mul, ← map_add]; congr 1; ring
        have hcoeff2 :
            64 * Polynomial.C ((K : ℚ) * ((K : ℚ) - 1) * ((K : ℚ) - 2) / 8) +
            16 * Polynomial.C (3 * (K : ℚ) * ((K : ℚ) - 1) / 4) +
            96 * Polynomial.C ((K : ℚ) * ((K : ℚ) - 1) / 4) +
            24 * Polynomial.C ((K : ℚ) / 2) +
            (24 - 16 * Polynomial.C ((n : ℚ) * ((n : ℚ) + 1))) * Polynomial.C ((K : ℚ) / 2) -
            4 * Polynomial.C ((n : ℚ) * ((n : ℚ) + 1)) =
            -2 * Polynomial.C (2 * (2 * (K : ℚ) + 1) * ((n : ℚ) - (K : ℚ)) * ((n : ℚ) + (K : ℚ) + 1)) := by
          simp only [← map_ofNat Polynomial.C, ← map_mul, ← map_add, ← map_sub, ← map_neg]
          congr 1; ring
        linear_combination
          Polynomial.X * uPoly ^ m * uPoly ^ 2 * hcoeff1 +
          Polynomial.X * uPoly ^ m * uPoly ^ 3 * hcoeff2 +
          16 * Polynomial.C ((K : ℚ) * ((K : ℚ) - 1) * ((K : ℚ) - 2) / 8) * uPoly ^ 2 * uPoly ^ m * hX3 +
          (24 * Polynomial.C ((K : ℚ) * ((K : ℚ) - 1) / 4) * Polynomial.X * uPoly ^ m * uPoly ^ 2 +
            4 * Polynomial.C ((K : ℚ) / 2) * Polynomial.X * uPoly ^ m * uPoly ^ 2) * hXsq

private lemma coeff_comp_neg_X (p : Polynomial ℚ) (k : ℕ) :
    (p.comp (-Polynomial.X)).coeff k = (-1) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, neg_pow]
    have hre : Polynomial.C a * ((-1 : Polynomial ℚ) ^ n * Polynomial.X ^ n) =
        Polynomial.monomial n ((-1) ^ n * a) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_neg, map_one]; ring
    rw [hre, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; ring
    · ring

private lemma even_poly_u_expansion :
    ∀ d : ℕ, ∀ Q : Polynomial ℚ, Q.natDegree ≤ d → Q.comp (-Polynomial.X) = Q →
      ∃ c : ℕ → ℚ, Q = ∑ k ∈ Finset.range (d / 2 + 1), Polynomial.C (c k) * uPoly ^ k := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro Q hdeg heven
    by_cases hQ0 : Q = 0
    · refine ⟨fun _ => 0, by simp [hQ0]⟩
    set m := Q.natDegree
    have hmeven : m % 2 = 0 := by
      have hcoeff := congrArg (fun p => p.coeff m) heven
      rw [coeff_comp_neg_X] at hcoeff
      have hne : Q.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
      have hpow : (-1 : ℚ) ^ m = 1 := by
        by_contra h1
        have hneg : (-1 : ℚ) ^ m = -1 := by
          rcases neg_one_pow_eq_or ℚ m with h | h
          · exact absurd h h1
          · exact h
        rw [hneg] at hcoeff; exact hne (by linarith)
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · omega
      · rw [hr, pow_add, pow_mul] at hpow; norm_num at hpow
    set r := m / 2
    have hmr : m = 2 * r := by omega
    have hrle : r ≤ d / 2 := by omega
    set alpha : ℚ := Q.leadingCoeff * 4 ^ r
    set Q' : Polynomial ℚ := Q - Polynomial.C alpha * uPoly ^ r
    have hu_deg : (uPoly ^ r).natDegree = 2 * r := by
      have hu1 : uPoly.natDegree = 2 := by
        unfold uPoly
        rw [Polynomial.natDegree_C_mul (by norm_num : (1 / 4 : ℚ) ≠ 0)]
        compute_degree!
      rw [Polynomial.natDegree_pow, hu1]; omega
    have hu_lc : (uPoly ^ r).leadingCoeff = (1 / 4 : ℚ) ^ r := by
      have hu1 : uPoly.leadingCoeff = 1 / 4 := by
        unfold uPoly
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        have hmon : (Polynomial.X ^ 2 - 1 : Polynomial ℚ).Monic := by monicity!
        rw [hmon, mul_one]
      rw [Polynomial.leadingCoeff_pow, hu1]
    have hQ'_even : Q'.comp (-Polynomial.X) = Q' := by
      have hu_even : uPoly.comp (-Polynomial.X) = uPoly := by
        unfold uPoly
        simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
          Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, neg_sq]
      dsimp only [Q']
      simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, heven, hu_even]
    by_cases hQ'0 : Q' = 0
    · refine ⟨fun k => if k = r then alpha else 0, ?_⟩
      have hQeq : Q = Polynomial.C alpha * uPoly ^ r := sub_eq_zero.mp hQ'0
      rw [hQeq, Finset.sum_eq_single r]
      · simp
      · intro k _ hne; simp [hne]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · have hQ'_deg_lt : Q'.natDegree < m := by
        have hle_m : Q'.natDegree ≤ m := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_refl m) ?_)
          calc (Polynomial.C alpha * uPoly ^ r).natDegree
              ≤ (Polynomial.C alpha).natDegree + (uPoly ^ r).natDegree :=
                Polynomial.natDegree_mul_le
            _ = 0 + 2 * r := by rw [Polynomial.natDegree_C, hu_deg]
            _ = m := by omega
        have hcoeff_m : Q'.coeff m = 0 := by
          dsimp only [Q']
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have h1 : Q.coeff m = Q.leadingCoeff := rfl
          have h2 : (uPoly ^ r).coeff m = (1 / 4 : ℚ) ^ r := by
            rw [hmr, ← hu_deg]; exact hu_lc
          rw [h1, h2]
          dsimp only [alpha]
          rw [mul_assoc, ← mul_pow]; norm_num
        by_contra hge
        have heq : Q'.natDegree = m := by omega
        have hlc0 : Q'.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, heq]; exact hcoeff_m
        exact Polynomial.leadingCoeff_ne_zero.mpr hQ'0 hlc0
      have hd_pos : m - 1 < d := by omega
      rcases ih (m - 1) hd_pos Q' (by omega) hQ'_even with ⟨c', hc'⟩
      refine ⟨fun k => (if k < (m - 1) / 2 + 1 then c' k else 0) + (if k = r then alpha else 0), ?_⟩
      have hsplit : (∑ k ∈ Finset.range (d / 2 + 1),
          Polynomial.C ((if k < (m - 1) / 2 + 1 then c' k else 0) +
            (if k = r then alpha else 0)) * uPoly ^ k) =
          (∑ k ∈ Finset.range (d / 2 + 1),
            Polynomial.C (if k < (m - 1) / 2 + 1 then c' k else 0) * uPoly ^ k) +
          (∑ k ∈ Finset.range (d / 2 + 1),
            Polynomial.C (if k = r then alpha else 0) * uPoly ^ k) := by
        simp_rw [map_add, add_mul, Finset.sum_add_distrib]
      rw [hsplit]
      have hsum1' : (∑ k ∈ Finset.range (d / 2 + 1),
          Polynomial.C (if k < (m - 1) / 2 + 1 then c' k else 0) * uPoly ^ k) =
          ∑ k ∈ Finset.range ((m - 1) / 2 + 1), Polynomial.C (c' k) * uPoly ^ k := by
        symm
        calc (∑ k ∈ Finset.range ((m - 1) / 2 + 1), Polynomial.C (c' k) * uPoly ^ k)
            = ∑ k ∈ Finset.range ((m - 1) / 2 + 1),
                Polynomial.C (if k < (m - 1) / 2 + 1 then c' k else 0) * uPoly ^ k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              simp only [Finset.mem_range] at hk; rw [if_pos hk]
          _ = ∑ k ∈ Finset.range (d / 2 + 1),
                Polynomial.C (if k < (m - 1) / 2 + 1 then c' k else 0) * uPoly ^ k := by
              refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
              simp only [Finset.mem_range] at hk; simp [hk]
      have hsum2 : (∑ k ∈ Finset.range (d / 2 + 1),
          Polynomial.C (if k = r then alpha else 0) * uPoly ^ k) =
          Polynomial.C alpha * uPoly ^ r := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hne; simp [hne]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      rw [hsum1', ← hc', hsum2]
      dsimp only [Q']; abel

private lemma uPoly_lin_indep :
    ∀ M : ℕ, ∀ c : ℕ → ℚ,
      (∑ k ∈ Finset.range M, Polynomial.C (c k) * uPoly ^ k) = 0 →
      ∀ k < M, c k = 0 := by
  intro M
  induction M with
  | zero => intro _ _ k hk; omega
  | succ M ih =>
    intro c hsum
    have hu_deg : ∀ j, (uPoly ^ j).natDegree = 2 * j := fun j => by
      have hu1 : uPoly.natDegree = 2 := by
        unfold uPoly
        rw [Polynomial.natDegree_C_mul (by norm_num : (1 / 4 : ℚ) ≠ 0)]
        compute_degree!
      rw [Polynomial.natDegree_pow, hu1]; omega
    have hu_lc : ∀ j, (uPoly ^ j).leadingCoeff = (1 / 4 : ℚ) ^ j := fun j => by
      have hu1 : uPoly.leadingCoeff = 1 / 4 := by
        unfold uPoly
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        have hmon : (Polynomial.X ^ 2 - 1 : Polynomial ℚ).Monic := by monicity!
        rw [hmon, mul_one]
      rw [Polynomial.leadingCoeff_pow, hu1]
    have hcM : c M = 0 := by
      have hcoeff := congrArg (fun p => p.coeff (2 * M)) hsum
      rw [Polynomial.coeff_zero, Finset.sum_range_succ, Polynomial.coeff_add] at hcoeff
      have hlt : (∑ k ∈ Finset.range M, Polynomial.C (c k) * uPoly ^ k).coeff (2 * M) = 0 := by
        rw [Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro k hk
        have hklt : k < M := Finset.mem_range.mp hk
        rw [Polynomial.coeff_C_mul]
        have h0 : (uPoly ^ k).coeff (2 * M) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hu_deg]; omega)
        rw [h0, mul_zero]
      rw [hlt, zero_add, Polynomial.coeff_C_mul] at hcoeff
      have htop : (uPoly ^ M).coeff (2 * M) = (1 / 4 : ℚ) ^ M := by
        rw [← hu_deg M]; exact hu_lc M
      rw [htop] at hcoeff
      have hne : (1 / 4 : ℚ) ^ M ≠ 0 := by positivity
      exact (mul_eq_zero.mp hcoeff).resolve_right hne
    rw [Finset.sum_range_succ, hcM, map_zero, zero_mul, add_zero] at hsum
    intro k hk
    by_cases hkm : k = M
    · rw [hkm, hcM]
    · exact ih c hsum k (by omega)

private lemma succ_mul_choose :
    ∀ a b : ℕ, (a + 1) * a.choose b = (b + 1) * (a + 1).choose (b + 1)
  | 0, 0 => rfl
  | 0, b + 1 => by simp [Nat.choose_eq_zero_of_lt (by omega : 1 < b + 2)]
  | _ + 1, 0 => by simp
  | a + 1, b + 1 => by
    have h1 := succ_mul_choose a (b + 1)
    have h2 := succ_mul_choose a b
    rw [Nat.choose_succ_succ a b, Nat.succ_eq_add_one] at h2
    rw [Nat.choose_succ_succ (a + 1) (b + 1), Nat.choose_succ_succ a b,
      Nat.succ_eq_add_one, Nat.succ_eq_add_one]
    linarith

private def clausenCoeff (n k : ℕ) : ℚ :=
  ((Nat.choose (2 * k) k * Nat.choose n k * Nat.choose (n + k) k : ℕ) : ℚ)

private lemma clausenCoeff_step (n k : ℕ) (hk : k < n) :
    ((k + 1 : ℕ) : ℚ) ^ 3 * clausenCoeff n (k + 1) =
      2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) * ((n : ℚ) + (k : ℚ) + 1) *
        clausenCoeff n k := by
  unfold clausenCoeff
  have h1 : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
    have h2 := succ_mul_choose (2 * k + 1) k
    have h3 : (2 * k + 1).choose k * (k + 1) = (2 * k).choose k * (2 * k + 1) := by
      have := Nat.choose_mul_succ_eq (2 * k) k
      rw [show 2 * k + 1 - k = k + 1 by omega] at this
      linarith
    have h5 : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) (by linarith)
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, h5]
    linarith
  have h2 : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
    have := Nat.choose_succ_right_eq n k; linarith
  have h3 : (k + 1) * (n + (k + 1)).choose (k + 1) = (n + k + 1) * (n + k).choose k := by
    have := succ_mul_choose (n + k) k
    rw [show n + (k + 1) = n + k + 1 by omega]; linarith
  have hnat : (k + 1) ^ 3 * ((2 * (k + 1)).choose (k + 1) * n.choose (k + 1) *
        (n + (k + 1)).choose (k + 1)) =
      2 * (2 * k + 1) * (n - k) * (n + k + 1) *
        ((2 * k).choose k * n.choose k * (n + k).choose k) := by
    calc (k + 1) ^ 3 * ((2 * (k + 1)).choose (k + 1) * n.choose (k + 1) *
            (n + (k + 1)).choose (k + 1))
        = ((k + 1) * (2 * (k + 1)).choose (k + 1)) *
            ((k + 1) * n.choose (k + 1)) *
            ((k + 1) * (n + (k + 1)).choose (k + 1)) := by ring
      _ = (2 * (2 * k + 1) * (2 * k).choose k) *
            ((n - k) * n.choose k) *
            ((n + k + 1) * (n + k).choose k) := by rw [h1, h2, h3]
      _ = 2 * (2 * k + 1) * (n - k) * (n + k + 1) *
            ((2 * k).choose k * n.choose k * (n + k).choose k) := by ring
  have hq : (((k + 1) ^ 3 * ((2 * (k + 1)).choose (k + 1) * n.choose (k + 1) *
        (n + (k + 1)).choose (k + 1)) : ℕ) : ℚ) =
      ((2 * (2 * k + 1) * (n - k) * (n + k + 1) *
        ((2 * k).choose k * n.choose k * (n + k).choose k) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hq
  rw [Nat.cast_sub (by omega : k ≤ n)] at hq
  push_cast
  linarith

private lemma clausen_legendre_sq (n : ℕ) :
    legendrePoly n ^ 2 =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (clausenCoeff n k) * uPoly ^ k := by
  set R : Polynomial ℚ := ∑ k ∈ Finset.range (n + 1), Polynomial.C (clausenCoeff n k) * uPoly ^ k
  have hR_ode : diffOp n R = 0 := by
    dsimp only [R]
    rw [diffOp_sum]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        diffOp n (Polynomial.C (clausenCoeff n k) * uPoly ^ k) =
        2 * Polynomial.X *
          (Polynomial.C (clausenCoeff n k * (k : ℚ) ^ 3) * uPoly ^ (k - 1) -
            Polynomial.C (clausenCoeff n k * (2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) *
              ((n : ℚ) + (k : ℚ) + 1))) * uPoly ^ k) := by
      intro k _
      rw [diffOp_C_mul, diffOp_uPoly_pow]
      simp only [map_mul]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    suffices h0 : (∑ k ∈ Finset.range (n + 1),
        (Polynomial.C (clausenCoeff n k * (k : ℚ) ^ 3) * uPoly ^ (k - 1) -
          Polynomial.C (clausenCoeff n k * (2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) *
            ((n : ℚ) + (k : ℚ) + 1))) * uPoly ^ k)) = 0 by
      rw [h0, mul_zero]
    let g : ℕ → Polynomial ℚ := fun k =>
      if k = 0 then 0 else Polynomial.C (clausenCoeff n k * (k : ℚ) ^ 3) * uPoly ^ (k - 1)
    have htele : ∀ k ∈ Finset.range (n + 1),
        Polynomial.C (clausenCoeff n k * (k : ℚ) ^ 3) * uPoly ^ (k - 1) -
          Polynomial.C (clausenCoeff n k * (2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) *
            ((n : ℚ) + (k : ℚ) + 1))) * uPoly ^ k =
        g k - g (k + 1) := by
      intro k hk
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hgk : g k = Polynomial.C (clausenCoeff n k * (k : ℚ) ^ 3) * uPoly ^ (k - 1) := by
        dsimp only [g]; split_ifs with h0
        · subst h0; simp
        · rfl
      rw [hgk]
      congr 1
      dsimp only [g]
      rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      by_cases hkn : k = n
      · rw [hkn]
        have hc0 : clausenCoeff n (n + 1) = 0 := by
          unfold clausenCoeff
          rw [Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]; simp
        rw [hc0]; simp
      · have hstep := clausenCoeff_step n k (by omega)
        congr 1; congr 1; push_cast at hstep ⊢; linarith
    rw [Finset.sum_congr rfl htele]
    have hneg : (∑ k ∈ Finset.range (n + 1), (g k - g (k + 1))) = g 0 - g (n + 1) := by
      have := Finset.sum_range_sub g (n + 1)
      have heq : (∑ k ∈ Finset.range (n + 1), (g k - g (k + 1))) =
          -(∑ k ∈ Finset.range (n + 1), (g (k + 1) - g k)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by abel
      rw [heq, this]; abel
    rw [hneg]
    have hg0 : g 0 = 0 := by simp [g]
    have hgn : g (n + 1) = 0 := by
      dsimp only [g]; rw [if_neg (Nat.succ_ne_zero n)]
      have hc0 : clausenCoeff n (n + 1) = 0 := by
        unfold clausenCoeff; rw [Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]; simp
      rw [hc0]; simp
    rw [hg0, hgn, sub_zero]
  set Q : Polynomial ℚ := legendrePoly n ^ 2 - R
  have hQ_even : Q.comp (-Polynomial.X) = Q := by
    have hu_even : uPoly.comp (-Polynomial.X) = uPoly := by
      unfold uPoly
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, neg_sq]
    have hR_even : R.comp (-Polynomial.X) = R := by
      dsimp only [R]
      rw [Polynomial.sum_comp]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, hu_even]
    dsimp only [Q]
    rw [Polynomial.sub_comp, Polynomial.pow_comp, legendre_comp_neg_X, mul_pow,
      ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow, one_mul, hR_even]
  have hQ_eval1 : Q.eval 1 = 0 := by
    have hu1 : uPoly.eval 1 = 0 := by simp [uPoly]
    have hR1 : R.eval 1 = 1 := by
      dsimp only [R]
      rw [Polynomial.eval_finsetSum, Finset.sum_eq_single 0]
      · simp [clausenCoeff]
      · intro k _ hk0
        rw [Polynomial.eval_mul, Polynomial.eval_pow, hu1, zero_pow hk0, mul_zero]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    dsimp only [Q]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, legendre_eval_one, one_pow, hR1, sub_self]
  have hQ_ode : diffOp n Q = 0 := by
    dsimp only [Q]; rw [diffOp_sub, diffOp_legendre_sq, hR_ode, sub_self]
  set M := Q.natDegree / 2 + 1
  rcases even_poly_u_expansion Q.natDegree Q le_rfl hQ_even with ⟨d, hQ_exp⟩
  have hd0 : d 0 = 0 := by
    have h1 := congrArg (Polynomial.eval 1) hQ_exp
    rw [hQ_eval1, Polynomial.eval_finsetSum, Finset.sum_eq_single 0] at h1
    · simpa using h1.symm
    · intro k _ hk0
      have hu1 : uPoly.eval 1 = 0 := by simp [uPoly]
      rw [Polynomial.eval_mul, Polynomial.eval_pow, hu1, zero_pow hk0, mul_zero]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  -- Apply diffOp n to hQ_exp
  have hdiff : (∑ k ∈ Finset.range M,
      Polynomial.C (((k + 1 : ℕ) : ℚ) ^ 3 * (if k + 1 < M then d (k + 1) else 0) -
        2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) * ((n : ℚ) + (k : ℚ) + 1) * d k) *
        uPoly ^ k) = 0 := by
    have h1 : diffOp n Q = 2 * Polynomial.X *
        ∑ k ∈ Finset.range M,
          Polynomial.C (((k + 1 : ℕ) : ℚ) ^ 3 * (if k + 1 < M then d (k + 1) else 0) -
            2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) * ((n : ℚ) + (k : ℚ) + 1) * d k) *
            uPoly ^ k := by
      conv_lhs => rw [hQ_exp]
      rw [diffOp_sum]
      have hterm : ∀ k ∈ Finset.range M,
          diffOp n (Polynomial.C (d k) * uPoly ^ k) =
          2 * Polynomial.X *
            (Polynomial.C (d k * (k : ℚ) ^ 3) * uPoly ^ (k - 1) -
              Polynomial.C (d k * (2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) *
                ((n : ℚ) + (k : ℚ) + 1))) * uPoly ^ k) := by
        intro k _
        rw [diffOp_C_mul, diffOp_uPoly_pow]; simp only [map_mul]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sub_distrib]
      have hshift : (∑ k ∈ Finset.range M,
          Polynomial.C (d k * (k : ℚ) ^ 3) * uPoly ^ (k - 1)) =
          ∑ k ∈ Finset.range M,
            Polynomial.C (((k + 1 : ℕ) : ℚ) ^ 3 * (if k + 1 < M then d (k + 1) else 0)) *
              uPoly ^ k := by
        cases M with
        | zero => simp
        | succ M' =>
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, map_zero, zero_mul,
            add_zero, Nat.add_sub_cancel]
          rw [Finset.sum_range_succ]
          have hlast : ¬ (M' + 1 < M' + 1) := by omega
          rw [if_neg hlast, mul_zero, map_zero, zero_mul, add_zero]
          apply Finset.sum_congr rfl
          intro k hk
          have hklt : k + 1 < M' + 1 := by have := Finset.mem_range.mp hk; omega
          rw [if_pos hklt, mul_comm (d (k + 1))]
      rw [hshift, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [map_sub, sub_mul, mul_comm (d k)]
    rw [hQ_ode] at h1
    have h2X : (2 * Polynomial.X : Polynomial ℚ) ≠ 0 := by
      intro h0
      have := congrArg (fun p => p.coeff 1) h0
      norm_num at this
    exact (mul_eq_zero.mp h1.symm).resolve_left h2X
  have hrec_d := uPoly_lin_indep M _ hdiff
  have hd_zero : ∀ k < M, d k = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hd0
    | succ k ih =>
      intro hk
      have h0 := hrec_d k (by omega)
      rw [if_pos hk, ih (by omega), mul_zero, sub_zero] at h0
      have hne : ((k + 1 : ℕ) : ℚ) ^ 3 ≠ 0 := by positivity
      exact (mul_eq_zero.mp h0).resolve_left hne
  have hQ0 : Q = 0 := by
    rw [hQ_exp]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hd_zero k (Finset.mem_range.mp hk), map_zero, zero_mul]
  exact sub_eq_zero.mp hQ0

/-! ### Part 3: PowerSeries evaluation and WZ binomial identity -/

private lemma inv_one_sub_X_mul :
    (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ * (1 - PowerSeries.X) = 1 :=
  PowerSeries.inv_mul_cancel (1 - PowerSeries.X) (by simp)

private lemma coeff_inv_one_sub_X (m : ℕ) :
    PowerSeries.coeff m (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ = 1 := by
  induction m with
  | zero =>
    have h0 := congrArg (PowerSeries.coeff 0) inv_one_sub_X_mul
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one,
      PowerSeries.constantCoeff_X, sub_zero, mul_one] at h0
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact h0
  | succ m ih =>
    have h1 := congrArg (PowerSeries.coeff (m + 1)) inv_one_sub_X_mul
    rw [mul_sub, mul_one, map_sub, mul_comm _ PowerSeries.X] at h1
    have hX : PowerSeries.coeff (m + 1) (PowerSeries.X * (1 - PowerSeries.X : PowerSeries ℚ)⁻¹) =
        PowerSeries.coeff m (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ := by
      have h1' := PowerSeries.coeff_X_pow_mul' (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ 1 (m + 1)
      rw [pow_one, if_pos (by omega), Nat.add_sub_cancel] at h1'
      exact h1'
    rw [hX, show PowerSeries.coeff (m + 1) (1 : PowerSeries ℚ) = 0 by
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m)]] at h1
    linarith

private lemma sum_choose_hockey (b m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (b + j).choose j) = (b + 1 + m).choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show b + 1 + (m + 1) = (b + 1 + m) + 1 by omega,
      Nat.choose_succ_succ, show b + (m + 1) = b + 1 + m by omega, add_comm]

private lemma coeff_inv_one_sub_X_pow :
    ∀ b m : ℕ, 1 ≤ b →
      PowerSeries.coeff m ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹ ^ b) =
        ((b - 1 + m).choose m : ℚ) := by
  intro b
  induction b with
  | zero => intro _ h; omega
  | succ b ih =>
    cases b with
    | zero =>
      intro m _
      simp [pow_one, coeff_inv_one_sub_X]
    | succ b =>
      intro m _
      rw [pow_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          PowerSeries.coeff i ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹ ^ (b + 1)) *
          PowerSeries.coeff j (1 - PowerSeries.X : PowerSeries ℚ)⁻¹) m]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          PowerSeries.coeff j ((1 - PowerSeries.X : PowerSeries ℚ)⁻¹ ^ (b + 1)) *
          PowerSeries.coeff (m - j) (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ =
          ((b + j).choose j : ℚ) := by
        intro j _
        rw [ih j (by omega), coeff_inv_one_sub_X, mul_one, Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl hterm]
      have hcast : (∑ j ∈ Finset.range (m + 1), ((b + j).choose j : ℚ)) =
          ((∑ j ∈ Finset.range (m + 1), (b + j).choose j : ℕ) : ℚ) := by push_cast; rfl
      rw [hcast, sum_choose_hockey]
      congr 1

private lemma coeff_one_add_X_pow (a m : ℕ) :
    PowerSeries.coeff m ((1 + PowerSeries.X : PowerSeries ℚ) ^ a) = (a.choose m : ℚ) := by
  rw [add_pow, map_sum]
  have hterm : ∀ j ∈ Finset.range (a + 1),
      PowerSeries.coeff m ((1 : PowerSeries ℚ) ^ j * PowerSeries.X ^ (a - j) *
        ((a.choose j : ℕ) : PowerSeries ℚ)) =
      if a - j = m then (a.choose j : ℚ) else 0 := by
    intro j _
    rw [one_pow, one_mul, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ,
      map_smul, PowerSeries.coeff_X_pow]
    by_cases h : a - j = m
    · simp [h, smul_eq_mul]
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ≤ a
  · rw [Finset.sum_eq_single (a - m)]
    · rw [if_pos (by omega), Nat.choose_symm hm]
    · intro j hj hne
      have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [if_neg (by omega)]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [if_neg (by omega)]

private lemma coeff_prod_formula (n k : ℕ) (hk : k ≤ n) :
    PowerSeries.coeff (n - k)
        ((1 + PowerSeries.X : PowerSeries ℚ) ^ (2 * n) *
          (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ ^ (2 * k)) =
      ((2 * n).choose n : ℚ) * (n.choose k : ℚ) / ((2 * k).choose k : ℚ) := by
  induction k with
  | zero =>
    simp [coeff_one_add_X_pow]
  | succ k ih =>
    have hkle : k ≤ n := by omega
    have hih := ih hkle
    set S_curr := PowerSeries.coeff (n - (k + 1))
        ((1 + PowerSeries.X : PowerSeries ℚ) ^ (2 * n) *
          (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ ^ (2 * (k + 1)))
    set S_prev := PowerSeries.coeff (n - k)
        ((1 + PowerSeries.X : PowerSeries ℚ) ^ (2 * n) *
          (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ ^ (2 * k))
    have hrec_S : (2 * (2 * k + 1) : ℚ) * S_curr = ((n - k : ℕ) : ℚ) * S_prev := by
      cases k with
      | zero =>
        -- k = 0: S_prev = C(2n, n), S_curr = ∑_{j=0}^{n-1} C(2n, n-1-j) * (j+1)
        have hSp : S_prev = ((2 * n).choose n : ℚ) := by
          dsimp only [S_prev]; simp [coeff_one_add_X_pow]
        have hSc : S_curr = ∑ j ∈ Finset.range n,
            ((2 * n).choose (n - 1 - j) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
          dsimp only [S_curr]
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          have hsub : (n - (0 + 1)).succ = n := by omega
          rw [hsub]
          -- Swap j and (n-1-j)
          refine Finset.sum_nbij' (fun j => n - 1 - j) (fun j => n - 1 - j) ?_ ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
          · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
          · intro j hj; simp only [Finset.mem_range] at hj; omega
          · intro j hj; simp only [Finset.mem_range] at hj; omega
          · intro j hj
            simp only [Finset.mem_range] at hj
            dsimp only
            rw [coeff_one_add_X_pow, coeff_inv_one_sub_X_pow 2 (n - (0 + 1) - j) (by decide)]
            have h1 : 2 - 1 + (n - (0 + 1) - j) = (n - 1 - j) + 1 := by omega
            have h2 : n - (0 + 1) - j = n - 1 - j := by omega
            have h3 : n - 1 - (n - 1 - j) = j := by omega
            rw [h1, h2, h3, Nat.choose_succ_self_right]
        rw [hSc, hSp, Finset.mul_sum]
        let G1 : ℕ → ℚ := fun j => ((j : ℚ) - (n : ℚ)) * ((2 * n).choose (n - j) : ℚ)
        have hstep1 : ∀ j ∈ Finset.range n,
            (2 * (2 * (0 : ℕ) + 1) : ℚ) * (((2 * n).choose (n - 1 - j) : ℚ) * ((j + 1 : ℕ) : ℚ)) =
            G1 (j + 1) - G1 j := by
          intro j hj
          have hjlt : j < n := Finset.mem_range.mp hj
          have hbin : (n - j) * (2 * n).choose (n - j) = (n + j + 1) * (2 * n).choose (n - 1 - j) := by
            have := Nat.choose_succ_right_eq (2 * n) (n - 1 - j)
            have h1 : n - 1 - j + 1 = n - j := by omega
            have h2 : 2 * n - (n - 1 - j) = n + j + 1 := by omega
            rw [h1, h2] at this; linarith
          have hbinq : (((n - j : ℕ) : ℚ) * ((2 * n).choose (n - j) : ℚ)) =
              ((n + j + 1 : ℕ) : ℚ) * ((2 * n).choose (n - 1 - j) : ℚ) := by
            exact_mod_cast hbin
          rw [Nat.cast_sub (by omega : j ≤ n)] at hbinq
          dsimp only [G1]
          rw [show n - (j + 1) = n - 1 - j by omega]
          push_cast at hbinq ⊢
          linarith
        rw [Finset.sum_congr rfl hstep1, Finset.sum_range_sub G1 n]
        dsimp only [G1]
        simp only [Nat.sub_self, Nat.sub_zero, Nat.cast_zero, sub_self, zero_mul, zero_sub]
        ring
      | succ k =>
        -- General k' = k + 1 ≥ 1 (so k'+1 = k + 2 ≥ 2)
        set m := k + 2
        have hmlen : m ≤ n := hk
        have hSc : S_curr = ∑ j ∈ Finset.range (n - m + 1),
            ((2 * n).choose (n - m - j) : ℚ) * ((2 * m - 1 + j).choose j : ℚ) := by
          dsimp only [S_curr, m]
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          refine Finset.sum_nbij' (fun j => n - (k + 2) - j) (fun j => n - (k + 2) - j)
            ?_ ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
          · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
          · intro j hj; simp only [Finset.mem_range] at hj; omega
          · intro j hj; simp only [Finset.mem_range] at hj; omega
          · intro j hj
            simp only [Finset.mem_range] at hj
            dsimp only
            rw [coeff_one_add_X_pow, coeff_inv_one_sub_X_pow (2 * (k + 2)) _ (by omega)]
            have h1 : n - (k + 2) - (n - (k + 2) - j) = j := by omega
            rw [h1]
        have hSp : S_prev = ∑ j ∈ Finset.range (n - m + 2),
            ((2 * n).choose (n - m + 1 - j) : ℚ) * ((2 * m - 3 + j).choose j : ℚ) := by
          dsimp only [S_prev, m]
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          have hsub : n - (k + 1) = n - (k + 2) + 1 := by omega
          rw [hsub]
          refine Finset.sum_nbij' (fun j => n - (k + 2) + 1 - j) (fun j => n - (k + 2) + 1 - j)
            ?_ ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
          · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
          · intro j hj; simp only [Finset.mem_range] at hj; omega
          · intro j hj; simp only [Finset.mem_range] at hj; omega
          · intro j hj
            simp only [Finset.mem_range] at hj
            dsimp only
            rw [coeff_one_add_X_pow, coeff_inv_one_sub_X_pow (2 * (k + 1)) _ (by omega)]
            have h1 : n - (k + 2) + 1 - (n - (k + 2) + 1 - j) = j := by omega
            have h2 : 2 * (k + 1) - 1 = 2 * (k + 2) - 3 := by omega
            rw [h1, h2]
        let F1 : ℕ → ℚ := fun j =>
          if j ≤ n - m then ((2 * n).choose (n - m - j) : ℚ) * ((2 * m - 1 + j).choose j : ℚ)
          else 0
        let F0 : ℕ → ℚ := fun j =>
          ((2 * n).choose (n - m + 1 - j) : ℚ) * ((2 * m - 3 + j).choose j : ℚ)
        let G : ℕ → ℚ := fun j =>
          if j = 0 ∨ n - m + 1 < j then 0
          else ((j : ℚ) + 3 * (m : ℚ) - (n : ℚ) - 3) *
            ((2 * n).choose (n - m + 1 - j) : ℚ) * ((2 * m - 3 + j).choose (j - 1) : ℚ)
        have hSc' : S_curr = ∑ j ∈ Finset.range (n - m + 2), F1 j := by
          rw [hSc]; symm; rw [Finset.sum_range_succ]
          have hlast : F1 (n - m + 1) = 0 := by simp [F1]
          rw [hlast, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjle : j ≤ n - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp [F1, hjle]
        have hSp' : S_prev = ∑ j ∈ Finset.range (n - m + 2), F0 j := hSp
        have hwz : ∀ j ∈ Finset.range (n - m + 2),
            (2 * (2 * (k + 1) + 1) : ℚ) * F1 j - ((n - (k + 1) : ℕ) : ℚ) * F0 j =
            G (j + 1) - G j := by
          intro j hj
          have hjle : j ≤ n - m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hnk1 : ((n - (k + 1) : ℕ) : ℚ) = (n : ℚ) - (m : ℚ) + 1 := by
            rw [Nat.cast_sub (by omega : k + 1 ≤ n)]; dsimp only [m]; push_cast; ring
          have h2m1 : (2 * (2 * (k + 1) + 1) : ℚ) = 2 * (2 * (m : ℚ) - 1) := by
            dsimp only [m]; push_cast; ring
          rw [hnk1, h2m1]
          by_cases hj0 : j = 0
          · subst hj0
            have hF1 : F1 0 = ((2 * n).choose (n - m) : ℚ) := by simp [F1]
            have hF0 : F0 0 = ((2 * n).choose (n - m + 1) : ℚ) := by simp [F0]
            have hG0 : G 0 = 0 := by simp [G]
            have hG1 : G 1 = (3 * (m : ℚ) - (n : ℚ) - 2) * ((2 * n).choose (n - m) : ℚ) := by
              dsimp only [G]
              rw [if_neg (by omega)]
              simp only [Nat.cast_one, Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right,
                mul_one]
              ring
            have hbin : (n - m + 1) * (2 * n).choose (n - m + 1) =
                (n + m) * (2 * n).choose (n - m) := by
              have := Nat.choose_succ_right_eq (2 * n) (n - m)
              have h1 : 2 * n - (n - m) = n + m := by omega
              rw [h1] at this; linarith
            have hbinq : (((n - m + 1 : ℕ) : ℚ) * ((2 * n).choose (n - m + 1) : ℚ)) =
                ((n + m : ℕ) : ℚ) * ((2 * n).choose (n - m) : ℚ) := by exact_mod_cast hbin
            rw [Nat.cast_add, Nat.cast_sub hmlen] at hbinq
            rw [hF1, hF0, hG0, hG1]
            push_cast at hbinq ⊢; linarith
          · by_cases hjend : j = n - m + 1
            · subst hjend
              have hF1 : F1 (n - m + 1) = 0 := by simp [F1]
              have hF0 : F0 (n - m + 1) = ((n + m - 2).choose (n - m + 1) : ℚ) := by
                dsimp only [F0]
                rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
                  show 2 * m - 3 + (n - m + 1) = n + m - 2 by omega]
              have hG1 : G (n - m + 2) = 0 := by
                dsimp only [G]; rw [if_pos (by omega)]
              have hG0 : G (n - m + 1) = (2 * (m : ℚ) - 2) * ((n + m - 2).choose (n - m) : ℚ) := by
                dsimp only [G]
                rw [if_neg (by omega), Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
                  show 2 * m - 3 + (n - m + 1) = n + m - 2 by omega, Nat.add_sub_cancel]
                rw [Nat.cast_add, Nat.cast_sub hmlen]; push_cast; ring
              have hbin : (n - m + 1) * (n + m - 2).choose (n - m + 1) =
                  (2 * m - 2) * (n + m - 2).choose (n - m) := by
                have := Nat.choose_succ_right_eq (n + m - 2) (n - m)
                have h1 : n + m - 2 - (n - m) = 2 * m - 2 := by omega
                rw [h1] at this; linarith
              have hbinq : (((n - m + 1 : ℕ) : ℚ) * ((n + m - 2).choose (n - m + 1) : ℚ)) =
                  ((2 * m - 2 : ℕ) : ℚ) * ((n + m - 2).choose (n - m) : ℚ) := by
                exact_mod_cast hbin
              rw [Nat.cast_add, Nat.cast_sub hmlen, Nat.cast_sub (by omega : 2 ≤ 2 * m)] at hbinq
              rw [hF1, hF0, hG1, hG0]
              push_cast at hbinq ⊢; linarith
            · -- Interior 1 ≤ j ≤ n - m
              have hj1 : 1 ≤ j := by omega
              have hjle' : j ≤ n - m := by omega
              have hF1 : F1 j = ((2 * n).choose (n - m - j) : ℚ) *
                  ((2 * m - 1 + j).choose j : ℚ) := by simp [F1, hjle']
              have hF0 : F0 j = ((2 * n).choose (n - m + 1 - j) : ℚ) *
                  ((2 * m - 3 + j).choose j : ℚ) := rfl
              have hG0 : G j = ((j : ℚ) + 3 * (m : ℚ) - (n : ℚ) - 3) *
                  ((2 * n).choose (n - m + 1 - j) : ℚ) *
                  ((2 * m - 3 + j).choose (j - 1) : ℚ) := by
                dsimp only [G]; rw [if_neg (by omega)]
              have hG1 : G (j + 1) = ((j : ℚ) + 3 * (m : ℚ) - (n : ℚ) - 2) *
                  ((2 * n).choose (n - m - j) : ℚ) *
                  ((2 * m - 2 + j).choose j : ℚ) := by
                dsimp only [G]
                rw [if_neg (by omega), show n - m + 1 - (j + 1) = n - m - j by omega,
                  show 2 * m - 3 + (j + 1) = 2 * m - 2 + j by omega, Nat.add_sub_cancel]
                push_cast; ring
              -- Express all 4 binomial products in terms of
              -- A = C(2n, n-m-j), B = C(2m-3+j, j-1)
              set A_c : ℚ := ((2 * n).choose (n - m - j) : ℚ)
              set B_c : ℚ := ((2 * m - 3 + j).choose (j - 1) : ℚ)
              have hA_rel : ((n - m + 1 - j : ℕ) : ℚ) * ((2 * n).choose (n - m + 1 - j) : ℚ) =
                  ((n + m + j : ℕ) : ℚ) * A_c := by
                have h := Nat.choose_succ_right_eq (2 * n) (n - m - j)
                have h1 : n - m - j + 1 = n - m + 1 - j := by omega
                have h2 : 2 * n - (n - m - j) = n + m + j := by omega
                rw [h1, h2] at h
                have h' : (n - m + 1 - j) * (2 * n).choose (n - m + 1 - j) =
                    (n + m + j) * (2 * n).choose (n - m - j) := by linarith
                dsimp only [A_c]; exact_mod_cast h'
              have hB1 : ((j : ℕ) : ℚ) * ((2 * m - 3 + j).choose j : ℚ) =
                  ((2 * m - 2 : ℕ) : ℚ) * B_c := by
                have h := Nat.choose_succ_right_eq (2 * m - 3 + j) (j - 1)
                have h1 : j - 1 + 1 = j := by omega
                have h2 : 2 * m - 3 + j - (j - 1) = 2 * m - 2 := by omega
                rw [h1, h2] at h
                have h' : j * (2 * m - 3 + j).choose j =
                    (2 * m - 2) * (2 * m - 3 + j).choose (j - 1) := by linarith
                dsimp only [B_c]; exact_mod_cast h'
              have hB2 : ((j : ℕ) : ℚ) * ((2 * m - 2 + j).choose j : ℚ) =
                  ((2 * m - 2 + j : ℕ) : ℚ) * B_c := by
                have h := succ_mul_choose (2 * m - 3 + j) (j - 1)
                have h1 : 2 * m - 3 + j + 1 = 2 * m - 2 + j := by omega
                have h2 : j - 1 + 1 = j := by omega
                rw [h1, h2] at h
                dsimp only [B_c]; exact_mod_cast h.symm
              have hB3 : ((2 * m - 1 : ℕ) : ℚ) * ((j : ℕ) : ℚ) *
                  ((2 * m - 1 + j).choose j : ℚ) =
                  ((2 * m - 1 + j : ℕ) : ℚ) * ((2 * m - 2 + j : ℕ) : ℚ) * B_c := by
                have h1 : (2 * m - 1) * (2 * m - 1 + j).choose j =
                    (2 * m - 1 + j) * (2 * m - 2 + j).choose j := by
                  have hsym : ∀ a b, b < a → (a - b) * a.choose b = a * (a - 1).choose b := by
                    intro a b hba
                    have hsc := succ_mul_choose (a - 1) (a - 1 - b)
                    have hsub1 : a - 1 + 1 = a := by omega
                    have hsub2 : a - 1 - b + 1 = a - b := by omega
                    have hsym1 : a.choose (a - b) = a.choose b := Nat.choose_symm (by omega)
                    have hsym2 : (a - 1).choose (a - 1 - b) = (a - 1).choose b :=
                      Nat.choose_symm (by omega)
                    rw [hsub1, hsub2, hsym1, hsym2] at hsc; linarith
                  have := hsym (2 * m - 1 + j) j (by omega)
                  rw [show 2 * m - 1 + j - j = 2 * m - 1 by omega,
                      show 2 * m - 1 + j - 1 = 2 * m - 2 + j by omega] at this
                  exact this
                have h1q : ((2 * m - 1 : ℕ) : ℚ) * ((2 * m - 1 + j).choose j : ℚ) =
                    ((2 * m - 1 + j : ℕ) : ℚ) * ((2 * m - 2 + j).choose j : ℚ) := by
                  exact_mod_cast h1
                calc ((2 * m - 1 : ℕ) : ℚ) * ((j : ℕ) : ℚ) * ((2 * m - 1 + j).choose j : ℚ)
                    = ((j : ℕ) : ℚ) * (((2 * m - 1 : ℕ) : ℚ) * ((2 * m - 1 + j).choose j : ℚ)) := by ring
                  _ = ((j : ℕ) : ℚ) * (((2 * m - 1 + j : ℕ) : ℚ) * ((2 * m - 2 + j).choose j : ℚ)) := by rw [h1q]
                  _ = ((2 * m - 1 + j : ℕ) : ℚ) * (((j : ℕ) : ℚ) * ((2 * m - 2 + j).choose j : ℚ)) := by ring
                  _ = ((2 * m - 1 + j : ℕ) : ℚ) * ((2 * m - 2 + j : ℕ) : ℚ) * B_c := by rw [hB2]; ring
              -- Multiply target equality by (n - m + 1 - j) * j ≠ 0!
              have hne1 : ((n - m + 1 - j : ℕ) : ℚ) ≠ 0 := by
                exact_mod_cast (show n - m + 1 - j ≠ 0 by omega)
              have hne2 : ((j : ℕ) : ℚ) ≠ 0 := by
                exact_mod_cast (show j ≠ 0 by omega)
              have hprod_ne : ((n - m + 1 - j : ℕ) : ℚ) * ((j : ℕ) : ℚ) ≠ 0 :=
                mul_ne_zero hne1 hne2
              apply mul_left_cancel₀ hprod_ne
              rw [hF1, hF0, hG1, hG0]
              have hc_nm1j : ((n - m + 1 - j : ℕ) : ℚ) = (n : ℚ) - (m : ℚ) + 1 - (j : ℚ) := by
                rw [Nat.cast_sub (by omega : j ≤ n - m + 1), Nat.cast_add, Nat.cast_sub hmlen]
                push_cast; ring
              have hc_2m1 : ((2 * m - 1 : ℕ) : ℚ) = 2 * (m : ℚ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
              have hc_2m2 : ((2 * m - 2 : ℕ) : ℚ) = 2 * (m : ℚ) - 2 := by
                rw [Nat.cast_sub (by omega : 2 ≤ 2 * m)]; push_cast; ring
              have hc_2m2j : ((2 * m - 2 + j : ℕ) : ℚ) = 2 * (m : ℚ) - 2 + (j : ℚ) := by
                rw [Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ 2 * m)]; push_cast; ring
              have hc_2m1j : ((2 * m - 1 + j : ℕ) : ℚ) = 2 * (m : ℚ) - 1 + (j : ℚ) := by
                rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
              rw [hc_2m1, hc_2m1j, hc_2m2j] at hB3
              rw [hc_2m2j] at hB2
              rw [hc_2m2] at hB1
              have hgoal_num :
                  ((n - m + 1 - j : ℕ) : ℚ) * ((j : ℕ) : ℚ) *
                    (2 * (2 * (m : ℚ) - 1) * (A_c * ((2 * m - 1 + j).choose j : ℚ)) -
                      ((n : ℚ) - (m : ℚ) + 1) * (((2 * n).choose (n - m + 1 - j) : ℚ) *
                        ((2 * m - 3 + j).choose j : ℚ))) =
                  ((n - m + 1 - j : ℕ) : ℚ) * ((j : ℕ) : ℚ) *
                    (((j : ℚ) + 3 * (m : ℚ) - (n : ℚ) - 2) * A_c * ((2 * m - 2 + j).choose j : ℚ) -
                      ((j : ℚ) + 3 * (m : ℚ) - (n : ℚ) - 3) *
                        ((2 * n).choose (n - m + 1 - j) : ℚ) * B_c) := by
                -- Substitute hB3, hA_rel, hB1, hB2
                have hLHS :
                    ((n - m + 1 - j : ℕ) : ℚ) * ((j : ℕ) : ℚ) *
                      (2 * (2 * (m : ℚ) - 1) * (A_c * ((2 * m - 1 + j).choose j : ℚ)) -
                        ((n : ℚ) - (m : ℚ) + 1) * (((2 * n).choose (n - m + 1 - j) : ℚ) *
                          ((2 * m - 3 + j).choose j : ℚ))) =
                    2 * ((n - m + 1 - j : ℕ) : ℚ) * A_c *
                      ((2 * (m : ℚ) - 1 + (j : ℚ)) * (2 * (m : ℚ) - 2 + (j : ℚ)) * B_c) -
                    ((n : ℚ) - (m : ℚ) + 1) * (((n + m + j : ℕ) : ℚ) * A_c) *
                      ((2 * (m : ℚ) - 2) * B_c) := by
                  linear_combination
                    2 * ((n - m + 1 - j : ℕ) : ℚ) * A_c * hB3 -
                    ((n : ℚ) - (m : ℚ) + 1) * ((j : ℕ) : ℚ) * ((2 * m - 3 + j).choose j : ℚ) * hA_rel -
                    ((n : ℚ) - (m : ℚ) + 1) * ((n + m + j : ℕ) : ℚ) * A_c * hB1
                have hRHS :
                    ((n - m + 1 - j : ℕ) : ℚ) * ((j : ℕ) : ℚ) *
                      (((j : ℚ) + 3 * (m : ℚ) - (n : ℚ) - 2) * A_c * ((2 * m - 2 + j).choose j : ℚ) -
                        ((j : ℚ) + 3 * (m : ℚ) - (n : ℚ) - 3) *
                          ((2 * n).choose (n - m + 1 - j) : ℚ) * B_c) =
                    ((n - m + 1 - j : ℕ) : ℚ) * ((j : ℚ) + 3 * (m : ℚ) - (n : ℚ) - 2) * A_c *
                      ((2 * (m : ℚ) - 2 + (j : ℚ)) * B_c) -
                    ((j : ℕ) : ℚ) * ((j : ℚ) + 3 * (m : ℚ) - (n : ℚ) - 3) *
                      (((n + m + j : ℕ) : ℚ) * A_c) * B_c := by
                  linear_combination
                    ((n - m + 1 - j : ℕ) : ℚ) * ((j : ℚ) + 3 * (m : ℚ) - (n : ℚ) - 2) * A_c * hB2 -
                    ((j : ℕ) : ℚ) * ((j : ℚ) + 3 * (m : ℚ) - (n : ℚ) - 3) * B_c * hA_rel
                rw [hLHS, hRHS, hc_nm1j]
                push_cast; ring
              exact hgoal_num
        have hdiff_zero : (2 * (2 * (k + 1) + 1) : ℚ) * S_curr -
            ((n - (k + 1) : ℕ) : ℚ) * S_prev = 0 := by
          rw [hSc', hSp', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
            Finset.sum_congr rfl hwz, Finset.sum_range_sub G (n - m + 2)]
          have hG0 : G 0 = 0 := by simp [G]
          have hGend : G (n - m + 2) = 0 := by dsimp only [G]; rw [if_pos (by omega)]
          rw [hG0, hGend, sub_self]
        push_cast at hdiff_zero ⊢
        linarith
    -- Deduce S_curr from hrec_S and hih
    have hstep_bin : (2 * (2 * k + 1) : ℚ) *
        (((2 * n).choose n : ℚ) * (n.choose (k + 1) : ℚ) / ((2 * (k + 1)).choose (k + 1) : ℚ)) =
        ((n - k : ℕ) : ℚ) *
        (((2 * n).choose n : ℚ) * (n.choose k : ℚ) / ((2 * k).choose k : ℚ)) := by
      have hc1 : ((2 * (k + 1)).choose (k + 1) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : k + 1 ≤ 2 * (k + 1))).ne'
      have hc0 : ((2 * k).choose k : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : k ≤ 2 * k)).ne'
      have h1 : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
        have h2 := succ_mul_choose (2 * k + 1) k
        have h3 : (2 * k + 1).choose k * (k + 1) = (2 * k).choose k * (2 * k + 1) := by
          have := Nat.choose_mul_succ_eq (2 * k) k
          rw [show 2 * k + 1 - k = k + 1 by omega] at this
          linarith
        have h4 : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k :=
          Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) (by linarith)
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, h4]; linarith
      have h2 : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
        have := Nat.choose_succ_right_eq n k; linarith
      have h1q : ((k + 1 : ℕ) : ℚ) * ((2 * (k + 1)).choose (k + 1) : ℚ) =
          (2 * (2 * k + 1) : ℚ) * ((2 * k).choose k : ℚ) := by exact_mod_cast h1
      have h2q : ((k + 1 : ℕ) : ℚ) * (n.choose (k + 1) : ℚ) =
          ((n - k : ℕ) : ℚ) * (n.choose k : ℚ) := by exact_mod_cast h2
      field_simp [hc1, hc0]
      have hk1ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk1ne
      linear_combination
        (2 * (2 * k + 1) : ℚ) * ((2 * n).choose n : ℚ) * ((2 * k).choose k : ℚ) * h2q -
        ((n - k : ℕ) : ℚ) * ((2 * n).choose n : ℚ) * (n.choose k : ℚ) * h1q
    have hne : (2 * (2 * k + 1) : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    rw [hrec_S, hih, hstep_bin]

private lemma main_proof (n : ℕ) :
    a n = PowerSeries.coeff n
      ((1 + PowerSeries.X) ^ (2 * n) *
        (Polynomial.aeval ((1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹) (legendrePoly n)) ^ 2) := by
  rw [diag_eq_product_sum n]
  set w : PowerSeries ℚ := (1 + PowerSeries.X) * (1 - PowerSeries.X)⁻¹
  have hsq : (Polynomial.aeval w (legendrePoly n)) ^ 2 =
      Polynomial.aeval w (legendrePoly n ^ 2) := (map_pow (Polynomial.aeval w) _ 2).symm
  rw [hsq, clausen_legendre_sq n, map_sum]
  have hw_u : Polynomial.aeval w uPoly = PowerSeries.X * (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ ^ 2 := by
    unfold uPoly
    simp only [map_mul, map_sub, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
    have hinv : (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ * (1 - PowerSeries.X) = 1 :=
      inv_one_sub_X_mul
    have h4 : (4 : PowerSeries ℚ) * (algebraMap ℚ (PowerSeries ℚ) (1 / 4 : ℚ)) = 1 := by
      rw [← map_ofNat (algebraMap ℚ (PowerSeries ℚ)) 4, ← map_mul]; norm_num
    have hw_eq : w ^ 2 - 1 = 4 * PowerSeries.X * (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ ^ 2 := by
      dsimp only [w]
      have h1 : (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ ^ 2 * (1 - PowerSeries.X) ^ 2 = 1 := by
        rw [← mul_pow, hinv, one_pow]
      linear_combination h1
    rw [hw_eq]
    linear_combination PowerSeries.X * (1 - PowerSeries.X : PowerSeries ℚ)⁻¹ ^ 2 * h4
  rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_mul (Polynomial.aeval w), map_pow (Polynomial.aeval w), Polynomial.aeval_C,
    hw_u, mul_pow, ← pow_mul]
  have hre : (1 + PowerSeries.X : PowerSeries ℚ) ^ (2 * n) *
      ((algebraMap ℚ (PowerSeries ℚ)) (clausenCoeff n k) *
        (PowerSeries.X ^ k * (1 - PowerSeries.X)⁻¹ ^ (2 * k))) =
      clausenCoeff n k • (PowerSeries.X ^ k *
        ((1 + PowerSeries.X) ^ (2 * n) * (1 - PowerSeries.X)⁻¹ ^ (2 * k))) := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [mul_smul_comm, smul_mul_assoc, one_mul]
    congr 1; ring
  rw [hre, map_smul, PowerSeries.coeff_X_pow_mul' _ k n, if_pos hkle,
    coeff_prod_formula n k hkle, smul_eq_mul]
  unfold clausenCoeff
  have hc0 : ((2 * k).choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ 2 * k)).ne'
  push_cast
  field_simp [hc0]

end OMA.S_oeis_a274786.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a274786.main :=
  OMA.S_oeis_a274786.Proof.main_proof
