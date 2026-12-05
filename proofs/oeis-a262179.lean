import OMAStatements.S_oeis_a262179
import Mathlib

namespace A262179

section PS

open PowerSeries Finset

noncomputable def g : PowerSeries ℚ := PowerSeries.mk (fun k => 1 / ((2 * k + 1).factorial : ℚ))

lemma u_eq : OMA.S_oeis_a262179.u = g - 1 := rfl

lemma coeff_g (k : ℕ) : coeff k g = 1 / ((2 * k + 1).factorial : ℚ) := by
  simp [g, coeff_mk]

lemma const_g : constantCoeff g = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_g]; simp

lemma c2 : (2 : PowerSeries ℚ) = C (2:ℚ) := (map_ofNat (C (R := ℚ)) 2).symm
lemma c3 : (3 : PowerSeries ℚ) = C (3:ℚ) := (map_ofNat (C (R := ℚ)) 3).symm
lemma c4 : (4 : PowerSeries ℚ) = C (4:ℚ) := (map_ofNat (C (R := ℚ)) 4).symm
lemma c6 : (6 : PowerSeries ℚ) = C (6:ℚ) := (map_ofNat (C (R := ℚ)) 6).symm

lemma ode : X * d⁄dX ℚ (d⁄dX ℚ g) * 4 + d⁄dX ℚ g * 6 = g := by
  rw [c4, c6]
  ext k
  rw [map_add, coeff_mul_C, coeff_mul_C]
  rcases k with _ | k
  · rw [coeff_zero_X_mul, coeff_derivative, coeff_g, coeff_g]
    norm_num [Nat.factorial]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative, coeff_g, coeff_g]
    have e1 : 2 * (k + 1 + 1) + 1 = 2 * (k + 1) + 1 + 1 + 1 := by ring
    rw [e1, Nat.factorial_succ (2 * (k + 1) + 1 + 1), Nat.factorial_succ (2 * (k + 1) + 1)]
    have hF : ((2 * (k + 1) + 1).factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma pyth : (g + X * d⁄dX ℚ g + X * d⁄dX ℚ g) * (g + X * d⁄dX ℚ g + X * d⁄dX ℚ g)
    = 1 + X * (g * g) := by
  apply derivative.ext
  · simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_X, Derivation.map_one_eq_zero]
    linear_combination (g + X * d⁄dX ℚ g + X * d⁄dX ℚ g) * ode
  · simp [const_g]

lemma D_pow (f : PowerSeries ℚ) (n : ℕ) :
    d⁄dX ℚ (f ^ (n + 1)) = ((n + 1 : ℕ) : PowerSeries ℚ) * f ^ n * d⁄dX ℚ f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih]
    simp only [smul_eq_mul]
    push_cast
    ring

lemma pow_id (j : ℕ) :
    (((j + 2) * (j + 1) : ℕ) : PowerSeries ℚ) * g ^ (j + 2)
      + ((4 * j + 6 : ℕ) : PowerSeries ℚ) * (X * d⁄dX ℚ (g ^ (j + 2)))
      + ((4 : ℕ) : PowerSeries ℚ) * (X * d⁄dX ℚ (X * d⁄dX ℚ (g ^ (j + 2))))
    = (((j + 2) * (j + 1) : ℕ) : PowerSeries ℚ) * g ^ j
      + (((j + 2) ^ 2 : ℕ) : PowerSeries ℚ) * (X * g ^ (j + 2)) := by
  have h1 := ode
  have h2 := pyth
  have hD1 : d⁄dX ℚ (g ^ (j + 2)) = ((j + 2 : ℕ) : PowerSeries ℚ) * g ^ (j + 1) * d⁄dX ℚ g :=
    D_pow g (j + 1)
  rw [hD1]
  simp only [Derivation.leibniz, Derivation.map_natCast, derivative_X, D_pow g j, smul_eq_mul]
  push_cast
  linear_combination ((j : PowerSeries ℚ) + 2) * (j + 1) * g ^ j * h2
    + ((j : PowerSeries ℚ) + 2) * X * g ^ j * g * h1

lemma theta (f : PowerSeries ℚ) (n : ℕ) : coeff n (X * d⁄dX ℚ f) = (n : ℚ) * coeff n f := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

lemma coeff_natCast_mul (a n : ℕ) (f : PowerSeries ℚ) :
    coeff n ((a : PowerSeries ℚ) * f) = (a : ℚ) * coeff n f := by
  rw [← map_natCast (C (R := ℚ)) a, coeff_C_mul]

lemma gam_rec (j m : ℕ) :
    ((j:ℚ) + 2 * m + 4) * (j + 2 * m + 3) * coeff (m + 1) (g ^ (j + 2))
      = ((j:ℚ) + 2) * (j + 1) * coeff (m + 1) (g ^ j)
        + (j + 2) ^ 2 * coeff m (g ^ (j + 2)) := by
  have h := congrArg (coeff (m + 1)) (pow_id j)
  simp only [map_add, coeff_natCast_mul, theta] at h
  rw [coeff_succ_X_mul] at h
  push_cast at h
  linear_combination h

noncomputable def t (k : ℚ) (i : ℕ) : ℚ := (2 * k + 2 * i + 1) * (k + i + 1)

lemma q_formula (m : ℕ) : ∀ k : ℕ, OMA.S_oeis_a262179.q m k
    = (1/2 : ℚ) ^ m * (∏ i ∈ range m, t (k:ℚ) i) * coeff m (g ^ (2 * k)) := by
  induction m with
  | zero => intro k; simp [OMA.S_oeis_a262179.q, const_g]
  | succ m ihm =>
    intro k
    induction k with
    | zero => simp [OMA.S_oeis_a262179.q]
    | succ k ihk =>
      have hq : OMA.S_oeis_a262179.q (m + 1) (k + 1) = OMA.S_oeis_a262179.q (m + 1) k
          + ((k + 1 : ℕ) : ℚ) ^ 2 * OMA.S_oeis_a262179.q m (k + 1) := by
        simp only [OMA.S_oeis_a262179.q]
        rw [Finset.sum_Icc_succ_top (by omega)]
      rw [hq, ihk, ihm (k + 1)]
      have hrec := gam_rec (2 * k) m
      have e1 : ∏ i ∈ range (m + 1), t ((k + 1 : ℕ) : ℚ) i
          = (∏ i ∈ range m, t ((k + 1 : ℕ) : ℚ) i) * t ((k + 1 : ℕ) : ℚ) m :=
        Finset.prod_range_succ _ _
      have e2 : ∏ i ∈ range (m + 1), t (k : ℚ) i
          = (∏ i ∈ range m, t ((k + 1 : ℕ) : ℚ) i) * t (k : ℚ) 0 := by
        rw [Finset.prod_range_succ']
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        simp only [t]; push_cast; ring
      rw [e1, e2]
      have e3 : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [e3]
      generalize (∏ i ∈ range m, t ((k + 1 : ℕ) : ℚ) i) = P
      simp only [t]
      push_cast at hrec ⊢
      linear_combination -((1/2 : ℚ) ^ (m + 1) * P / 2) * hrec

lemma X_dvd_u : (X : PowerSeries ℚ) ∣ OMA.S_oeis_a262179.u := by
  rw [X_dvd_iff, u_eq]; simp [const_g]

lemma Du : d⁄dX ℚ OMA.S_oeis_a262179.u = d⁄dX ℚ g := by
  rw [u_eq]; simp

lemma L_succ (N : ℕ) : OMA.S_oeis_a262179.L (N + 1) = OMA.S_oeis_a262179.L N
    + C (((-1 : ℚ) ^ (N + 1)) / ((N + 1 : ℕ) : ℚ)) * OMA.S_oeis_a262179.u ^ (N + 1) := by
  unfold OMA.S_oeis_a262179.L
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma X_dvd_L (N : ℕ) : (X : PowerSeries ℚ) ∣ OMA.S_oeis_a262179.L N := by
  unfold OMA.S_oeis_a262179.L
  apply Finset.dvd_sum
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  exact Dvd.dvd.mul_left (dvd_trans X_dvd_u (dvd_pow_self _ (by omega))) _

lemma gDL (N : ℕ) : g * d⁄dX ℚ (OMA.S_oeis_a262179.L N)
    = -(d⁄dX ℚ g) + (-1) ^ N * OMA.S_oeis_a262179.u ^ N * d⁄dX ℚ g := by
  induction N with
  | zero => simp [OMA.S_oeis_a262179.L]
  | succ N ih =>
    have hc : C (((-1 : ℚ) ^ (N + 1)) / ((N + 1 : ℕ) : ℚ)) * ((N + 1 : ℕ) : PowerSeries ℚ)
        = (-1) ^ (N + 1) := by
      rw [← map_natCast (C (R := ℚ)) (N + 1), ← map_mul]
      have hne : ((N + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hne]
      simp
    have hd : d⁄dX ℚ (C (((-1 : ℚ) ^ (N + 1)) / ((N + 1 : ℕ) : ℚ)) * OMA.S_oeis_a262179.u ^ (N + 1))
        = C (((-1 : ℚ) ^ (N + 1)) / ((N + 1 : ℕ) : ℚ))
          * (((N + 1 : ℕ) : PowerSeries ℚ) * OMA.S_oeis_a262179.u ^ N * d⁄dX ℚ g) := by
      rw [Derivation.leibniz, derivative_C, D_pow, Du]; simp
    have hu : OMA.S_oeis_a262179.u = g - 1 := u_eq
    rw [L_succ, map_add, hd, mul_add, ih]
    linear_combination (g * OMA.S_oeis_a262179.u ^ N * d⁄dX ℚ g) * hc
      + ((-1) ^ N * OMA.S_oeis_a262179.u ^ N * d⁄dX ℚ g) * hu

lemma ode_uniq (T h rho : PowerSeries ℚ) (N : ℕ) (h0 : coeff 0 T = 0)
    (heq : g * d⁄dX ℚ T = h * T + rho) (hrho : X ^ N ∣ rho) :
    ∀ i, i ≤ N → coeff i T = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | i
    · exact h0
    · have h1 := congrArg (coeff i) heq
      have hR : ∑ p ∈ antidiagonal i, coeff p.1 h * coeff p.2 T = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega) (by omega), mul_zero]
      have hLs : ∑ p ∈ antidiagonal i, coeff p.1 g * coeff p.2 (d⁄dX ℚ T)
          = coeff (i + 1) T * ((i:ℚ) + 1) := by
        rw [Finset.sum_eq_single (0, i)]
        · rw [coeff_derivative, coeff_zero_eq_constantCoeff_apply, const_g, one_mul]
        · rintro ⟨a, b⟩ hp hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          dsimp only at hp ⊢
          have ha : a ≠ 0 := by
            rintro rfl
            apply hne
            rw [zero_add] at hp
            rw [hp]
          rw [coeff_derivative, ih (b + 1) (by omega) (by omega), zero_mul, mul_zero]
        · intro hn
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) hn
      rw [map_add, coeff_mul, coeff_mul, hR, hLs, (X_pow_dvd_iff.mp hrho) i (by omega)] at h1
      have hne : ((i:ℚ) + 1) ≠ 0 := by positivity
      rw [add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right hne

noncomputable def ee (N K : ℕ) (j : ℕ) : PowerSeries ℚ :=
  C (((-(K:ℚ)) ^ j) / (j.factorial : ℚ)) * OMA.S_oeis_a262179.L N ^ j

noncomputable def EE (N K : ℕ) : PowerSeries ℚ := ∑ j ∈ range (N + 1), ee N K j

lemma D_ee_succ (N K i : ℕ) : d⁄dX ℚ (ee N K (i + 1))
    = C (-(K:ℚ)) * ee N K i * d⁄dX ℚ (OMA.S_oeis_a262179.L N) := by
  unfold ee
  rw [Derivation.leibniz, derivative_C, D_pow]
  simp only [smul_eq_mul, mul_zero, add_zero]
  have hc : C (((-(K:ℚ)) ^ (i + 1)) / ((i + 1).factorial : ℚ)) * ((i + 1 : ℕ) : PowerSeries ℚ)
      = C (-(K:ℚ)) * C (((-(K:ℚ)) ^ i) / (i.factorial : ℚ)) := by
    rw [← map_natCast (C (R := ℚ)) (i + 1), ← map_mul, ← map_mul]
    congr 1
    rw [Nat.factorial_succ]
    have hne : (i.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  linear_combination (OMA.S_oeis_a262179.L N ^ i * d⁄dX ℚ (OMA.S_oeis_a262179.L N)) * hc

lemma D_EE (N K : ℕ) : d⁄dX ℚ (EE N K)
    = C (-(K:ℚ)) * (EE N K - ee N K N) * d⁄dX ℚ (OMA.S_oeis_a262179.L N) := by
  have h1 : EE N K - ee N K N = ∑ j ∈ range N, ee N K j := by
    unfold EE; rw [Finset.sum_range_succ]; ring
  rw [h1]
  unfold EE
  rw [Finset.sum_range_succ', map_add, map_sum]
  have h0 : d⁄dX ℚ (ee N K 0) = 0 := by simp [ee]
  rw [h0, add_zero, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_ee_succ]

lemma gDpow (K : ℕ) : g * d⁄dX ℚ (g ^ K) = (K : PowerSeries ℚ) * g ^ K * d⁄dX ℚ g := by
  rcases K with _ | K
  · simp
  · rw [D_pow]; ring

lemma coeff0_EE (N K : ℕ) : coeff 0 (EE N K) = 1 := by
  have hL0 : constantCoeff (OMA.S_oeis_a262179.L N) = 0 := X_dvd_iff.mp (X_dvd_L N)
  unfold EE
  rw [map_sum, Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp [ee]
  · intro i _
    simp [ee, hL0]

lemma exp_log (N K : ℕ) :
    ∑ j ∈ range (N + 1), coeff N (OMA.S_oeis_a262179.L N ^ j) / (j.factorial : ℚ) * (-(K:ℚ)) ^ j
    = coeff N (g ^ K) := by
  have hCK : C (-(K:ℚ)) = -(K : PowerSeries ℚ) := by simp
  have h0 : coeff 0 (EE N K - g ^ K) = 0 := by
    rw [map_sub, coeff0_EE]; simp [const_g]
  have hd1 : X ^ N ∣ ee N K N := Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (X_dvd_L N) N) _
  have hd2 : (X : PowerSeries ℚ) ^ N ∣ OMA.S_oeis_a262179.u ^ N := pow_dvd_pow_of_dvd X_dvd_u N
  have hrho : X ^ N ∣ ee N K N * (-(K : PowerSeries ℚ) * d⁄dX ℚ g)
      + OMA.S_oeis_a262179.u ^ N * (C (-(K:ℚ)) * (EE N K - ee N K N) * (-1) ^ N * d⁄dX ℚ g) :=
    dvd_add (Dvd.dvd.mul_right hd1 _) (Dvd.dvd.mul_right hd2 _)
  have heq : g * d⁄dX ℚ (EE N K - g ^ K) = ((K : PowerSeries ℚ) * d⁄dX ℚ g) * (EE N K - g ^ K)
      + (ee N K N * (-(K : PowerSeries ℚ) * d⁄dX ℚ g)
      + OMA.S_oeis_a262179.u ^ N * (C (-(K:ℚ)) * (EE N K - ee N K N) * (-1) ^ N * d⁄dX ℚ g)) := by
    rw [map_sub, mul_sub, D_EE, gDpow]
    linear_combination (C (-(K:ℚ)) * (EE N K - ee N K N)) * gDL N
      + (-(EE N K - ee N K N) * d⁄dX ℚ g) * hCK
  have hT := ode_uniq _ _ _ N h0 heq hrho N le_rfl
  rw [map_sub, sub_eq_zero] at hT
  rw [← hT]
  unfold EE ee
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_C_mul]; ring

def Z2 (q : ℚ) : Prop := ∃ b : ℕ, Odd b ∧ ∃ a : ℤ, q * b = a

lemma Z2_int (z : ℤ) : Z2 z := ⟨1, odd_one, z, by simp⟩

lemma Z2_mul {p q : ℚ} (hp : Z2 p) (hq : Z2 q) : Z2 (p * q) := by
  obtain ⟨b, hb, a, ha⟩ := hp
  obtain ⟨d, hd, c, hc⟩ := hq
  exact ⟨b * d, hb.mul hd, a * c, by push_cast; rw [← ha, ← hc]; ring⟩

lemma Z2_add {p q : ℚ} (hp : Z2 p) (hq : Z2 q) : Z2 (p + q) := by
  obtain ⟨b, hb, a, ha⟩ := hp
  obtain ⟨d, hd, c, hc⟩ := hq
  exact ⟨b * d, hb.mul hd, a * d + c * b, by push_cast; rw [← ha, ← hc]; ring⟩

lemma Z2_neg {p : ℚ} (hp : Z2 p) : Z2 (-p) := by
  have h := Z2_mul (Z2_int (-1)) hp
  simpa using h

lemma Z2_nat (n : ℕ) : Z2 (n : ℚ) := by
  have h := Z2_int (n : ℤ)
  simpa using h

lemma Z2_sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, Z2 (f i)) :
    Z2 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Z2_int 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Z2_add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma Z2_of_mul_odd {p : ℚ} (n : ℕ) (hn : Odd n) (h : Z2 (p * n)) : Z2 p := by
  obtain ⟨b, hb, a, ha⟩ := h
  exact ⟨n * b, hn.mul hb, a, by push_cast; rw [← ha]; ring⟩

noncomputable def y : PowerSeries ℚ := d⁄dX ℚ g * g⁻¹ + d⁄dX ℚ g * g⁻¹

lemma gy : g * y = d⁄dX ℚ g + d⁄dX ℚ g := by
  unfold y
  have hmul : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g (by rw [const_g]; exact one_ne_zero)
  linear_combination (2 * d⁄dX ℚ g) * hmul

lemma riccati : y * 3 + X * d⁄dX ℚ y * 2 = 1 - X * (y * y) := by
  have h := congrArg (d⁄dX ℚ) gy
  simp only [Derivation.leibniz, smul_eq_mul, map_add] at h
  have hg0 : g ≠ 0 := by
    intro h0
    have hc := const_g
    rw [h0] at hc
    simp at hc
  apply mul_left_cancel₀ hg0
  linear_combination (2 * X) * h + (X * y + 3) * gy + ode

lemma y_coeff0 : coeff 0 y * 3 = 1 := by
  have h := congrArg (coeff 0) riccati
  rw [c3, c2, map_add, coeff_mul_C, coeff_mul_C, theta, map_sub, coeff_one, if_pos rfl,
    coeff_zero_X_mul] at h
  push_cast at h
  linear_combination h

lemma y_coeff (k : ℕ) : coeff (k + 1) y * ((2 * k + 5 : ℕ) : ℚ)
    = -(∑ p ∈ antidiagonal k, coeff p.1 y * coeff p.2 y) := by
  have h := congrArg (coeff (k + 1)) riccati
  rw [c3, c2, map_add, coeff_mul_C, coeff_mul_C, theta, map_sub, coeff_one,
    if_neg (Nat.succ_ne_zero k), coeff_succ_X_mul, coeff_mul] at h
  push_cast at h ⊢
  linear_combination h

lemma y_Z2 : ∀ k, Z2 (coeff k y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · exact ⟨3, by decide, 1, by have h := y_coeff0; push_cast; linear_combination h⟩
    · apply Z2_of_mul_odd (2 * k + 5) ⟨k + 2, by ring⟩
      rw [y_coeff]
      apply Z2_neg
      apply Z2_sum
      intro p hp
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      exact Z2_mul (ih p.1 (by omega)) (ih p.2 (by omega))

lemma DL_coeff (N i : ℕ) (hi : i < N) :
    coeff (i + 1) (OMA.S_oeis_a262179.L N) * ((i:ℚ) + 1) * 2 = -coeff i y := by
  have h1 := gDL N
  have hinv : g⁻¹ * g = 1 := PowerSeries.inv_mul_cancel g (by rw [const_g]; exact one_ne_zero)
  have h2 : d⁄dX ℚ (OMA.S_oeis_a262179.L N) * 2 + y
      = OMA.S_oeis_a262179.u ^ N * (g⁻¹ * 2 * (-1) ^ N * d⁄dX ℚ g) := by
    linear_combination (2 * g⁻¹) * h1 + g⁻¹ * gy
      - (2 * d⁄dX ℚ (OMA.S_oeis_a262179.L N) + y) * hinv
  have hdvd : X ^ N ∣ OMA.S_oeis_a262179.u ^ N * (g⁻¹ * 2 * (-1) ^ N * d⁄dX ℚ g) :=
    Dvd.dvd.mul_right (pow_dvd_pow_of_dvd X_dvd_u N) _
  have h3 := congrArg (coeff i) h2
  rw [(X_pow_dvd_iff.mp hdvd) i hi, map_add, c2, coeff_mul_C, coeff_derivative] at h3
  linear_combination h3

lemma coeff_pow_diag (f : PowerSeries ℚ) (hf : X ∣ f) (n : ℕ) :
    coeff n (f ^ n) = (coeff 1 f) ^ n := by
  obtain ⟨h, rfl⟩ := hf
  rw [mul_pow, show coeff 1 (X * h) = coeff 0 h from coeff_succ_X_mul 0 h]
  have h1 := coeff_X_pow_mul (h ^ n) n 0
  rw [zero_add] at h1
  rw [h1, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_pow]

lemma top_coeff (N : ℕ) : coeff N (OMA.S_oeis_a262179.L N ^ N) = (-1/6 : ℚ) ^ N := by
  rcases N with _ | N
  · simp
  · rw [coeff_pow_diag _ (X_dvd_L _)]
    congr 1
    have h := DL_coeff (N + 1) 0 (by omega)
    have h0 := y_coeff0
    push_cast at h
    linear_combination h / 2 - h0 / 6

lemma hurwitz (N : ℕ) : ∀ j k : ℕ, k ≤ N →
    Z2 ((k.factorial : ℚ) * coeff k ((C (2:ℚ) * OMA.S_oeis_a262179.L N) ^ j)
      / (j.factorial : ℚ)) := by
  intro j
  induction j with
  | zero =>
    intro k _
    rw [pow_zero, coeff_one]
    split_ifs with h
    · subst h; simpa using Z2_int 1
    · simpa using Z2_int 0
  | succ j ih =>
    intro k hk
    rcases k with _ | k
    · have h0 : coeff 0 ((C (2:ℚ) * OMA.S_oeis_a262179.L N) ^ (j + 1)) = 0 := by
        have hL0 : constantCoeff (OMA.S_oeis_a262179.L N) = 0 := X_dvd_iff.mp (X_dvd_L N)
        simp [hL0]
      rw [h0]; simpa using Z2_int 0
    · have hDA : ∀ b, b < N → coeff b (d⁄dX ℚ (C (2:ℚ) * OMA.S_oeis_a262179.L N))
          = -coeff b y := by
        intro b hb
        rw [Derivation.leibniz, derivative_C]
        simp only [smul_eq_mul, mul_zero, add_zero]
        rw [coeff_C_mul, coeff_derivative]
        have h := DL_coeff N b hb
        linear_combination h
      generalize (C (2:ℚ) * OMA.S_oeis_a262179.L N) = A at ih hDA ⊢
      have hD : coeff k (d⁄dX ℚ (A ^ (j + 1))) = coeff (k + 1) (A ^ (j + 1)) * ((k:ℚ) + 1) :=
        coeff_derivative _ _
      rw [D_pow, mul_assoc, coeff_natCast_mul, coeff_mul] at hD
      have hsum : ∑ p ∈ antidiagonal k, ((k.choose p.2 : ℕ) : ℚ)
            * ((p.1.factorial : ℚ) * coeff p.1 (A ^ j) / (j.factorial : ℚ))
            * ((p.2.factorial : ℚ) * coeff p.2 (d⁄dX ℚ A))
          = (k.factorial : ℚ) / (j.factorial : ℚ)
            * ∑ p ∈ antidiagonal k, coeff p.1 (A ^ j) * coeff p.2 (d⁄dX ℚ A) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hch : ((k.choose p.2 : ℕ) : ℚ) * (p.1.factorial : ℚ) * (p.2.factorial : ℚ)
            = (k.factorial : ℚ) := by
          rw [← hp']
          exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
        rw [← hch]; ring
      have hkne : ((k:ℚ) + 1) ≠ 0 := by positivity
      have hjne : (j.factorial : ℚ) ≠ 0 := by positivity
      have hc : coeff (k + 1) (A ^ (j + 1))
          = ((j + 1 : ℕ) : ℚ) * (∑ p ∈ antidiagonal k, coeff p.1 (A ^ j) * coeff p.2 (d⁄dX ℚ A))
            / ((k:ℚ) + 1) := by
        rw [eq_div_iff hkne]
        linear_combination (-1 : ℚ) * hD
      have key : (((k + 1).factorial : ℚ)) * coeff (k + 1) (A ^ (j + 1))
            / ((j + 1).factorial : ℚ)
          = ∑ p ∈ antidiagonal k, ((k.choose p.2 : ℕ) : ℚ)
            * ((p.1.factorial : ℚ) * coeff p.1 (A ^ j) / (j.factorial : ℚ))
            * ((p.2.factorial : ℚ) * coeff p.2 (d⁄dX ℚ A)) := by
        rw [hsum, hc, Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        field_simp
      rw [key]
      apply Z2_sum
      intro p hp
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      refine Z2_mul (Z2_mul (Z2_nat _) (ih p.1 (by omega))) ?_
      rw [hDA p.2 (by omega)]
      exact Z2_mul (Z2_nat _) (Z2_neg (y_Z2 _))

end PS

noncomputable def cc (N j : ℕ) : ℚ :=
  PowerSeries.coeff N (OMA.S_oeis_a262179.L N ^ j) / (j.factorial : ℚ)

lemma c_Z2 (N j : ℕ) : Z2 ((2:ℚ) ^ j * (N.factorial : ℚ) * cc N j) := by
  have h := hurwitz N j N le_rfl
  rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul] at h
  convert h using 1
  unfold cc
  ring

lemma den_dvd_of_mul_eq (q : ℚ) (b : ℕ) (hb : b ≠ 0) (a : ℤ) (h : q * b = a) : q.den ∣ b := by
  have hq : q = Rat.divInt a b := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hb)]
    exact_mod_cast h
  rw [hq]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd a b)

lemma mul_eq_of_den_dvd (q : ℚ) (M : ℕ) (h : q.den ∣ M) : ∃ z : ℤ, (M:ℚ) * q = z := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨q.num * s, ?_⟩
  push_cast
  have h1 := Rat.mul_den_eq_num q
  linear_combination (s:ℚ) * h1

lemma int_of_Z2 (r : ℚ) (N : ℕ) (h2 : Z2 r) (z : ℤ) (hz : r * (2:ℚ) ^ N = z) :
    ∃ w : ℤ, r = w := by
  obtain ⟨b, hb, a, ha⟩ := h2
  have hbne : b ≠ 0 := by
    rintro rfl
    exact absurd hb (by decide)
  have h1 : r.den ∣ b := den_dvd_of_mul_eq r b hbne a ha
  have h2' : r.den ∣ 2 ^ N :=
    den_dvd_of_mul_eq r (2 ^ N) (by positivity) z (by push_cast; exact hz)
  have hodd : Odd r.den := Odd.of_dvd_nat hb h1
  have hcop : Nat.Coprime r.den (2 ^ N) := Nat.Coprime.pow_right N (Nat.coprime_two_right.mpr hodd)
  have h1' : r.den = 1 := Nat.Coprime.eq_one_of_dvd hcop h2'
  exact ⟨r.num, ((Rat.den_eq_one_iff r).mp h1').symm⟩

section Poly

open Polynomial

noncomputable def RZ (N : ℕ) : ℤ[X] :=
  ∏ i ∈ Finset.range N, ((C (2:ℤ) * X + C (2 * (i:ℤ) + 1)) * (X + C ((i:ℤ) + 1)))

noncomputable def S2 (N : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (N + 1), monomial j (cc N j * (-2 : ℚ) ^ j)

lemma RZ_prim (N : ℕ) : (RZ N).IsPrimitive := by
  induction N with
  | zero => unfold RZ; rw [Finset.prod_range_zero]; exact isPrimitive_one
  | succ N ih =>
    unfold RZ at ih ⊢
    rw [Finset.prod_range_succ]
    refine ih.mul (IsPrimitive.mul ?_ (monic_X_add_C _).isPrimitive)
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have e1 : (C (2:ℤ) * X + C (2 * (N:ℤ) + 1)).coeff 1 = 2 := by
      rw [coeff_add, coeff_C_mul, coeff_X_one, coeff_C]; simp
    have e0 : (C (2:ℤ) * X + C (2 * (N:ℤ) + 1)).coeff 0 = 2 * (N:ℤ) + 1 := by
      rw [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero]; simp
    have h1 := hr 1
    have h0 := hr 0
    rw [e1] at h1
    rw [e0] at h0
    apply isUnit_of_dvd_one
    have h3 := dvd_sub h0 (Dvd.dvd.mul_left h1 (N:ℤ))
    have e : (2 * (N:ℤ) + 1) - (N:ℤ) * 2 = 1 := by ring
    rw [e] at h3
    exact h3

lemma RZ_eval (N : ℕ) (k : ℚ) :
    eval k ((RZ N).map (Int.castRingHom ℚ)) = ∏ i ∈ Finset.range N, t k i := by
  unfold RZ
  rw [Polynomial.map_prod, eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [t]
  try ring

lemma RZ_deg (N : ℕ) : ((RZ N).map (Int.castRingHom ℚ)).natDegree ≤ 2 * N := by
  refine natDegree_map_le.trans ?_
  unfold RZ
  refine (natDegree_prod_le _ _).trans ?_
  have h : ∀ i ∈ Finset.range N,
      ((C (2:ℤ) * X + C (2 * (i:ℤ) + 1)) * (X + C ((i:ℤ) + 1))).natDegree ≤ 2 := by
    intro i _
    compute_degree
  refine (Finset.sum_le_sum h).trans ?_
  simp [mul_comm]

lemma S2_deg (N : ℕ) : (S2 N).natDegree ≤ N := by
  unfold S2
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact (natDegree_monomial_le _).trans (by omega)

noncomputable def FF (N : ℕ) : ℚ[X] :=
  C ((1/2 : ℚ) ^ N) * (RZ N).map (Int.castRingHom ℚ) * S2 N

lemma FF_deg (N : ℕ) : (FF N).natDegree ≤ 3 * N := by
  unfold FF
  refine natDegree_mul_le.trans ?_
  have h1 := (natDegree_C_mul_le ((1/2:ℚ) ^ N) ((RZ N).map (Int.castRingHom ℚ))).trans (RZ_deg N)
  have h2 := S2_deg N
  omega

lemma Qpoly_eq (N : ℕ) : OMA.S_oeis_a262179.Qpoly N = FF N := by
  symm
  unfold OMA.S_oeis_a262179.Qpoly
  apply Lagrange.eq_interpolate_of_eval_eq
  · exact Nat.cast_injective.injOn
  · rw [Finset.card_range]
    exact (degree_le_of_natDegree_le (FF_deg N)).trans_lt
      (by exact_mod_cast Nat.lt_succ_self (3 * N))
  · intro k _
    unfold FF
    rw [eval_mul, eval_mul, eval_C, RZ_eval, q_formula]
    congr 1
    rw [← exp_log N (2 * k)]
    unfold S2
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_monomial]
    unfold cc
    push_cast
    ring

lemma S2_coeff (N j : ℕ) (hj : j ≤ N) : (S2 N).coeff j = cc N j * (-2 : ℚ) ^ j := by
  unfold S2
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (N + 1)) j, if_pos (Finset.mem_range.mpr (by omega))]

lemma bwd (N M : ℕ)
    (h : ∀ k, ∃ z : ℤ, (M:ℚ) * (OMA.S_oeis_a262179.Qpoly N).coeff k = z) :
    ∀ j, j ≤ N → ∃ z : ℤ, (M:ℚ) * cc N j = z := by
  have hl : C (M:ℚ) * OMA.S_oeis_a262179.Qpoly N ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    obtain ⟨z, hz⟩ := h k
    exact ⟨z, by rw [coeff_C_mul, hz]; simp⟩
  obtain ⟨Qi, hQi⟩ := (mem_lifts _).mp hl
  have hdvd : RZ N ∣ Qi := by
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (RZ_prim N), hQi, Qpoly_eq]
    exact ⟨C (M:ℚ) * C ((1/2 : ℚ) ^ N) * S2 N, by unfold FF; ring⟩
  obtain ⟨W, hW⟩ := hdvd
  have hmap : (RZ N).map (Int.castRingHom ℚ) ≠ 0 := by
    intro h0
    apply (RZ_prim N).ne_zero
    apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    rw [h0, Polynomial.map_zero]
  have hT : C (M:ℚ) * C ((1/2 : ℚ) ^ N) * S2 N = W.map (Int.castRingHom ℚ) := by
    apply mul_left_cancel₀ hmap
    rw [← Polynomial.map_mul, ← hW, hQi, Qpoly_eq]
    unfold FF
    ring
  intro j hj
  have hc := congrArg (fun p => p.coeff j) hT
  simp only [mul_assoc, coeff_C_mul, S2_coeff N j hj, coeff_map, eq_intCast] at hc
  refine ⟨W.coeff j * (-1) ^ j * 2 ^ (N - j), ?_⟩
  push_cast
  rw [← hc]
  have e1 : (-2 : ℚ) ^ j * (-1) ^ j = 2 ^ j := by rw [← mul_pow]; norm_num
  have e2 : (2:ℚ) ^ N = 2 ^ j * 2 ^ (N - j) := by rw [← pow_add]; congr 1; omega
  have e3 : (1/2 : ℚ) ^ N * 2 ^ N = 1 := by rw [← mul_pow]; norm_num
  linear_combination -((M:ℚ) * cc N j * (1/2 : ℚ) ^ N * 2 ^ (N - j)) * e1
    + ((M:ℚ) * cc N j * (1/2 : ℚ) ^ N) * e2 - ((M:ℚ) * cc N j) * e3

lemma fwd (N M : ℕ) (h : ∀ j, j ≤ N → ∃ z : ℤ, (M:ℚ) * cc N j = z) :
    ∀ k, ∃ z : ℤ, (M:ℚ) * (OMA.S_oeis_a262179.Qpoly N).coeff k = z := by
  have hr : ∀ j, j ≤ N → ∃ w : ℤ, (M:ℚ) * (1/2 : ℚ) ^ N * (cc N j * (-2 : ℚ) ^ j) = w := by
    intro j hj
    obtain ⟨zN, hzN⟩ := h N le_rfl
    obtain ⟨zj, hzj⟩ := h j hj
    have htop : cc N N = (-1/6 : ℚ) ^ N / (N.factorial : ℚ) := by unfold cc; rw [top_coeff]
    have hNf : (N.factorial : ℚ) ≠ 0 := by positivity
    have h6 : (-1/6 : ℚ) ^ N * (-6 : ℚ) ^ N = 1 := by rw [← mul_pow]; norm_num
    have hM : (M:ℚ) = zN * (-6 : ℚ) ^ N * N.factorial := by
      rw [← hzN, htop]
      have e : (M:ℚ) * ((-1/6 : ℚ) ^ N / (N.factorial : ℚ)) * (-6 : ℚ) ^ N * (N.factorial : ℚ)
          = (M:ℚ) * ((-1/6 : ℚ) ^ N * (-6 : ℚ) ^ N)
            * ((N.factorial : ℚ) / (N.factorial : ℚ)) := by ring
      rw [e, h6, div_self hNf, mul_one, mul_one]
    have e1 : (-6 : ℚ) ^ N * (1/2 : ℚ) ^ N = (-3) ^ N := by rw [← mul_pow]; norm_num
    have e2 : (-2 : ℚ) ^ j = (-1) ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    have e3 : (1/2 : ℚ) ^ N * 2 ^ N = 1 := by rw [← mul_pow]; norm_num
    have hr1 : (M:ℚ) * (1/2 : ℚ) ^ N * (cc N j * (-2 : ℚ) ^ j)
        = ((zN * (-3) ^ N * (-1) ^ j : ℤ) : ℚ) * ((2:ℚ) ^ j * (N.factorial : ℚ) * cc N j) := by
      push_cast
      rw [hM]
      linear_combination ((zN:ℚ) * N.factorial * cc N j * (-2 : ℚ) ^ j) * e1
        + ((zN:ℚ) * N.factorial * cc N j * (-3 : ℚ) ^ N) * e2
    have hZ : Z2 ((M:ℚ) * (1/2 : ℚ) ^ N * (cc N j * (-2 : ℚ) ^ j)) := by
      rw [hr1]; exact Z2_mul (Z2_int _) (c_Z2 N j)
    refine int_of_Z2 _ N hZ (zj * (-2) ^ j) ?_
    push_cast
    rw [← hzj]
    linear_combination ((M:ℚ) * cc N j * (-2 : ℚ) ^ j) * e3
  choose! w hw using hr
  intro k
  refine ⟨(RZ N * ∑ j ∈ Finset.range (N + 1), monomial j (w j)).coeff k, ?_⟩
  rw [← coeff_C_mul, Qpoly_eq]
  have hs : C (M:ℚ) * C ((1/2 : ℚ) ^ N) * S2 N
      = ∑ j ∈ Finset.range (N + 1), (monomial j (w j)).map (Int.castRingHom ℚ) := by
    unfold S2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [map_monomial, ← C_mul, C_mul_monomial, eq_intCast, ← hw j (by omega)]
  have hF : C (M:ℚ) * FF N
      = (RZ N * ∑ j ∈ Finset.range (N + 1), monomial j (w j)).map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_mul, Polynomial.map_sum, ← hs]
    unfold FF
    ring
  rw [hF, coeff_map, eq_intCast]

end Poly

end A262179

theorem OMA.solution : type_of% @OMA.S_oeis_a262179.main := by
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have ha : OMA.S_oeis_a262179.a (N + 1)
      = (Finset.range (N + 1)).lcm (fun m => (A262179.cc N m).den) := by
    unfold OMA.S_oeis_a262179.a A262179.cc
    simp only [Nat.add_sub_cancel]
  have hA : OMA.S_oeis_a262179.A202367 (N + 1) = (Finset.range (3 * N + 1)).lcm
      (fun j => ((OMA.S_oeis_a262179.Qpoly N).coeff j).den) := by
    unfold OMA.S_oeis_a262179.A202367
    simp only [Nat.add_sub_cancel]
  rw [ha, hA]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j hj
    generalize hAdef : (Finset.range (3 * N + 1)).lcm
      (fun j => ((OMA.S_oeis_a262179.Qpoly N).coeff j).den) = A
    by_cases hA0 : A = 0
    · rw [hA0]; exact dvd_zero _
    · have hk : ∀ k, ∃ z : ℤ, (A:ℚ) * (OMA.S_oeis_a262179.Qpoly N).coeff k = z := by
        intro k
        by_cases hk : k ∈ Finset.range (3 * N + 1)
        · apply A262179.mul_eq_of_den_dvd
          rw [← hAdef]
          exact Finset.dvd_lcm hk
        · refine ⟨0, ?_⟩
          have h0 : (OMA.S_oeis_a262179.Qpoly N).coeff k = 0 := by
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            have h1 := A262179.FF_deg N
            rw [← A262179.Qpoly_eq] at h1
            have h2 := Finset.mem_range.not.mp hk
            omega
          rw [h0]; simp
      obtain ⟨z, hz⟩ := A262179.bwd N A hk j (by have := Finset.mem_range.mp hj; omega)
      exact A262179.den_dvd_of_mul_eq _ A hA0 z (by rw [mul_comm]; exact hz)
  · apply Finset.lcm_dvd
    intro k hk
    generalize haDef : (Finset.range (N + 1)).lcm (fun m => (A262179.cc N m).den) = a
    by_cases ha0 : a = 0
    · rw [ha0]; exact dvd_zero _
    · have hj : ∀ j, j ≤ N → ∃ z : ℤ, (a:ℚ) * A262179.cc N j = z := by
        intro j hj
        apply A262179.mul_eq_of_den_dvd
        rw [← haDef]
        exact Finset.dvd_lcm (Finset.mem_range.mpr (by omega))
      obtain ⟨z, hz⟩ := A262179.fwd N a hj k
      exact A262179.den_dvd_of_mul_eq _ a ha0 z (by rw [mul_comm]; exact hz)
