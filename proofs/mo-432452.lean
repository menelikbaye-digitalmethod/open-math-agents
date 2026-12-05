import OMAStatements.S_mo_432452
import Mathlib

/-!
Proof of `OMA.S_mo_432452.main`.

Everything is done over `ℤ` with the truncated products `P N k = ∏_{m=1}^{N} (1 - X^(k*m))`,
for an arbitrary truncation level `N`. Put `B = P N 2`, `C = P N 4`, `A24 = P N 1 ^ 24` and
`G = A24⁻¹ * (1 + 3 * B^48 * C^-24)`, so that the series `f` of the statement is `G / 2`.

* `B^2 ≡ C` modulo `2` (factor by factor), hence `B^4 ≡ C^2` and `B^48 ≡ C^24` modulo `4`;
  therefore `1 + 3 * B^48 * C^-24 ≡ 4 ≡ 0` modulo `4` and `4 ∣ G`.
* `B' ≡ 0` modulo `2` and `C' ≡ 0` modulo `4` (factor by factor), so `(B^48)'` and `(C^24)'`,
  hence `(C^-24)'`, are divisible by `96`, and `(A24⁻¹)'` is divisible by `24`. By the Leibniz
  rule `G' = (A24⁻¹)' * (1 + 3 B^48 C^-24) + A24⁻¹ * 3 * (B^48 C^-24)'` is divisible by `96`.
* Coefficientwise: `c n = coeff n G / 2` is an even integer and `2 * n * c n = n * coeff n G`
  is divisible by `96`.
-/

namespace OMA.P432452

open PowerSeries

/-- The truncated Euler product over `ℤ`. -/
noncomputable def P (N k : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.Icc 1 N, (1 - X ^ (k * m))

lemma prod_sq_sub (s : Finset ℕ) (g h : ℕ → PowerSeries ℤ)
    (H : ∀ m, (2 : PowerSeries ℤ) ∣ g m ^ 2 - h m) :
    (2 : PowerSeries ℤ) ∣ (∏ m ∈ s, g m) ^ 2 - ∏ m ∈ s, h m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := H a
    exact ⟨g a ^ 2 * u + v * ∏ m ∈ s, h m,
      by linear_combination (g a ^ 2) * hu + (∏ m ∈ s, h m) * hv⟩

lemma dvd_deriv_prod (k : PowerSeries ℤ) (s : Finset ℕ) (g : ℕ → PowerSeries ℤ)
    (H : ∀ m, k ∣ derivative ℤ (g m)) : k ∣ derivative ℤ (∏ m ∈ s, g m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz]
    simp only [smul_eq_mul]
    exact dvd_add (Dvd.dvd.mul_left ih _) (Dvd.dvd.mul_left (H a) _)

lemma deriv_factor (k m : ℕ) :
    (k : PowerSeries ℤ) ∣ derivative ℤ (1 - X ^ (k * m)) := by
  rw [map_sub, derivative_one, derivative_pow, derivative_X]
  refine ⟨-((m : PowerSeries ℤ) * X ^ (k * m - 1)), ?_⟩
  push_cast
  ring

lemma two_dvd_deriv_P2 (N : ℕ) : (2 : PowerSeries ℤ) ∣ derivative ℤ (P N 2) := by
  apply dvd_deriv_prod
  intro m
  simpa using deriv_factor 2 m

lemma four_dvd_deriv_P4 (N : ℕ) : (4 : PowerSeries ℤ) ∣ derivative ℤ (P N 4) := by
  apply dvd_deriv_prod
  intro m
  simpa using deriv_factor 4 m

lemma two_dvd_sq_sub (N : ℕ) : (2 : PowerSeries ℤ) ∣ P N 2 ^ 2 - P N 4 := by
  apply prod_sq_sub
  intro m
  have e : (X : PowerSeries ℤ) ^ (4 * m) = (X ^ (2 * m)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    ring
  exact ⟨X ^ (4 * m) - X ^ (2 * m), by rw [e]; ring⟩

lemma four_dvd_pow_sub (N : ℕ) : (4 : PowerSeries ℤ) ∣ P N 2 ^ 48 - P N 4 ^ 24 := by
  obtain ⟨u, hu⟩ := two_dvd_sq_sub N
  have h4 : (4 : PowerSeries ℤ) ∣ P N 2 ^ 4 - P N 4 ^ 2 :=
    ⟨u * P N 4 + u ^ 2, by linear_combination (P N 2 ^ 2 + P N 4 + 2 * u) * hu⟩
  have e : P N 2 ^ 48 - P N 4 ^ 24 = (P N 2 ^ 4) ^ 12 - (P N 4 ^ 2) ^ 12 := by ring
  rw [e]
  exact h4.trans (sub_dvd_pow_sub_pow _ _ 12)

lemma constantCoeff_P (N k : ℕ) (hk : 0 < k) : constantCoeff (P N k) = 1 := by
  unfold P
  rw [map_prod]
  apply Finset.prod_eq_one
  intro m hm
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hkm : k * m ≠ 0 := Nat.mul_ne_zero hk.ne' (by omega)
  simp [hkm]

lemma map_P (N k : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) (P N k) = OMA.S_mo_432452.euler N k := by
  unfold P OMA.S_mo_432452.euler
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro m _
  rw [map_sub, map_one, map_pow, map_X]

lemma exists_inv (p : PowerSeries ℤ) (hp : constantCoeff p = 1) :
    ∃ q : PowerSeries ℤ, p * q = 1 ∧
      PowerSeries.map (Int.castRingHom ℚ) q = (PowerSeries.map (Int.castRingHom ℚ) p)⁻¹ := by
  have hu : IsUnit p := isUnit_iff_constantCoeff.mpr (by rw [hp]; exact isUnit_one)
  obtain ⟨q, hq⟩ := hu.exists_right_inv
  refine ⟨q, hq, ?_⟩
  have hc : constantCoeff (PowerSeries.map (Int.castRingHom ℚ) p) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hp]
    simp
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc, ← map_mul, mul_comm, hq, map_one]

lemma deriv_three_mul (y : PowerSeries ℤ) :
    derivative ℤ (3 * y) = 3 * derivative ℤ y := by
  have h3 : (3 : PowerSeries ℤ) = C (3 : ℤ) := (map_ofNat C 3).symm
  rw [h3, Derivation.leibniz, derivative_C]
  simp

lemma deriv_inv (p q : PowerSeries ℤ) (h : p * q = 1) :
    derivative ℤ q = -q ^ 2 * derivative ℤ p := by
  have h0 : derivative ℤ (p * q) = 0 := by rw [h, derivative_one]
  rw [Derivation.leibniz] at h0
  simp only [smul_eq_mul] at h0
  linear_combination q * h0 - (derivative ℤ q) * h

/-- The algebraic core. -/
lemma core (A24 ai b48 C24 ci : PowerSeries ℤ) (hA : A24 * ai = 1) (hC : C24 * ci = 1)
    (dA : (24 : PowerSeries ℤ) ∣ derivative ℤ A24)
    (dC : (96 : PowerSeries ℤ) ∣ derivative ℤ C24)
    (db : (96 : PowerSeries ℤ) ∣ derivative ℤ b48)
    (hbc : (4 : PowerSeries ℤ) ∣ b48 - C24) :
    (4 : PowerSeries ℤ) ∣ ai * (1 + 3 * (b48 * ci)) ∧
      (96 : PowerSeries ℤ) ∣ derivative ℤ (ai * (1 + 3 * (b48 * ci))) := by
  obtain ⟨v, hv⟩ := hbc
  obtain ⟨x, hx⟩ := dA
  obtain ⟨y, hy⟩ := dC
  obtain ⟨z, hz⟩ := db
  have hW : 1 + 3 * (b48 * ci) = 4 * (1 + 3 * v * ci) := by
    linear_combination (3 * ci) * hv + 3 * hC
  have hci := deriv_inv C24 ci hC
  have hai := deriv_inv A24 ai hA
  constructor
  · rw [hW]
    exact ⟨ai * (1 + 3 * v * ci), by ring⟩
  · have hD : derivative ℤ (ai * (1 + 3 * (b48 * ci))) =
        ai * (3 * (b48 * derivative ℤ ci + ci * derivative ℤ b48)) +
          (1 + 3 * (b48 * ci)) * derivative ℤ ai := by
      rw [Derivation.leibniz, map_add, derivative_one, deriv_three_mul, Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
    refine ⟨ai * 3 * (-b48 * ci ^ 2 * y + ci * z) - (1 + 3 * v * ci) * ai ^ 2 * x, ?_⟩
    rw [hD, hW, hci, hai, hx, hy, hz]
    ring

lemma dvd_deriv_pow (k : PowerSeries ℤ) (g : PowerSeries ℤ) (n : ℕ)
    (h : k ∣ derivative ℤ g) : (n : PowerSeries ℤ) * k ∣ derivative ℤ (g ^ n) := by
  obtain ⟨t, ht⟩ := h
  rw [derivative_pow, ht]
  exact ⟨g ^ (n - 1) * t, by ring⟩

lemma coeff_ofNat_mul (a : ℕ) [a.AtLeastTwo] (n : ℕ) (H : PowerSeries ℤ) :
    coeff n ((OfNat.ofNat a : PowerSeries ℤ) * H) = (OfNat.ofNat a : ℤ) * coeff n H := by
  have h : (OfNat.ofNat a : PowerSeries ℤ) = C (OfNat.ofNat a : ℤ) := (map_ofNat C a).symm
  rw [h, coeff_C_mul]

/-- The claim at every truncation level and every coefficient. -/
lemma general (N n : ℕ) :
    ∃ z : ℤ, coeff n (OMA.S_mo_432452.f N) = (z : ℚ) ∧ (48 : ℤ) ∣ (n : ℤ) * z := by
  have c1 : constantCoeff (P N 1 ^ 24) = 1 := by
    rw [map_pow, constantCoeff_P N 1 (by norm_num), one_pow]
  have c4 : constantCoeff (P N 4 ^ 24) = 1 := by
    rw [map_pow, constantCoeff_P N 4 (by norm_num), one_pow]
  obtain ⟨ai, hA, mA⟩ := exists_inv _ c1
  obtain ⟨ci, hC, mC⟩ := exists_inv _ c4
  have dA : (24 : PowerSeries ℤ) ∣ derivative ℤ (P N 1 ^ 24) := by
    have := dvd_deriv_pow 1 (P N 1) 24 (one_dvd _)
    have e : ((24 : ℕ) : PowerSeries ℤ) * 1 = 24 := by norm_num
    rwa [e] at this
  have dC : (96 : PowerSeries ℤ) ∣ derivative ℤ (P N 4 ^ 24) := by
    have := dvd_deriv_pow 4 (P N 4) 24 (four_dvd_deriv_P4 N)
    have e : ((24 : ℕ) : PowerSeries ℤ) * 4 = 96 := by norm_num
    rwa [e] at this
  have db : (96 : PowerSeries ℤ) ∣ derivative ℤ (P N 2 ^ 48) := by
    have := dvd_deriv_pow 2 (P N 2) 48 (two_dvd_deriv_P2 N)
    have e : ((48 : ℕ) : PowerSeries ℤ) * 2 = 96 := by norm_num
    rwa [e] at this
  obtain ⟨⟨H, hH⟩, ⟨K, hK⟩⟩ := core _ ai _ _ ci hA hC dA dC db (four_dvd_pow_sub N)
  set G : PowerSeries ℤ := ai * (1 + 3 * (P N 2 ^ 48 * ci)) with hG
  have hf : OMA.S_mo_432452.f N = C (1 / 2 : ℚ) * PowerSeries.map (Int.castRingHom ℚ) G := by
    have h32 : (C (3 / 2 : ℚ) : PowerSeries ℚ) = C (1 / 2 : ℚ) * 3 := by
      rw [show (3 / 2 : ℚ) = 1 / 2 * 3 by norm_num, map_mul, map_ofNat]
    unfold OMA.S_mo_432452.f
    rw [hG, map_mul, map_add, map_one, map_mul, map_mul, map_pow, map_ofNat, mA, mC, map_pow,
      map_pow, map_P, map_P, map_P, h32]
    ring
  have hcoeff : ∀ j, coeff j G = 4 * coeff j H := by
    intro j
    rw [hH, coeff_ofNat_mul]
  refine ⟨2 * coeff n H, ?_, ?_⟩
  · rw [hf, coeff_C_mul, coeff_map, hcoeff, eq_intCast]
    push_cast
    ring
  · rcases n with _ | m
    · simp
    · have h1 : coeff m (derivative ℤ G) = coeff (m + 1) G * (m + 1) := coeff_derivative G m
      rw [hK, coeff_ofNat_mul, hcoeff] at h1
      refine ⟨coeff m K, ?_⟩
      push_cast
      linarith

end OMA.P432452

theorem OMA.solution : type_of% @OMA.S_mo_432452.main := by
  intro n
  exact OMA.P432452.general n n
