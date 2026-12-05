import OMAStatements.S_oeis_a371673

/-!
The integral diagonal is built by one-coefficient corrections. Over `ZMod 2`,
the fibbinary indicator `B` satisfies `B = B^2 + X * B^4`. This gives the
series `1 + X * B^2` obeying the even coefficient and normalized odd derivative
constraints. A triangular comparison identifies the given series modulo two.
-/

open PowerSeries OMA.S_oeis_a371673

namespace CatalanDiagonal

private def NoAdjacentBits (n : ℕ) : Prop :=
  ∀ i : ℕ, ¬ (n.testBit i = true ∧ n.testBit (i + 1) = true)

private def exponent (k : ℕ) : ℕ := (k + 2) ^ 2

private def diagonal (k : ℕ) : ℤ := (catalan (k + 1) : ℤ) * ((k + 2 : ℕ) : ℤ) ^ (k + 2)

/-- The diagonal coefficient of a power is divisible by the exponent. -/
private theorem divides_coefficient (G : PowerSeries ℤ) (k : ℕ) :
    (exponent k : ℤ) ∣ coeff (k + 1) (G ^ exponent k) := by
  apply Int.dvd_of_dvd_mul_left_of_gcd_one (c := ((k + 1 : ℕ) : ℤ))
  · have h := congrArg (fun P : PowerSeries ℤ => coeff k P)
      (PowerSeries.derivative_pow G (exponent k))
    have hcast : (exponent k : PowerSeries ℤ) = C (exponent k : ℤ) := by
      simp
    change coeff k (PowerSeries.derivative ℤ (G ^ exponent k)) =
      coeff k ((exponent k : PowerSeries ℤ) * G ^ (exponent k - 1) *
        PowerSeries.derivative ℤ G) at h
    rw [coeff_derivative, hcast, mul_assoc, coeff_C_mul] at h
    refine ⟨coeff k (G ^ (exponent k - 1) * PowerSeries.derivative ℤ G), ?_⟩
    simpa [Nat.cast_add] using h
  · rw [Int.gcd_natCast_natCast]
    have h : (k + 2).Coprime (k + 1) := by
      change ((k + 1) + 1).Coprime (k + 1)
      simp
    exact h.pow_left 2

private theorem divides_diagonal (k : ℕ) : (exponent k : ℤ) ∣ diagonal k := by
  refine ⟨(catalan (k + 1) : ℤ) * ((k + 2 : ℕ) : ℤ) ^ k, ?_⟩
  unfold diagonal exponent
  push_cast
  rw [pow_add]
  ring

/-- Factor the effect of adding a series with zero constant coefficient. -/
private theorem power_perturbation (G Y : PowerSeries ℤ)
    (hG : constantCoeff G = 1) (hY : constantCoeff Y = 0) (e : ℕ) :
    ∃ H : PowerSeries ℤ, (G + Y) ^ e = G ^ e + Y * H ∧ constantCoeff H = (e : ℤ) := by
  induction e with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ e ih =>
    obtain ⟨H, h, hc⟩ := ih
    refine ⟨G ^ e + H * (G + Y), ?_, ?_⟩
    · rw [_root_.pow_succ (G + Y), h, _root_.pow_succ G]
      ring
    · simp [hG, hY, hc, add_comm]

/-- Changing coefficient d by c changes coefficient d of the e-th power by ec. -/
private theorem update_coefficient (G : PowerSeries ℤ) (hG : constantCoeff G = 1)
    (d e : ℕ) (hd : 0 < d) (c : ℤ) :
    coeff d ((G + C c * X ^ d) ^ e) = coeff d (G ^ e) + (e : ℤ) * c := by
  have hY : constantCoeff (C c * (X : PowerSeries ℤ) ^ d) = 0 := by
    simp [Nat.ne_of_gt hd]
  obtain ⟨H, h, hc⟩ := power_perturbation G (C c * X ^ d) hG hY e
  rw [h, map_add, show C c * (X : PowerSeries ℤ) ^ d * H = (C c * H) * X ^ d by ring,
    coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_C_mul, coeff_zero_eq_constantCoeff,
    hc, mul_comm c]

private theorem coefficient_congr {R : Type*} [CommRing R] (G H : PowerSeries R) (d e : ℕ)
    (h : ∀ i ≤ d, coeff i G = coeff i H) :
    coeff d (G ^ e) = coeff d (H ^ e) := by
  have ht : trunc (d + 1) G = trunc (d + 1) H := by
    ext i
    by_cases hi : i < d + 1
    · simp [coeff_trunc, hi, h i (by omega)]
    · simp [coeff_trunc, hi]
  have hp : trunc (d + 1) (G ^ e) = trunc (d + 1) (H ^ e) := by
    rw [← trunc_trunc_pow G, ← trunc_trunc_pow H, ht]
  simpa [coeff_trunc] using congrArg (fun P : Polynomial R => P.coeff d) hp

private theorem integral_correction (G : PowerSeries ℤ) (k : ℕ) :
    (exponent k : ℤ) ∣ diagonal k - coeff (k + 1) (G ^ exponent k) :=
  dvd_sub (divides_diagonal k) (divides_coefficient G k)

private noncomputable def correction (G : PowerSeries ℤ) (k : ℕ) : ℤ :=
  (integral_correction G k).choose

private theorem correction_spec (G : PowerSeries ℤ) (k : ℕ) :
    diagonal k - coeff (k + 1) (G ^ exponent k) = (exponent k : ℤ) * correction G k :=
  (integral_correction G k).choose_spec

/-- The partial series with its integrally determined prefix. -/
private noncomputable def partialSeries : ℕ → PowerSeries ℤ
  | 0 => 1
  | k + 1 => partialSeries k + C (correction (partialSeries k) k) * X ^ (k + 1)

private theorem prefix_stable (i t : ℕ) (hi : i ≤ t) :
    coeff i (partialSeries t) = coeff i (partialSeries i) := by
  induction t with
  | zero =>
    have h : i = 0 := by omega
    subst i
    rfl
  | succ t ih =>
    by_cases h : i = t + 1
    · subst i
      rfl
    · rw [partialSeries, map_add, coeff_mul_X_pow', if_neg (by omega), add_zero]
      exact ih (by omega)

private theorem partial_constant (k : ℕ) : constantCoeff (partialSeries k) = 1 := by
  simpa [coeff_zero_eq_constantCoeff, partialSeries] using prefix_stable 0 k (Nat.zero_le k)

private theorem partial_diagonal (k : ℕ) :
    coeff (k + 1) (partialSeries (k + 1) ^ exponent k) = diagonal k := by
  rw [partialSeries, update_coefficient _ (partial_constant k) _ _ (by omega),
    ← correction_spec]
  ring

private noncomputable def finalSeries : PowerSeries ℤ :=
  PowerSeries.mk fun i => coeff i (partialSeries i)

private def IsIntGF (A : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → coeff (n - 1) (A ^ (n ^ 2)) = (catalan (n - 1) : ℤ) * (n : ℤ) ^ n

private theorem exists_series : ∃ A : PowerSeries ℤ, IsIntGF A := by
  refine ⟨finalSeries, ?_⟩
  intro n hn
  by_cases h : n = 1
  · subst n
    simp [finalSeries, partialSeries]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    change coeff (k + 1) (finalSeries ^ exponent k) = diagonal k
    rw [coefficient_congr finalSeries (partialSeries (k + 1)) (k + 1) (exponent k)
      (fun i hi => by simpa [finalSeries] using (prefix_stable i (k + 1) hi).symm)]
    exact partial_diagonal k

private abbrev K := ZMod 2

private theorem field_square (x : K) : x ^ 2 = x := by
  fin_cases x
  · change (0 : K) ^ 2 = 0
    decide
  · change (1 : K) ^ 2 = 1
    decide

private theorem expand_two_power (G : PowerSeries K) (s : ℕ) :
    G ^ (2 ^ s) = expand (2 ^ s) (by positivity) G := by
  have hf : iterateFrobenius K 2 s = RingHom.id K := by
    ext x
    rw [iterateFrobenius_def]
    induction s with
    | zero => simp
    | succ s ih => rw [_root_.pow_succ 2 s, pow_mul, ih, field_square]
  have h := MvPowerSeries.map_iterateFrobenius_expand
    (R := K) (σ := Unit) 2 (by decide : (2 : ℕ) ≠ 0) G s
  simpa [hf, PowerSeries.expand] using h.symm

private theorem coefficient_two_power (G : PowerSeries K) (s i : ℕ) :
    coeff i (G ^ (2 ^ s)) = if 2 ^ s ∣ i then coeff (i / 2 ^ s) G else 0 := by
  rw [expand_two_power, coeff_expand]

private theorem fibbinary_bit (b : Bool) (m : ℕ) :
    NoAdjacentBits (Nat.bit b m) ↔ (¬ (b = true ∧ m.testBit 0 = true)) ∧ NoAdjacentBits m := by
  constructor
  · intro h
    exact ⟨by simpa [Nat.testBit_bit_zero, Nat.testBit_bit_succ] using h 0, fun i => by
      simpa [Nat.testBit_bit_succ] using h (i + 1)⟩
  · rintro ⟨h0, hm⟩ i
    cases i with
    | zero => simpa [Nat.testBit_bit_zero, Nat.testBit_bit_succ] using h0
    | succ i => simpa [Nat.testBit_bit_succ] using hm i

private theorem fibbinary_even (m : ℕ) : NoAdjacentBits (2 * m) ↔ NoAdjacentBits m := by
  simpa [Nat.bit_false] using fibbinary_bit false m

private theorem fibbinary_one (m : ℕ) : NoAdjacentBits (4 * m + 1) ↔ NoAdjacentBits m := by
  have h : 4 * m + 1 = Nat.bit true (Nat.bit false m) := by simp; omega
  rw [h, fibbinary_bit, fibbinary_bit, Nat.testBit_bit_zero]
  simp

private theorem fibbinary_three (m : ℕ) : ¬ NoAdjacentBits (4 * m + 3) := by
  have h : 4 * m + 3 = Nat.bit true (Nat.bit true m) := by simp; omega
  rw [h, fibbinary_bit, Nat.testBit_bit_zero]
  simp

private noncomputable def B : PowerSeries K := by
  classical
  exact PowerSeries.mk fun m => if NoAdjacentBits m then 1 else 0

open Classical in
private theorem coeff_B (m : ℕ) : coeff m B = if NoAdjacentBits m then 1 else 0 := by
  classical
  simp [B]

private theorem B_constant : constantCoeff B = 1 := by
  classical
  rw [← coeff_zero_eq_constantCoeff, coeff_B, if_pos]
  simp [NoAdjacentBits]

private theorem coeff_sq (G : PowerSeries K) (i : ℕ) :
    coeff i (G ^ 2) = if 2 ∣ i then coeff (i / 2) G else 0 := by
  simpa using coefficient_two_power G 1 i

private theorem coeff_four (G : PowerSeries K) (i : ℕ) :
    coeff i (G ^ 4) = if 4 ∣ i then coeff (i / 4) G else 0 := by
  simpa using coefficient_two_power G 2 i

private theorem quad_identity : B = B ^ 2 + X * B ^ 4 := by
  classical
  ext i
  rw [map_add, coeff_sq]
  by_cases h0 : i = 0
  · subst i
    simp [coeff_zero_eq_constantCoeff, B_constant]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [coeff_succ_X_mul, coeff_four]
    by_cases heven : 2 ∣ j + 1
    · have h4 : ¬ 4 ∣ j := by omega
      rw [if_pos heven, if_neg h4, add_zero]
      have h : j + 1 = 2 * ((j + 1) / 2) := by omega
      rw [coeff_B, coeff_B, ← fibbinary_even ((j + 1) / 2), ← h]
    · rw [if_neg heven, zero_add]
      by_cases h4 : 4 ∣ j
      · rw [if_pos h4]
        have h : j + 1 = 4 * (j / 4) + 1 := by omega
        rw [coeff_B, coeff_B, ← fibbinary_one (j / 4), ← h]
      · rw [if_neg h4, coeff_B, if_neg]
        have h : j + 1 = 4 * (j / 4) + 3 := by omega
        rw [h]
        exact fibbinary_three _

private noncomputable def F : PowerSeries K := 1 + X * B ^ 2

private theorem inverse_identity : F * B = 1 := by
  have hB : B ≠ 0 := by
    intro h
    simpa [h] using B_constant
  apply mul_right_cancel₀ hB
  calc
    (F * B) * B = B ^ 2 + X * B ^ 4 := by unfold F; ring
    _ = 1 * B := by rw [← quad_identity, one_mul]

private theorem F_constant : constantCoeff F = 1 := by
  simp [F]

private theorem coeff_F_even {d : ℕ} (hd : 0 < d) (he : 2 ∣ d) : coeff d F = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  have hj : ¬ 2 ∣ j := by omega
  simp [F, coeff_succ_X_mul, coeff_sq, hj]

private theorem coeff_F_odd (m : ℕ) : coeff (2 * m + 1) F = coeff m B := by
  simp [F, coeff_succ_X_mul, coeff_sq]

private theorem F_derivative : PowerSeries.derivative K F = B ^ 2 := by
  have htwo : ((2 : ℕ) : K) = 0 := by decide
  have ht : ((2 : ℕ) : PowerSeries K) = 0 := by
    simpa only [map_natCast, map_zero] using
      congrArg (fun z : K => (C z : PowerSeries K)) htwo
  rw [F, map_add, derivative_one, zero_add, Derivation.leibniz, derivative_X,
    derivative_pow, ht]
  simp

/-- The even diagonal cannot meet a nonconstant Frobenius term at full degree. -/
private theorem F_even_diagonal {d t : ℕ} (hd : 0 < d) (he : 2 ∣ d) (ht : 2 ∣ t) :
    coeff d (F ^ (1 + d * t)) = 0 := by
  obtain ⟨s, u, hu, hdu⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  obtain ⟨v, rfl⟩ := ht
  have hn : ¬ 2 ^ (s + 1) ∣ d := by
    rw [hdu, _root_.pow_succ, mul_dvd_mul_iff_left (by positivity : (2 : ℕ) ^ s ≠ 0)]
    exact fun h => (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr h)
  have hh : d * (2 * v) = (u * v) * 2 ^ (s + 1) := by
    rw [hdu, _root_.pow_succ]
    ring
  rw [pow_add, _root_.pow_one, hh, pow_mul, coeff_mul]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
  have hs : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [coefficient_two_power]
  by_cases h : 2 ^ (s + 1) ∣ b
  · have ha : 0 < a := by
      by_contra! ha
      have : b = d := by omega
      exact hn (this ▸ h)
    have hb : 2 ∣ b := dvd_trans (by rw [pow_succ']; exact dvd_mul_right _ _) h
    rw [coeff_F_even ha (by omega), zero_mul]
  · rw [if_neg h, mul_zero]

private theorem normalized_diagonal (A : PowerSeries ℤ) (hA : IsIntGF A) (d : ℕ) :
    coeff d (A ^ ((d + 2) ^ 2 - 1) * PowerSeries.derivative ℤ A) =
      ((d + 1 : ℕ) : ℤ) * (catalan (d + 1) : ℤ) * ((d + 2 : ℕ) : ℤ) ^ d := by
  let n := d + 2
  let e := n ^ 2
  have hcast : (e : PowerSeries ℤ) = C (e : ℤ) := by simp
  have h := congrArg (fun P : PowerSeries ℤ => coeff d P) (derivative_pow A e)
  change coeff d (PowerSeries.derivative ℤ (A ^ e)) =
    coeff d ((e : PowerSeries ℤ) * A ^ (e - 1) * PowerSeries.derivative ℤ A) at h
  rw [coeff_derivative, hcast, mul_assoc, coeff_C_mul] at h
  have hdiag := hA n (by dsimp [n]; omega)
  change coeff (d + 1) (A ^ e) = (catalan (d + 1) : ℤ) * (n : ℤ) ^ n at hdiag
  rw [hdiag, show n = d + 2 by rfl, pow_add] at h
  have he : (e : ℤ) ≠ 0 := by dsimp [e, n]; positivity
  have hh : (e : ℤ) *
      (coeff d (A ^ (e - 1) * PowerSeries.derivative ℤ A) -
        ((d + 1 : ℕ) : ℤ) * (catalan (d + 1) : ℤ) * ((d + 2 : ℕ) : ℤ) ^ d) = 0 := by
    push_cast at h ⊢
    dsimp [e, n] at h ⊢
    linear_combination -h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left he)

private abbrev reduceInt : ℤ →+* K := Int.castRingHom K

private noncomputable def reduced (A : PowerSeries ℤ) : PowerSeries K := PowerSeries.map reduceInt A

private theorem reduced_derivative (A : PowerSeries ℤ) :
    reduced (PowerSeries.derivative ℤ A) = PowerSeries.derivative K (reduced A) := by
  ext i
  simp [reduced, coeff_map, coeff_derivative]

private theorem reduced_constant (A : PowerSeries ℤ) (hA : IsIntGF A) :
    constantCoeff (reduced A) = 1 := by
  have h := hA 1 (by decide)
  have ha : coeff 0 A = 1 := by simpa using h
  rw [← coeff_zero_eq_constantCoeff, reduced, coeff_map, ha, map_one]

private theorem catalan_even_cast {k : ℕ} (hk : 0 < k) (he : 2 ∣ k) :
    (catalan k : K) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let P : PowerSeries K := PowerSeries.mk fun i => (catalan i : K)
  have h : (catalan (j + 1) : K) = coeff j (P ^ 2) := by
    rw [catalan_succ', Nat.cast_sum, pow_two, coeff_mul]
    simp only [P, coeff_mk, Nat.cast_mul]
  rw [h, coeff_sq, if_neg (by omega)]

private theorem reduced_even_diagonal (A : PowerSeries ℤ) (hA : IsIntGF A)
    {k : ℕ} (hk : 0 < k) (he : 2 ∣ k) :
    coeff k (reduced A ^ ((k + 1) ^ 2)) = 0 := by
  have h := hA (k + 1) (by omega)
  change coeff k (A ^ ((k + 1) ^ 2)) =
    (catalan k : ℤ) * ((k + 1 : ℕ) : ℤ) ^ (k + 1) at h
  rw [reduced, ← map_pow, coeff_map, h, map_mul, map_natCast, catalan_even_cast hk he, zero_mul]

private theorem reduced_normalized (A : PowerSeries ℤ) (hA : IsIntGF A) (d : ℕ)
    (he : 2 ∣ d) :
    coeff d (reduced A ^ ((d + 2) ^ 2 - 1) * PowerSeries.derivative K (reduced A)) =
      if d = 0 then 1 else 0 := by
  rw [← reduced_derivative]
  change coeff d (PowerSeries.map reduceInt A ^ ((d + 2) ^ 2 - 1) *
      PowerSeries.map reduceInt (PowerSeries.derivative ℤ A)) = _
  rw [← map_pow, ← map_mul, coeff_map, normalized_diagonal A hA d]
  simp only [map_mul, map_pow, map_natCast]
  split_ifs with h
  · subst d
    simp
  · have hd : ((d + 2 : ℕ) : K) = 0 :=
      ZMod.natCast_eq_zero_iff_even.mpr (even_iff_two_dvd.mpr (by omega))
    rw [hd, zero_pow h, mul_zero]

private theorem F_power_candidate {k : ℕ} (hk : 0 < k) (he : 2 ∣ k) :
    coeff k (F ^ ((k + 1) ^ 2)) = 0 := by
  rw [show (k + 1) ^ 2 = 1 + k * (k + 2) by ring]
  exact F_even_diagonal hk he (by omega)

private theorem F_normalized_candidate (d : ℕ) (he : 2 ∣ d) :
    coeff d (F ^ ((d + 2) ^ 2 - 1) * PowerSeries.derivative K F) =
      if d = 0 then 1 else 0 := by
  have hexp : (d + 2) ^ 2 - 1 = (1 + d * (d + 4)) + 2 := by
    have h : (d + 2) ^ 2 = d * (d + 4) + 4 := by ring
    omega
  rw [F_derivative, hexp, pow_add, mul_assoc, ← mul_pow, inverse_identity, one_pow, mul_one]
  split_ifs with h
  · subst d
    simp [coeff_zero_eq_constantCoeff, F_constant]
  · exact F_even_diagonal (by omega) he (by omega)

private theorem lowest_coefficient {R : Type*} [CommRing R] (G H : PowerSeries R) (n : ℕ)
    (h : ∀ j < n, coeff j G = 0) :
    coeff n (G * H) = coeff n G * coeff 0 H := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · intro ⟨i, j⟩ hm hne
    have hij : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
    have hi : i < n := by
      by_contra! hn
      have heq : (i, j) = (n, 0) := Prod.ext (by omega) (by omega)
      exact hne heq
    rw [h i hi, zero_mul]
  · intro hn
    exact False.elim (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)))

private theorem power_difference {R : Type*} [CommRing R] (G H : PowerSeries R) (d e : ℕ)
    (hg : constantCoeff G = 1) (hh : constantCoeff H = 1)
    (h : ∀ i < d, coeff i G = coeff i H) :
    coeff d (G ^ e - H ^ e) = (e : R) * coeff d (G - H) := by
  have hlow : ∀ i < d, coeff i (G - H) = 0 := by
    intro i hi
    rw [map_sub, h i hi, sub_self]
  induction e with
  | zero => simp
  | succ e ih =>
    have hp : ∀ i < d, coeff i (G ^ e - H ^ e) = 0 := by
      intro i hi
      rw [map_sub, coefficient_congr G H i e (fun j hj => h j (by omega)), sub_self]
    rw [show G ^ (e + 1) - H ^ (e + 1) =
      (G ^ e - H ^ e) * G + (G - H) * H ^ e by
        rw [_root_.pow_succ G, _root_.pow_succ H]
        ring,
      map_add, lowest_coefficient _ _ _ hp, lowest_coefficient _ _ _ hlow,
      ih, coeff_zero_eq_constantCoeff, hg, map_pow, hh, one_pow, mul_one, mul_one]
    push_cast
    ring

private theorem derivative_difference (G H : PowerSeries K) (d e : ℕ)
    (hh : constantCoeff H = 1) (h : ∀ i < d + 1, coeff i G = coeff i H) :
    coeff d (G ^ e * PowerSeries.derivative K G - H ^ e * PowerSeries.derivative K H) =
      coeff (d + 1) (G - H) * ((d + 1 : ℕ) : K) := by
  have hpow : ∀ i ≤ d, coeff i (G ^ e - H ^ e) = 0 := by
    intro i hi
    rw [map_sub, coefficient_congr G H i e (fun j hj => h j (by omega)), sub_self]
  have hder : ∀ i < d, coeff i (PowerSeries.derivative K G - PowerSeries.derivative K H) = 0 := by
    intro i hi
    rw [map_sub, coeff_derivative, coeff_derivative, h (i + 1) (by omega), sub_self]
  rw [show G ^ e * PowerSeries.derivative K G - H ^ e * PowerSeries.derivative K H =
    (G ^ e - H ^ e) * PowerSeries.derivative K G +
      (PowerSeries.derivative K G - PowerSeries.derivative K H) * H ^ e by ring,
    map_add, lowest_coefficient _ _ _ (fun i hi => hpow i hi.le), hpow d le_rfl,
    zero_mul, zero_add, lowest_coefficient _ _ _ hder, coeff_zero_eq_constantCoeff,
    map_pow, hh, one_pow, mul_one, map_sub, coeff_derivative, coeff_derivative, map_sub, sub_mul]
  push_cast
  rfl

private theorem reduced_eq_pattern (A : PowerSeries ℤ) (hA : IsIntGF A) (k : ℕ) :
    coeff k (reduced A) = coeff k F := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · subst k
      simp [coeff_zero_eq_constantCoeff, reduced_constant A hA, F_constant]
    · by_cases he : 2 ∣ k
      · have h := power_difference (reduced A) F k ((k + 1) ^ 2)
          (reduced_constant A hA) F_constant ih
        have hx : (((k + 1) ^ 2 : ℕ) : K) = 1 := by
          apply ZMod.natCast_eq_one_iff_odd.mpr
          have ho : Odd (k + 1) := by rw [Nat.odd_iff]; omega
          exact ho.pow
        apply sub_eq_zero.mp
        simpa [map_sub, reduced_even_diagonal A hA (Nat.pos_of_ne_zero hz) he,
          F_power_candidate (Nat.pos_of_ne_zero hz) he, hx] using h.symm
      · obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
        have h := derivative_difference (reduced A) F d ((d + 2) ^ 2 - 1) F_constant ih
        have hcast : ((d + 1 : ℕ) : K) = 1 := by
          apply ZMod.natCast_eq_one_iff_odd.mpr
          rw [Nat.odd_iff]
          omega
        apply sub_eq_zero.mp
        simpa [map_sub, reduced_normalized A hA d (by omega), F_normalized_candidate d (by omega),
          hcast] using h.symm

private theorem parity_int (A : PowerSeries ℤ) (hA : IsIntGF A) (k : ℕ) (hk : 0 < k) :
    Odd (coeff k A) ↔ ∃ m : ℕ, NoAdjacentBits m ∧ k = 2 * m + 1 := by
  classical
  rw [← ZMod.intCast_eq_one_iff_odd]
  change reduceInt (coeff k A) = 1 ↔ _
  rw [← coeff_map, ← show reduced A = PowerSeries.map reduceInt A by rfl, reduced_eq_pattern A hA]
  by_cases he : 2 ∣ k
  · have hn : ¬ ∃ m : ℕ, NoAdjacentBits m ∧ k = 2 * m + 1 := by
      rintro ⟨m, _, h⟩
      omega
    simp [coeff_F_even hk he, hn]
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have h : (∃ j : ℕ, NoAdjacentBits j ∧ 2 * m + 1 = 2 * j + 1) ↔ NoAdjacentBits m := by
      constructor
      · rintro ⟨j, hj, he⟩
        have : j = m := by omega
        simpa [this] using hj
      · exact fun hm => ⟨m, hm, rfl⟩
    rw [h, coeff_F_odd, coeff_B]
    split_ifs <;> simp_all

private theorem rational_diagonal (Z : PowerSeries ℤ) (hZ : IsIntGF Z) :
    IsGF (PowerSeries.map (Int.castRingHom ℚ) Z) := by
  intro n hn
  rw [← map_pow, coeff_map, hZ n hn, map_mul, map_pow, map_natCast, map_natCast]

private theorem rational_unique (G H : PowerSeries ℚ) (hg : IsGF G) (hh : IsGF H) :
    G = H := by
  have g0 : constantCoeff G = 1 := by
    have h := hg 1 (by decide)
    simpa [coeff_zero_eq_constantCoeff] using h
  have h0 : constantCoeff H = 1 := by
    have h := hh 1 (by decide)
    simpa [coeff_zero_eq_constantCoeff] using h
  ext d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have gd := hg (d + 1) (by omega)
    have hd := hh (d + 1) (by omega)
    have hp : coeff d (G ^ ((d + 1) ^ 2)) = coeff d (H ^ ((d + 1) ^ 2)) := gd.trans hd.symm
    have he : (((d + 1) ^ 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have h := power_difference G H d ((d + 1) ^ 2) g0 h0 ih
    rw [map_sub, hp, sub_self, eq_comm, mul_eq_zero, map_sub, sub_eq_zero] at h
    exact h.resolve_left he

private theorem fibbinary_equiv (n : ℕ) : NoAdjacentBits n ↔ Fibbinary n := by
  have bits (i : ℕ) :
      (n &&& (n / 2)).testBit i = (n.testBit i && n.testBit (i + 1)) := by
    have hshift : n >>> 1 = n / 2 := by simpa using Nat.shiftRight_eq_div_pow n 1
    rw [Nat.testBit_and, ← hshift, Nat.testBit_shiftRight, Nat.add_comm]
  constructor
  · intro h
    apply Nat.zero_of_testBit_eq_false
    intro i
    rw [bits]
    cases hb : n.testBit i <;> cases hc : n.testBit (i + 1)
    · rfl
    · rfl
    · rfl
    · exact False.elim (h i ⟨hb, hc⟩)
  · rintro h i ⟨ha, hb⟩
    change n &&& (n / 2) = 0 at h
    have hf := congrArg (fun k : ℕ => k.testBit i) h
    rw [bits, ha, hb] at hf
    simp at hf

theorem parity_rat (A : PowerSeries ℚ) (hA : IsGF A) (n : ℕ) (hn : 0 < n) :
    (∃ z : ℤ, coeff n A = 2 * (z : ℚ) + 1) ↔ ∃ k : ℕ, Fibbinary k ∧ n = 2 * k + 1 := by
  obtain ⟨Z, hZ⟩ := exists_series
  have hEq := rational_unique (PowerSeries.map (Int.castRingHom ℚ) Z) A
    (rational_diagonal Z hZ) hA
  rw [← hEq, coeff_map]
  have hOdd : (∃ z : ℤ, ((coeff n Z : ℤ) : ℚ) = 2 * (z : ℚ) + 1) ↔ Odd (coeff n Z) := by
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, by exact_mod_cast hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by exact_mod_cast hz⟩
  simpa [hOdd, ← fibbinary_equiv] using parity_int Z hZ n hn

end CatalanDiagonal

theorem OMA.solution : type_of% @OMA.S_oeis_a371673.main :=
  CatalanDiagonal.parity_rat
