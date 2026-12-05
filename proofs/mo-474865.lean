import OMAStatements.S_mo_474865

open Finset PowerSeries

namespace OMA.Mo474865Proof

open private signedStirling satisfiesRecurrence partialSumEGF exponent from OMAStatements.S_mo_474865

private def stirlingTransform {R : Type*} [CommSemiring R] (s : ℕ → ℕ → ℕ)
    (c : R) (f : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range (n + 1), (s n i : R) * c ^ (n - i) * f i

private theorem stirlingTransform_succ {R : Type*} [CommSemiring R] (s : ℕ → ℕ → ℕ)
    (c : R) (f : ℕ → R) (n : ℕ) (weight : ℕ → ℕ)
    (hzero : s (n + 1) 0 = 0) (hweight : weight 0 * s n 0 = 0)
    (hout : s n (n + 1) = 0)
    (hrec : ∀ i, s (n + 1) (i + 1) = weight (i + 1) * s n (i + 1) + s n i) :
    stirlingTransform s c f (n + 1) =
      stirlingTransform s c (fun i => f (i + 1) + c * (weight i : R) * f i) n := by
  let lower (i : ℕ) := ((weight i * s n i : ℕ) : R) * c ^ (n + 1 - i) * f i
  have hshift : ∑ i ∈ range (n + 1), lower (i + 1) = ∑ i ∈ range (n + 1), lower i := by
    calc
      _ = ∑ i ∈ range (n + 2), lower i := by
        rw [sum_range_succ' lower (n + 1),
          show lower 0 = 0 by simp only [lower, hweight, Nat.cast_zero, zero_mul], add_zero]
      _ = _ := by
        rw [sum_range_succ lower (n + 1), show lower (n + 1) = 0 by simp [lower, hout], add_zero]
  calc
    stirlingTransform s c f (n + 1) =
        ∑ i ∈ range (n + 1), (lower (i + 1) + (s n i : R) * c ^ (n - i) * f (i + 1)) := by
      unfold stirlingTransform
      rw [sum_range_succ']
      simp only [hzero, Nat.cast_zero, zero_mul, add_zero]
      apply sum_congr rfl
      intro i _
      simp only [lower, hrec, Nat.cast_add, Nat.cast_mul, Nat.add_sub_add_right]
      ring
    _ = _ := by
      rw [sum_add_distrib, hshift, ← sum_add_distrib]
      unfold stirlingTransform
      apply sum_congr rfl
      intro i hi
      have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      simp only [lower, Nat.cast_mul, Nat.sub_add_comm h, pow_succ]
      ring

private theorem firstTransform_succ {R : Type*} [CommSemiring R] (c : R)
    (f : ℕ → R) (n : ℕ) :
    stirlingTransform Nat.stirlingFirst c f (n + 1) =
      stirlingTransform Nat.stirlingFirst c (fun i => f (i + 1) + c * (n : R) * f i) n := by
  apply stirlingTransform_succ _ _ _ _ (fun _ => n)
  · exact Nat.stirlingFirst_succ_zero _
  · cases n <;> simp
  · exact Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self _)
  · exact Nat.stirlingFirst_succ_succ _

private theorem secondTransform_succ {R : Type*} [CommSemiring R] (c : R)
    (f : ℕ → R) (n : ℕ) :
    stirlingTransform Nat.stirlingSecond c f (n + 1) =
      stirlingTransform Nat.stirlingSecond c (fun i => f (i + 1) + c * (i : R) * f i) n := by
  apply stirlingTransform_succ _ _ _ _ id
  · exact Nat.stirlingSecond_succ_zero _
  · simp
  · exact Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self _)
  · exact Nat.stirlingSecond_succ_succ _

private theorem stirlingTransform_add {R : Type*} [CommSemiring R] (s : ℕ → ℕ → ℕ)
    (c : R) (f g : ℕ → R) (n : ℕ) :
    stirlingTransform s c (fun i => f i + g i) n =
      stirlingTransform s c f n + stirlingTransform s c g n := by
  simp only [stirlingTransform, mul_add, sum_add_distrib]

private theorem stirlingTransform_mul {R : Type*} [CommSemiring R] (s : ℕ → ℕ → ℕ)
    (c a : R) (f : ℕ → R) (n : ℕ) :
    stirlingTransform s c (fun i => a * f i) n = a * stirlingTransform s c f n := by
  simp only [stirlingTransform, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- The value at one of the rising factorial with step q. -/
private def rising (q : ℤ) (j : ℕ) : ℤ :=
  ∏ i ∈ range j, (1 + q * (i : ℤ))

private theorem rising_succ (q : ℤ) (j : ℕ) :
    rising q (j + 1) = (1 + q * (j : ℤ)) * rising q j := by
  simp [rising, prod_range_succ, mul_comm]

/-- In the rising factorial basis, appending a binary zero multiplies by the variable,
and appending a binary one acts by multiplication by the basis index. -/
private def binaryMoment (q : ℤ) : ℕ → ℕ → ℤ :=
  Nat.binaryRec (motive := fun _ => ℕ → ℤ) (rising q) fun bit _ f j =>
    if bit then (j : ℤ) * f j else f (j + 1) - q * j * f j

private theorem binaryMoment_zero (q : ℤ) (j : ℕ) : binaryMoment q 0 j = rising q j := rfl

private theorem binaryMoment_bit (q : ℤ) (bit : Bool) (x : ℕ) :
    binaryMoment q (Nat.bit bit x) =
      fun (j : ℕ) => if bit then (j : ℤ) * binaryMoment q x j
        else binaryMoment q x (j + 1) - q * j * binaryMoment q x j := by
  unfold binaryMoment
  apply Nat.binaryRec_eq bit x
  left
  funext j
  simp only [Bool.false_eq_true, if_false, rising_succ]
  ring

private theorem binaryMoment_even (q : ℤ) (x j : ℕ) :
    binaryMoment q (2 * x) j = binaryMoment q x (j + 1) - q * j * binaryMoment q x j := by
  simpa only [Nat.bit_false, Bool.false_eq_true, if_false] using
    congrFun (binaryMoment_bit q false x) j

private theorem binaryMoment_odd (q : ℤ) (x j : ℕ) :
    binaryMoment q (2 * x + 1) j = (j : ℤ) * binaryMoment q x j := by
  simpa only [Nat.bit_true, if_true] using congrFun (binaryMoment_bit q true x) j

private theorem binaryMoment_trailingOnes (q : ℤ) (n k j : ℕ) :
    binaryMoment q (2 ^ n * (2 * k + 1) - 1) j = (j : ℤ) ^ n * binaryMoment q (2 * k) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 0 < 2 ^ n * (2 * k + 1) := by positivity
    rw [pow_succ' (2 : ℕ), mul_assoc,
      show 2 * (2 ^ n * (2 * k + 1)) - 1 = 2 * (2 ^ n * (2 * k + 1) - 1) + 1 by omega,
      binaryMoment_odd, ih, pow_succ' (j : ℤ), mul_assoc]

private def monomialMoment (q : ℤ) (x m : ℕ) : ℤ := binaryMoment q (2 ^ m * x) 0

private def candidate (q : ℤ) (x : ℕ) : ℤ := binaryMoment q x 1

private theorem monomialMoment_succ (q : ℤ) (x m : ℕ) :
    monomialMoment q x (m + 1) = candidate q (2 ^ m * x) := by
  simp [monomialMoment, candidate, pow_succ' (2 : ℕ), mul_assoc, binaryMoment_even]

private theorem monomialMoment_even (q : ℤ) (x m : ℕ) :
    monomialMoment q (2 * x) m = monomialMoment q x (m + 1) := by
  simp [monomialMoment, pow_succ, mul_assoc]

private theorem monomialMoment_second (q : ℤ) (x m : ℕ) :
    monomialMoment q x m =
      stirlingTransform Nat.stirlingSecond (-q) (binaryMoment q x) m := by
  induction m generalizing x with
  | zero => simp [monomialMoment, stirlingTransform]
  | succ m ih =>
    rw [← monomialMoment_even, ih, secondTransform_succ]
    unfold stirlingTransform
    exact sum_congr rfl fun j _ => by rw [binaryMoment_even]; ring

private theorem binaryMoment_first (q : ℤ) (x j : ℕ) :
    binaryMoment q x j =
      stirlingTransform Nat.stirlingFirst q (monomialMoment q x) j := by
  induction j generalizing x with
  | zero => simp [monomialMoment, stirlingTransform]
  | succ j ih =>
    calc
      binaryMoment q x (j + 1) = binaryMoment q (2 * x) j + q * j * binaryMoment q x j := by
        rw [binaryMoment_even]
        ring
      _ = _ := by
        rw [ih (2 * x), ih x, firstTransform_succ, stirlingTransform_add, stirlingTransform_mul]
        simp only [stirlingTransform, monomialMoment_even]

private theorem sum_range_eq_sum_Icc_of_zero {R : Type*} [AddCommMonoid R]
    (f : ℕ → R) (n : ℕ) (h : f 0 = 0) :
    ∑ i ∈ range (n + 1), f i = ∑ i ∈ Icc 1 n, f i := by
  symm
  apply sum_subset
  · intro i hi
    simp only [mem_Icc, mem_range] at *
    omega
  · intro i hi hnot
    simp only [mem_Icc, mem_range] at *
    have : i = 0 := by omega
    rwa [this]

private theorem candidate_satisfies (q : ℕ) : satisfiesRecurrence q (candidate q) := by
  constructor
  · simp [candidate, binaryMoment_zero, rising]
  intro m n k
  let Q : ℤ := q
  let x := 2 ^ n * (2 * k + 1) - 1
  let B (i : ℕ) := candidate Q (2 ^ i * k)
  let term (j i : ℕ) := B i * (-Q) ^ (m + 1 - i) *
    ((j : ℤ) ^ n * signedStirling j i * (Nat.stirlingSecond (m + 1) j : ℤ))
  have hmom (j : ℕ) (hj : 1 ≤ j) :
      binaryMoment Q (2 * k) j =
        ∑ i ∈ Icc 1 j, (Nat.stirlingFirst j i : ℤ) * Q ^ (j - i) * B i := by
    rw [binaryMoment_first, stirlingTransform, sum_range_eq_sum_Icc_of_zero]
    · refine sum_congr rfl fun i _ => ?_
      rw [monomialMoment_even, monomialMoment_succ]
    · cases j with
      | zero => omega
      | succ j => simp
  change candidate Q (2 ^ m * x) = _
  calc
    candidate Q (2 ^ m * x) =
        ∑ j ∈ Icc 1 (m + 1),
          (Nat.stirlingSecond (m + 1) j : ℤ) * (-Q) ^ (m + 1 - j) *
            binaryMoment Q x j := by
      rw [← monomialMoment_succ, monomialMoment_second, stirlingTransform,
        sum_range_eq_sum_Icc_of_zero]
      simp
    _ = ∑ j ∈ Icc 1 (m + 1), ∑ i ∈ Icc 1 j, term j i := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
      rw [show binaryMoment Q x j = (j : ℤ) ^ n * binaryMoment Q (2 * k) j from
        binaryMoment_trailingOnes Q n k j, hmom j hj₁, ← mul_assoc, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hij := (mem_Icc.mp hi).2
      have hexp : m + 1 - i = (m + 1 - j) + (j - i) := by omega
      have hsign : (-Q) ^ (m + 1 - i) * (-1 : ℤ) ^ (j - i) =
          (-Q) ^ (m + 1 - j) * Q ^ (j - i) := by
        calc
          _ = (-Q) ^ (m + 1 - j) * ((-Q) ^ (j - i) * (-1 : ℤ) ^ (j - i)) := by
            rw [← mul_assoc, ← pow_add, ← hexp]
          _ = _ := by rw [← mul_pow]; simp
      simp only [term, signedStirling]
      rw [show B i * (-Q) ^ (m + 1 - i) *
             ((j : ℤ) ^ n * ((-1 : ℤ) ^ (j - i) * ↑(Nat.stirlingFirst j i)) *
               ↑(Nat.stirlingSecond (m + 1) j)) =
          ((-Q) ^ (m + 1 - i) * (-1 : ℤ) ^ (j - i)) *
            (B i * (j : ℤ) ^ n * ↑(Nat.stirlingFirst j i) *
              ↑(Nat.stirlingSecond (m + 1) j)) by ring, hsign]
      ring
    _ = ∑ i ∈ Icc 1 (m + 1), ∑ j ∈ Icc i (m + 1), term j i := by
      apply sum_comm'
      intro i j
      simp only [mem_Icc]
      omega
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]

/-- Each positive argument can be written using its trailing zeroes and the
following block of ones, with a strictly smaller argument on the right. -/
private theorem recurrence_unique (q : ℕ) {b c : ℕ → ℤ}
    (hb : satisfiesRecurrence q b) (hc : satisfiesRecurrence q c) : b = c := by
  funext x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · simp only [hx, hb.1, hc.1]
    obtain ⟨m, y, ⟨t, ht⟩, hxy⟩ := Nat.exists_eq_two_pow_mul_odd hx
    obtain ⟨n, z, ⟨k, hk⟩, hyz⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero y)
    have hn : n ≠ 0 := by
      intro h
      simp only [h, pow_zero, one_mul] at hyz
      omega
    have hy : y = 2 ^ n * (2 * k + 1) - 1 := by rw [hk] at hyz; omega
    have hpow : 2 ≤ 2 ^ n := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 1 ≤ n by omega)
    have hsmall : 2 * k < y := by
      rw [hy]
      have := Nat.mul_le_mul_right (2 * k + 1) hpow
      omega
    rw [hxy, hy, hb.2 m n k, hc.2 m n k]
    refine sum_congr rfl fun i hi => ?_
    have hip : i ≤ m + 1 := (mem_Icc.mp hi).2
    have hix : 2 ^ i * k < x := by
      calc
        2 ^ i * k ≤ 2 ^ (m + 1) * k :=
          Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) hip)
        _ = 2 ^ m * (2 * k) := by rw [pow_succ, mul_assoc]
        _ < x := by rw [hxy]; exact Nat.mul_lt_mul_of_pos_left hsmall (by positivity)
    rw [ih _ hix]

private theorem sum_range_twice {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ x ∈ range (2 * n), f x = ∑ x ∈ range n, (f (2 * x) + f (2 * x + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ f (2 * n + 1),
      sum_range_succ f (2 * n), ih, sum_range_succ]
    exact add_assoc _ _ _

private def dyadicMoment (q : ℤ) (n j : ℕ) : ℤ :=
  ∑ x ∈ range (2 ^ n), binaryMoment q x j

private theorem dyadicMoment_zero (q : ℤ) (j : ℕ) :
    dyadicMoment q 0 j = rising q j := by simp [dyadicMoment, binaryMoment_zero]

/-- Summing the two binary transitions over a full dyadic block gives a single
recurrence in the rising factorial index. -/
private theorem dyadicMoment_succ (q : ℤ) (n j : ℕ) :
    dyadicMoment q (n + 1) j = dyadicMoment q n (j + 1) - (q - 1) * j * dyadicMoment q n j := by
  unfold dyadicMoment
  rw [pow_succ' (2 : ℕ), sum_range_twice]
  calc
    _ = ∑ x ∈ range (2 ^ n),
        (binaryMoment q x (j + 1) - (q - 1) * j * binaryMoment q x j) := by
      refine sum_congr rfl fun x _ => ?_
      rw [binaryMoment_even, binaryMoment_odd]
      ring
    _ = _ := by rw [sum_sub_distrib, mul_sum]

private def egf (f : ℕ → ℚ) : PowerSeries ℚ := mk fun n => f n / (n.factorial : ℚ)

private theorem coeff_egf (f : ℕ → ℚ) (n : ℕ) :
    coeff n (egf f) = f n / (n.factorial : ℚ) := coeff_mk _ _

private theorem constantCoeff_egf (f : ℕ → ℚ) :
    constantCoeff (egf f) = f 0 := by simp [egf, constantCoeff_mk]

private theorem derivative_egf (f : ℕ → ℚ) :
    derivative ℚ (egf f) = egf (fun n => f (n + 1)) := by
  ext n
  rw [coeff_derivative, coeff_egf, coeff_egf, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

private def dyadicSeries (q j : ℕ) : PowerSeries ℚ :=
  egf fun n => (dyadicMoment q n j : ℚ)

private theorem partialSum_candidate_eq (q : ℕ) :
    partialSumEGF (candidate q) = dyadicSeries q 0 := by
  ext n
  cases n with
  | zero => simp [partialSumEGF, coeff_mk, dyadicSeries, coeff_egf, dyadicMoment_zero, rising]
  | succ n =>
    simp only [partialSumEGF, coeff_mk, dyadicSeries, coeff_egf]
    rw [dyadicMoment_succ]
    simp [dyadicMoment, candidate]

private theorem constantCoeff_dyadicSeries (q j : ℕ) :
    constantCoeff (dyadicSeries q (j + 1)) =
      (1 + (q : ℚ) * j) * constantCoeff (dyadicSeries q j) := by
  simp [dyadicSeries, constantCoeff_egf, dyadicMoment_zero, rising_succ]

private theorem derivative_dyadicSeries (q j : ℕ) :
    derivative ℚ (dyadicSeries q j) =
      dyadicSeries q (j + 1) - C (((q : ℚ) - 1) * j) * dyadicSeries q j := by
  ext n
  simp only [dyadicSeries, derivative_egf, map_sub, coeff_C_mul, coeff_egf, dyadicMoment_succ,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one]
  ring

private def expPrimitive (a : ℚ) : PowerSeries ℚ :=
  egf fun
    | 0 => 0
    | n + 1 => a ^ n

private noncomputable def kernel (a : ℚ) : PowerSeries ℚ := 1 - expPrimitive a

private theorem constantCoeff_kernel (a : ℚ) : constantCoeff (kernel a) = 1 := by
  simp [kernel, expPrimitive, constantCoeff_egf]

private theorem derivative_expPrimitive (a : ℚ) :
    derivative ℚ (expPrimitive a) = 1 + C a * expPrimitive a := by
  unfold expPrimitive
  rw [derivative_egf]
  ext n
  simp only [coeff_egf, map_add, coeff_C_mul, coeff_one]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false, zero_add, pow_succ' a]
    ring

private theorem derivative_kernel (a : ℚ) :
    derivative ℚ (kernel a) = C a * kernel a - C (a + 1) := by
  simp only [kernel, map_sub, derivative_one, derivative_expPrimitive, map_add, map_one]
  ring

private theorem kernel_one : kernel 1 = 2 - exp ℚ := by
  have h : expPrimitive 1 = exp ℚ - 1 := by
    ext n
    simp only [expPrimitive, coeff_egf, map_sub, coeff_exp, Algebra.algebraMap_self,
      RingHom.id_apply, coeff_one]
    cases n <;> simp
  rw [kernel, h]
  ring

/-- A homogeneous differential chain is determined by the constant terms of
all its members, by simultaneous induction on the coefficient degree. -/
private theorem derivativeChain_zero (a c d : ℚ) (F : ℕ → PowerSeries ℚ)
    (hD : ∀ j, derivative ℚ (F j) = C c * F (j + 1) - C (a * ((j : ℚ) + d)) * F j)
    (h0 : ∀ j, constantCoeff (F j) = 0) : ∀ j, F j = 0 := by
  have hcoeff : ∀ n j, coeff n (F j) = 0 := by
    intro n
    induction n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n ih =>
      intro j
      have h := congrArg (coeff n) (hD j)
      simp only [coeff_derivative, map_sub, coeff_C_mul, ih, mul_zero, sub_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (by positivity)
  intro j
  ext n
  rw [hcoeff, map_zero]

/-- The differences between adjacent series satisfy the same differential
chain when their proposed ratios progress arithmetically. -/
private theorem derivativeChain_step (a c d u v : ℚ) (F : ℕ → PowerSeries ℚ)
    (hcv : c * v = a + 1)
    (hD : ∀ j, derivative ℚ (F j) = C c * F (j + 1) - C (a * ((j : ℚ) + d)) * F j)
    (h0 : ∀ j, constantCoeff (F (j + 1)) = (u + v * j) * constantCoeff (F j)) :
    ∀ j, kernel a * F (j + 1) = C (u + v * j) * F j := by
  let G (j : ℕ) := kernel a * F (j + 1) - C (u + v * j) * F j
  have hG : ∀ j, derivative ℚ (G j) = C c * G (j + 1) - C (a * ((j : ℚ) + d)) * G j := by
    intro j
    have hc : C c * C v = (C a : PowerSeries ℚ) + 1 := by
      rw [← map_mul, hcv, map_add, map_one]
    simp only [G, map_sub, Derivation.leibniz, smul_eq_mul, derivative_C, mul_zero, add_zero,
      derivative_kernel, hD, Nat.cast_add, Nat.cast_one, map_add, map_mul, map_one]
    linear_combination F (j + 1) * hc
  have hG0 (j : ℕ) : constantCoeff (G j) = 0 := by
    simp only [G, map_sub, map_mul, constantCoeff_kernel, one_mul, constantCoeff_C, h0, sub_self]
  intro j
  exact sub_eq_zero.mp (derivativeChain_zero a c d G hG hG0 j)

private theorem dyadicSeries_ode (q : ℕ) :
    kernel ((q : ℚ) - 1) * derivative ℚ (dyadicSeries q 0) = dyadicSeries q 0 := by
  have hD (j : ℕ) : derivative ℚ (dyadicSeries q j) =
      C 1 * dyadicSeries q (j + 1) -
        C (((q : ℚ) - 1) * ((j : ℚ) + 0)) * dyadicSeries q j := by
    simpa using derivative_dyadicSeries q j
  have h := derivativeChain_step ((q : ℚ) - 1) 1 0 1 q (dyadicSeries q)
    (by ring) hD (constantCoeff_dyadicSeries q) 0
  simpa [derivative_dyadicSeries] using h

private theorem dyadicSeries_constant (q : ℕ) : constantCoeff (dyadicSeries q 0) = 1 := by
  simp [dyadicSeries, constantCoeff_egf, dyadicMoment_zero, rising]

private def factorialSeries (a : ℚ) (j : ℕ) : PowerSeries ℚ :=
  egf fun n =>
    stirlingTransform Nat.stirlingSecond a (fun k : ℕ => ((j + k).factorial : ℚ)) n

private theorem constantCoeff_factorialSeries (a : ℚ) (j : ℕ) :
    constantCoeff (factorialSeries a j) = (j.factorial : ℚ) := by
  simp [factorialSeries, constantCoeff_egf, stirlingTransform]

private theorem derivative_factorialSeries (a : ℚ) (j : ℕ) :
    derivative ℚ (factorialSeries a j) =
      C (a + 1) * factorialSeries a (j + 1) - C (a * ((j : ℚ) + 1)) * factorialSeries a j := by
  have hweight (k : ℕ) :
      ((j + (k + 1)).factorial : ℚ) + a * k * ((j + k).factorial : ℚ) =
        (a + 1) * ((j + 1 + k).factorial : ℚ) + (-(a * ((j : ℚ) + 1))) * ((j + k).factorial : ℚ) := by
    rw [show j + (k + 1) = j + k + 1 by omega, show j + 1 + k = j + k + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.cast_add]
    ring
  ext n
  simp only [factorialSeries, derivative_egf, map_sub, coeff_C_mul, coeff_egf]
  rw [secondTransform_succ]
  simp_rw [hweight]
  rw [stirlingTransform_add, stirlingTransform_mul, stirlingTransform_mul]
  ring

/-- The factorial-weighted Stirling transform is the reciprocal of the
series multiplying the derivative of the dyadic generating function. -/
private theorem kernel_mul_factorialSeries (a : ℚ) : kernel a * factorialSeries a 0 = 1 := by
  have h0 (j : ℕ) : constantCoeff (factorialSeries a (j + 1)) =
      (1 + 1 * (j : ℚ)) * constantCoeff (factorialSeries a j) := by
    simp [constantCoeff_factorialSeries, Nat.factorial_succ, add_comm]
  have h : kernel a * factorialSeries a 1 = factorialSeries a 0 := by
    simpa using derivativeChain_step a (a + 1) 1 1 1 (factorialSeries a)
      (mul_one _) (derivative_factorialSeries a) h0 0
  apply derivative.ext
  · rw [Derivation.leibniz, derivative_kernel, derivative_factorialSeries, derivative_one]
    simp only [smul_eq_mul, Nat.cast_zero, zero_add, mul_one]
    linear_combination C (a + 1) * h
  · simp [constantCoeff_kernel, constantCoeff_factorialSeries]

private theorem derivative_exponent (q : ℕ) :
    derivative ℚ (exponent q) = factorialSeries ((q : ℚ) - 1) 0 := by
  ext n
  simp only [coeff_derivative, exponent, coeff_mk, factorialSeries, coeff_egf, stirlingTransform,
    zero_add]
  have hsum : ∑ k ∈ range (n + 1),
      (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) * ((q : ℚ) - 1) ^ (n - k) =
        ∑ k ∈ range (n + 1),
          (Nat.stirlingSecond n k : ℚ) * ((q : ℚ) - 1) ^ (n - k) * (k.factorial : ℚ) := by
    exact sum_congr rfl fun _ _ => by ring
  rw [hsum, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

private theorem eq_of_same_logDerivative (H F G : PowerSeries ℚ)
    (hF : derivative ℚ F = H * F) (hG : derivative ℚ G = H * G)
    (hF0 : constantCoeff F = 1) (hG0 : constantCoeff G = 1) : F = G := by
  have hunit := PowerSeries.mul_inv_cancel G (by rw [hG0]; exact one_ne_zero)
  have heq : F * G⁻¹ = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz, derivative_inv', derivative_one, hF, hG]
      simp only [smul_eq_mul]
      linear_combination -(H * F * G⁻¹) * hunit
    · simp [hF0, hG0]
  calc
    F = (F * G⁻¹) * G := by rw [mul_assoc, mul_comm G⁻¹ G, hunit, mul_one]
    _ = G := by rw [heq, one_mul]

private theorem candidate_general (q : ℕ) :
    partialSumEGF (candidate q) = (exp ℚ).subst (exponent q) := by
  rw [partialSum_candidate_eq]
  have hE : constantCoeff (exponent q) = 0 := rfl
  have hsubst := HasSubst.of_constantCoeff_zero' hE
  have hG0 : constantCoeff ((exp ℚ).subst (exponent q)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_subst' hsubst, finsum_eq_single _ 0]
    · simp
    · intro j hj
      simp only [coeff_zero_eq_constantCoeff, map_pow, hE, zero_pow hj, smul_zero]
  have hH : kernel ((q : ℚ) - 1) * derivative ℚ (exponent q) = 1 := by
    rw [derivative_exponent, kernel_mul_factorialSeries]
  apply eq_of_same_logDerivative (derivative ℚ (exponent q))
    _ _ _ _ (dyadicSeries_constant q) hG0
  · linear_combination derivative ℚ (exponent q) * dyadicSeries_ode q -
      derivative ℚ (dyadicSeries q 0) * hH
  · rw [derivative_subst hsubst, derivative_exp, mul_comm]

private theorem candidate_two :
    partialSumEGF (candidate (2 : ℕ)) ^ 2 * (2 - exp ℚ) = exp ℚ := by
  rw [partialSum_candidate_eq 2, ← kernel_one]
  have h := dyadicSeries_ode 2
  norm_num at h
  apply exp_unique_of_derivative_eq_self
  · rw [Derivation.leibniz, derivative_kernel, derivative_pow]
    norm_num [smul_eq_mul, map_ofNat]
    linear_combination 2 * dyadicSeries 2 0 * h
  · simp [dyadicSeries_constant, constantCoeff_kernel]

end OMA.Mo474865Proof

open OMA.Mo474865Proof in
theorem OMA.solution : type_of% @OMA.S_mo_474865.main := by
  constructor
  · intro b hb
    rw [recurrence_unique 2 hb (candidate_satisfies 2)]
    exact candidate_two
  · intro q _
    refine ⟨⟨candidate q, candidate_satisfies q⟩, ?_⟩
    intro b hb
    rw [recurrence_unique q hb (candidate_satisfies q)]
    exact candidate_general q
