import OMAStatements.S_oeis_a198631
import Mathlib

/-!
# A198631: Schulte's formula for r(n) = n! [x^n] (2 / (1 + exp(-x)))

Write E = exp(x), W = E^2 - 1 and z = -W/4. The column e.g.f. of A039755 is
F_k = E * (W/2)^k / k!: its derivative is (2k+1) F_k + F_(k-1), which is the recurrence of the
triangle, so T(n, k) = n! [x^n] F_k. Since A001147(k) (-1)^k / ((k+1) 2^k k!) = Cat(k) (-1/4)^k,
the right-hand side is n! [x^n] E * G with G = sum_{k <= n} Cat(k) z^k. The truncated Catalan
series satisfies G = 1 + z G^2 modulo z^(n+1), from Cat(k+1) = sum Cat(i) Cat(k-i). With
D = G (E + 1) - 2 this gives D = (1 - E) D (D + 4) / 4 modulo x^(n+1); as 1 - E has no constant
term, x^(n+1) divides D. Finally 2 / (1 + exp(-x)) = 2 E / (E + 1), so E G - 2 / (1 + exp(-x))
= D / (1 + exp(-x)) has no coefficient below x^(n+1).
-/

namespace OMA.P198631

open OMA.S_oeis_a198631 PowerSeries

/-- The scalar of the k-th column: 1 / (2^k k!). -/
noncomputable def cc (k : ℕ) : ℚ := ((2 : ℚ) ^ k * (k.factorial : ℚ))⁻¹

/-- Column e.g.f. of A039755: exp(x) * ((exp(2x) - 1)/2)^k / k!. -/
noncomputable def F (k : ℕ) : PowerSeries ℚ :=
  C (cc k) * (exp ℚ * (exp ℚ ^ 2 - 1) ^ k)

lemma dexp : d⁄dX ℚ (exp ℚ) = exp ℚ := derivative_exp ℚ

lemma dF0 : d⁄dX ℚ (F 0) = F 0 := by
  simp [F, cc, dexp]

lemma cc_succ (k : ℕ) : cc (k + 1) * (2 * ((k : ℚ) + 1)) = cc k := by
  unfold cc
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have h1 : ((k.factorial : ℚ)) ≠ 0 := by positivity
  field_simp

lemma dFs (k : ℕ) :
    d⁄dX ℚ (F (k + 1)) = C ((2 * ((k : ℚ) + 1) + 1)) * F (k + 1) + F k := by
  have hW : d⁄dX ℚ (exp ℚ ^ 2 - 1) = C (2 : ℚ) * exp ℚ ^ 2 := by
    rw [map_sub, Derivation.leibniz_pow, dexp]
    simp only [map_one, Derivation.map_one_eq_zero, sub_zero]
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, nsmul_eq_mul, smul_eq_mul]
    simp only [map_ofNat, Nat.cast_ofNat]
    ring
  have hcc := cc_succ k
  have hC : C (cc k) = C (cc (k + 1)) * C (2 * ((k : ℚ) + 1)) := by
    rw [← map_mul, hcc]
  unfold F
  rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hW, dexp]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  rw [derivative_C, hC]
  simp only [map_add, map_mul, map_one, map_natCast, map_ofNat, Nat.cast_add, Nat.cast_one]
  ring

lemma cF0 (k : ℕ) : constantCoeff (F k) = if k = 0 then 1 else 0 := by
  cases k <;> simp [F, cc]

lemma coeffF (n : ℕ) : ∀ k, coeff n (F k) * (n.factorial : ℚ) = T n k := by
  induction n with
  | zero =>
    intro k
    rw [coeff_zero_eq_constantCoeff_apply, cF0]
    cases k <;> simp [T]
  | succ n ih =>
    intro k
    have h := coeff_derivative (F k) n
    have e1 : coeff (n + 1) (F k) * ((n + 1).factorial : ℚ) =
        coeff n (d⁄dX ℚ (F k)) * n.factorial := by
      rw [h, Nat.factorial_succ]; push_cast; ring
    rw [e1]
    cases k with
    | zero => rw [dF0, ih 0]; simp [T]
    | succ k =>
      rw [dFs, map_add, coeff_C_mul, add_mul, mul_assoc, ih (k + 1), ih k]
      simp only [T]; push_cast; ring

lemma dfact (k : ℕ) :
    (2 * k - 1).doubleFactorial * 2 ^ k * k.factorial = (2 * k).factorial := by
  cases k with
  | zero => simp
  | succ j =>
    have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * j + 1)
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, Nat.doubleFactorial_two_mul] at h1
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, h1]
    ring

lemma catf (k : ℕ) : (k + 1) * catalan k * k.factorial * k.factorial = (2 * k).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at h
  rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose, h]

lemma scal (k : ℕ) :
    ((2 * k - 1).doubleFactorial : ℚ) * (-1) ^ k / ((k : ℚ) + 1) * cc k =
      (catalan k : ℚ) * (-1 / 4 : ℚ) ^ k := by
  have h := congrArg (Nat.cast : ℕ → ℚ) ((dfact k).trans (catf k).symm)
  push_cast at h
  unfold cc
  rw [div_pow, show (4 : ℚ) = 2 * 2 by norm_num, mul_pow]
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  apply mul_right_cancel₀ hf
  linear_combination h

/-- Truncated Catalan polynomial. -/
noncomputable def P (N : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (catalan k : ℚ)

lemma coeffP (N d : ℕ) : (P N).coeff d = if d < N + 1 then (catalan d : ℚ) else 0 := by
  simp [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]

lemma Pdvd (N : ℕ) : Polynomial.X ^ (N + 1) ∣ 1 + Polynomial.X * P N ^ 2 - P N := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rcases d with _ | j
  · simp [coeffP]
  · rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_mul,
      pow_two, Polynomial.coeff_mul, coeffP, if_pos hd, catalan_succ']
    rw [Finset.sum_congr rfl (g := fun x => ((catalan x.1 : ℚ) * catalan x.2))]
    · push_cast; simp
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [coeffP, coeffP, if_pos (by omega), if_pos (by omega)]

/-- z = (1 - exp(2x)) / 4. -/
noncomputable def z : PowerSeries ℚ := C (-1 / 4 : ℚ) * (exp ℚ ^ 2 - 1)

noncomputable def G (N : ℕ) : PowerSeries ℚ := Polynomial.aeval z (P N)

noncomputable def D (N : ℕ) : PowerSeries ℚ := G N * (exp ℚ + 1) - 2

lemma Deq (N : ℕ) : ∃ q : PowerSeries ℚ,
    D N = C (1 / 4 : ℚ) * (1 - exp ℚ) * D N * (D N + 4) - (exp ℚ + 1) * z ^ (N + 1) * q := by
  obtain ⟨Q, hQ⟩ := Pdvd N
  have K := congrArg (Polynomial.aeval z) hQ
  simp only [map_sub, map_add, map_mul, map_pow, map_one, Polynomial.aeval_X] at K
  refine ⟨Polynomial.aeval z Q, ?_⟩
  have hz : z = C (1 / 4 : ℚ) * (1 - exp ℚ) * (exp ℚ + 1) := by
    unfold z
    rw [show (-1 / 4 : ℚ) = -(1 / 4) by norm_num, map_neg]
    ring
  have h4 : C (1 / 4 : ℚ) * 4 = 1 := by
    rw [← (map_ofNat C 4 : C (OfNat.ofNat 4 : ℚ) = (OfNat.ofNat 4 : PowerSeries ℚ)), ← map_mul]
    norm_num
  unfold D
  rw [← G] at K
  linear_combination (-(exp ℚ + 1)) * K + ((exp ℚ + 1) * G N ^ 2) * hz + (1 - exp ℚ) * h4

lemma Ddvd (N : ℕ) : ∀ m, m ≤ N + 1 → X ^ m ∣ D N := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    obtain ⟨q, hq⟩ := Deq N
    rw [hq]
    apply dvd_sub
    · have hX : X ∣ (1 - exp ℚ) := by
        rw [X_dvd_iff]; simp
      have key : X ^ (m + 1) ∣ (1 - exp ℚ) * D N := by
        rw [pow_succ']; exact mul_dvd_mul hX (ih (by omega))
      convert (key.mul_left (C (1 / 4 : ℚ))).mul_right (D N + 4) using 1 <;> ring
    · have hz : X ∣ z := by
        rw [X_dvd_iff]; simp [z]
      exact (((pow_dvd_pow X hm).trans (pow_dvd_pow_of_dvd hz _)).mul_left _).mul_right _


lemma termwise (k : ℕ) :
    C (((2 * k - 1).doubleFactorial : ℚ) * (-1) ^ k / ((k : ℚ) + 1)) * F k =
      exp ℚ * (C (catalan k : ℚ) * z ^ k) := by
  unfold F z
  rw [← mul_assoc, ← map_mul, scal, mul_pow, map_mul, ← map_pow]
  ring

lemma Gsum (N : ℕ) : G N = ∑ k ∈ Finset.range (N + 1), C (catalan k : ℚ) * z ^ k := by
  simp [G, P]

theorem sol : ∀ n : ℕ,
    r n = ∑ k ∈ Finset.range (n + 1),
      ((Nat.doubleFactorial (2 * k - 1) : ℚ) * (T n k : ℚ) * (-1) ^ k / ((k : ℚ) + 1)) := by
  intro n
  have hsum : ∑ k ∈ Finset.range (n + 1),
      ((Nat.doubleFactorial (2 * k - 1) : ℚ) * (T n k : ℚ) * (-1) ^ k / ((k : ℚ) + 1)) =
      (n.factorial : ℚ) * coeff n (exp ℚ * G n) := by
    rw [Gsum, Finset.mul_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← termwise, coeff_C_mul, ← coeffF n k]
    ring
  rw [hsum, r]
  congr 1
  have hc : constantCoeff (1 + rescale (-1 : ℚ) (exp ℚ)) ≠ 0 := by
    rw [map_add, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
    norm_num
  have hinv := PowerSeries.mul_inv_cancel _ hc
  have hEm : exp ℚ * rescale (-1 : ℚ) (exp ℚ) = 1 := exp_mul_exp_neg_eq_one
  have hdiff : exp ℚ * G n - 2 * (1 + rescale (-1 : ℚ) (exp ℚ))⁻¹ =
      D n * (1 + rescale (-1 : ℚ) (exp ℚ))⁻¹ := by
    unfold D
    linear_combination (-(G n * exp ℚ)) * hinv +
      (G n * (1 + rescale (-1 : ℚ) (exp ℚ))⁻¹) * hEm
  have hdv : X ^ (n + 1) ∣ D n * (1 + rescale (-1 : ℚ) (exp ℚ))⁻¹ :=
    (Ddvd n (n + 1) le_rfl).mul_right _
  rw [X_pow_dvd_iff] at hdv
  have h0 := hdv n (by omega)
  rw [← hdiff, map_sub] at h0
  linear_combination -h0

end OMA.P198631

theorem OMA.solution : type_of% @OMA.S_oeis_a198631.main := OMA.P198631.sol
