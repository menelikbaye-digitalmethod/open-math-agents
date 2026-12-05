import OMAStatements.S_oeis_a180654

/-!
Complete proofs of all three A180654 integrality conjectures.
The proof also covers the alternative compact formulas with an extra X^m.
The normalized logarithm B=log(P)/m has integer-coefficient derivative:
P'/m is integral by the binomial identity, and P has an integral reciprocal.
Induction using (B^r/r!)'=B' B^(r-1)/(r-1)! proves EGF integrality.
Finite diagonal sums then give the three conjectured families.
Credit: 7fff-zip with Codex (gpt-6-astra).
-/

open scoped BigOperators PowerSeries
open PowerSeries Finset OMA.S_oeis_a180654
noncomputable section
namespace OMA.P_oeis_a180654

def integers : Subring ℚ := (Int.castRingHom ℚ).range

def IntegralEGF (f : PowerSeries ℚ) : Prop :=
  ∀ n, (n.factorial : ℚ) * coeff n f ∈ integers

lemma nat_mem (n : ℕ) : (n : ℚ) ∈ integers := by
  refine ⟨(n : ℤ), ?_⟩
  simp

lemma egf_one : IntegralEGF (1 : PowerSeries ℚ) := by
  intro n
  cases n <;> simp [coeff_one, integers]

lemma egf_of_integral_coeff (f : PowerSeries ℚ)
    (h : ∀ n, coeff n f ∈ integers) : IntegralEGF f := by
  intro n
  exact integers.mul_mem (nat_mem n.factorial) (h n)

lemma egf_mul {f g : PowerSeries ℚ} (hf : IntegralEGF f) (hg : IntegralEGF g) :
    IntegralEGF (f*g) := by
  intro n
  rw [coeff_mul, Finset.mul_sum]
  apply integers.sum_mem
  intro ij hij
  have hn : ij.1 + ij.2 = n := mem_antidiagonal.mp hij
  have hc : (n.factorial : ℚ) =
      (n.choose ij.2 : ℚ) * (ij.1.factorial : ℚ) * (ij.2.factorial : ℚ) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial ij.1 ij.2
    rw [hn] at h
    exact_mod_cast h.symm
  rw [hc]
  convert integers.mul_mem (nat_mem (n.choose ij.2)) (integers.mul_mem (hf ij.1) (hg ij.2)) using 1
  ring

lemma egf_of_derivative {f : PowerSeries ℚ}
    (h0 : constantCoeff f ∈ integers) (hd : IntegralEGF (d⁄dX ℚ f)) : IntegralEGF f := by
  intro n
  cases n with
  | zero => simpa using h0
  | succ n =>
    have hh := hd n
    rw [coeff_derivative] at hh
    convert hh using 1
    simp [Nat.factorial_succ]
    ring

lemma derivative_dividedPower_succ (f : PowerSeries ℚ) (r : ℕ) :
    d⁄dX ℚ (OMA.S_oeis_a180654.dividedPower f (r+1)) = (d⁄dX ℚ f) * OMA.S_oeis_a180654.dividedPower f r := by
  simp only [OMA.S_oeis_a180654.dividedPower, Derivation.leibniz, derivative_C,
    smul_eq_mul, derivative_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have hc : C (((r+1).factorial : ℚ)⁻¹) * (r+1 : PowerSeries ℚ) = C ((r.factorial : ℚ)⁻¹) := by
    rw [show (r+1 : PowerSeries ℚ) = C ((r+1 : ℕ) : ℚ) by simp, ← map_mul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  calc
    _ = (C (((r+1).factorial : ℚ)⁻¹) * (r+1)) * f^r * d⁄dX ℚ f := by ring
    _ = _ := by rw [hc]; ring

lemma egf_dividedPower {f : PowerSeries ℚ} (h0 : constantCoeff f = 0)
    (hd : ∀ n, coeff n (d⁄dX ℚ f) ∈ integers) (r : ℕ) : IntegralEGF (OMA.S_oeis_a180654.dividedPower f r) := by
  induction r with
  | zero => simpa [OMA.S_oeis_a180654.dividedPower] using egf_one
  | succ r ih =>
    apply egf_of_derivative
    · simp [OMA.S_oeis_a180654.dividedPower, h0]
    · rw [derivative_dividedPower_succ]
      exact egf_mul (egf_of_integral_coeff _ hd) ih

lemma log_derivative_identity :
    (1 + X : PowerSeries ℚ) * (d⁄dX ℚ (PowerSeries.log ℚ)) = 1 := by
  rw [PowerSeries.deriv_log, add_mul, one_mul]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [coeff_succ_X_mul, pow_succ]

lemma logOf_derivative_identity (f : PowerSeries ℚ) (hf : constantCoeff f = 1) :
    f * d⁄dX ℚ (PowerSeries.logOf f) = d⁄dX ℚ f := by
  have hs : HasSubst (f-1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have hh := congrArg (PowerSeries.substAlgHom hs) log_derivative_identity
  simp only [map_mul, map_add, map_one, substAlgHom_X] at hh
  rw [show (1 : PowerSeries ℚ) + (f-1) = f by ring] at hh
  rw [coe_substAlgHom hs] at hh
  rw [PowerSeries.logOf_eq, derivative_subst hs]
  simp only [map_sub, derivative_one, sub_zero]
  rw [← mul_assoc, hh, one_mul]

def binomialSeriesZ (m p : ℕ) : PowerSeries ℤ :=
  mk fun k => if k ≤ m then (m.choose k : ℤ)^p else 0

lemma binomialSeries_eq_map (m p : ℕ) : OMA.S_oeis_a180654.binomialSeries m p =
    PowerSeries.map (Int.castRingHom ℚ) (binomialSeriesZ m p) := by
  ext k
  simp [OMA.S_oeis_a180654.binomialSeries, binomialSeriesZ, coeff_map]

lemma binomialSeriesZ_constant (m p : ℕ) : constantCoeff (binomialSeriesZ m p) = 1 := by
  simp [binomialSeriesZ, ← coeff_zero_eq_constantCoeff_apply]

lemma binomialSeries_constant (m p : ℕ) : constantCoeff (OMA.S_oeis_a180654.binomialSeries m p) = 1 := by
  simp [OMA.S_oeis_a180654.binomialSeries, ← coeff_zero_eq_constantCoeff_apply]

lemma binomialSeriesZ_coeff (m p k : ℕ) (hp : 0 < p) :
    coeff k (binomialSeriesZ m p) = (m.choose k : ℤ)^p := by
  simp only [binomialSeriesZ, coeff_mk]
  split_ifs with h
  · rfl
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), ne_of_gt hp]

lemma binomialSeries_coeff (m p k : ℕ) (hp : 0 < p) :
    coeff k (OMA.S_oeis_a180654.binomialSeries m p) = (m.choose k : ℚ)^p := by
  simp [binomialSeries_eq_map, coeff_map, binomialSeriesZ_coeff m p k hp]

def quotientDerivativeZ (m p : ℕ) : PowerSeries ℤ :=
  mk fun k => ((m-1).choose k : ℤ) * (m.choose (k+1) : ℤ)^(p-1)

lemma binomial_derivative (m p : ℕ) (hm : 0 < m) (hp : 0 < p) :
    d⁄dX ℚ (OMA.S_oeis_a180654.binomialSeries m p) =
      C (m:ℚ) * PowerSeries.map (Int.castRingHom ℚ) (quotientDerivativeZ m p) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hm)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hp)
  ext k
  rw [coeff_derivative, binomialSeries_coeff _ _ _ (by omega), coeff_C_mul, coeff_map]
  simp only [quotientDerivativeZ, coeff_mk, Nat.succ_sub_one, map_mul, map_pow,
    map_natCast, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  have hc : ((a+1 : ℕ) : ℚ) * (a.choose k : ℚ) =
      ((a+1).choose (k+1) : ℚ) * (k+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq a k
  rw [pow_succ]
  push_cast at hc
  linear_combination -((a+1).choose (k+1) : ℚ)^b * hc

lemma scaledLog_constant (m p : ℕ) : constantCoeff (OMA.S_oeis_a180654.scaledLog m p) = 0 := by
  simp [OMA.S_oeis_a180654.scaledLog, constantCoeff_logOf (binomialSeries_constant m p)]

lemma scaledLog_integral_derivative (m p : ℕ) (hm : 0 < m) (hp : 0 < p) :
    ∀ n, coeff n (d⁄dX ℚ (OMA.S_oeis_a180654.scaledLog m p)) ∈ integers := by
  let I := (binomialSeriesZ m p).invOfUnit 1
  have hi : I * binomialSeriesZ m p = 1 :=
    invOfUnit_mul _ _ (by simpa using binomialSeriesZ_constant m p)
  have hiq : PowerSeries.map (Int.castRingHom ℚ) I * OMA.S_oeis_a180654.binomialSeries m p = 1 := by
    simpa [binomialSeries_eq_map] using congrArg (PowerSeries.map (Int.castRingHom ℚ)) hi
  have hm' : (m:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have hc : C ((m:ℚ)⁻¹) * C (m:ℚ) = (1 : PowerSeries ℚ) := by
    rw [← map_mul, inv_mul_cancel₀ hm', map_one]
  have he : OMA.S_oeis_a180654.binomialSeries m p * d⁄dX ℚ (OMA.S_oeis_a180654.scaledLog m p) =
      PowerSeries.map (Int.castRingHom ℚ) (quotientDerivativeZ m p) := by
    calc
      _ = C ((m:ℚ)⁻¹) * (OMA.S_oeis_a180654.binomialSeries m p * d⁄dX ℚ (PowerSeries.logOf (OMA.S_oeis_a180654.binomialSeries m p))) := by
        simp only [OMA.S_oeis_a180654.scaledLog, Derivation.leibniz, derivative_C, smul_eq_mul]
        ring
      _ = C ((m:ℚ)⁻¹) * d⁄dX ℚ (OMA.S_oeis_a180654.binomialSeries m p) := by
        rw [logOf_derivative_identity _ (binomialSeries_constant m p)]
      _ = _ := by rw [binomial_derivative m p hm hp, ← mul_assoc, hc, one_mul]
  have heq : d⁄dX ℚ (OMA.S_oeis_a180654.scaledLog m p) =
      PowerSeries.map (Int.castRingHom ℚ) (I * quotientDerivativeZ m p) := by
    calc
      _ = (PowerSeries.map (Int.castRingHom ℚ) I * OMA.S_oeis_a180654.binomialSeries m p) * d⁄dX ℚ (OMA.S_oeis_a180654.scaledLog m p) := by
        rw [hiq, one_mul]
      _ = _ := by rw [mul_assoc, he, map_mul]
  intro n
  rw [heq, coeff_map]
  exact ⟨coeff n (I * quotientDerivativeZ m p), rfl⟩

lemma summand_integral (m p : ℕ) (hp : 0 < m → 0 < p) :
    IntegralEGF (OMA.S_oeis_a180654.dividedPower (OMA.S_oeis_a180654.scaledLog m p) m) := by
  by_cases hm : m = 0
  · subst m
    simpa [OMA.S_oeis_a180654.dividedPower] using egf_one
  · exact egf_dividedPower (scaledLog_constant m p)
      (scaledLog_integral_derivative m p (Nat.pos_of_ne_zero hm) (hp (Nat.pos_of_ne_zero hm))) m

lemma all_coefficients_integral (p : ℕ → ℕ) (hp : ∀ m, 0 < m → 0 < p m) (N : ℕ) :
    OMA.S_oeis_a180654.egfCoefficient p N ∈ integers := by
  unfold OMA.S_oeis_a180654.egfCoefficient
  rw [Finset.mul_sum]
  apply integers.sum_mem
  intro m _
  exact summand_integral m (p m) (hp m) N

theorem three_conjectures :
    (∀ N, ∃ z : ℤ, OMA.S_oeis_a180654.egfCoefficient (fun _ => 2) N = z) ∧
    (∀ p : ℕ, 1 ≤ p → ∀ N, ∃ z : ℤ, OMA.S_oeis_a180654.egfCoefficient (fun _ => p) N = z) ∧
    (∀ N, ∃ z : ℤ, OMA.S_oeis_a180654.egfCoefficient id N = z) := by
  constructor
  · intro N
    obtain ⟨z,hz⟩ := all_coefficients_integral (fun _ => 2) (by omega) N
    exact ⟨z,hz.symm⟩
  constructor
  · intro p hp N
    obtain ⟨z,hz⟩ := all_coefficients_integral (fun _ => p) (by omega) N
    exact ⟨z,hz.symm⟩
  · intro N
    obtain ⟨z,hz⟩ := all_coefficients_integral id (by intro m hm; exact hm) N
    exact ⟨z,hz.symm⟩

/- The finite diagonal sum is exactly the coefficient of the infinite
formal sum: every omitted summand has zero coefficient in degree N. -/
end OMA.P_oeis_a180654

theorem OMA.solution : type_of% @OMA.S_oeis_a180654.main := by
  exact OMA.P_oeis_a180654.three_conjectures
