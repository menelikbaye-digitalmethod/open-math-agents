import OMAStatements.S_oeis_a053254
import Mathlib

namespace OMA.S_oeis_a053254
open PowerSeries

lemma rescale_inverse (f : ℚ⟦X⟧) (h : constantCoeff f ≠ 0) :
    rescale (-1 : ℚ) f⁻¹ = (rescale (-1 : ℚ) f)⁻¹ := by
  apply (eq_inv_iff_mul_eq_one ?_).2
  · rw [← map_mul, PowerSeries.inv_mul_cancel f h, map_one]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
    simpa [coeff_zero_eq_constantCoeff_apply] using h

noncomputable def D (k : ℕ) : ℚ⟦X⟧ := ∏ j ∈ Finset.range k, (1 - X^(2*j+1))
lemma D_succ (k : ℕ) : D (k+1) = D k * (1 - X^(2*k+1)) := by
  simp [D, Finset.prod_range_succ]
lemma D_const (k : ℕ) : constantCoeff (D k) = 1 := by
  simp [D, map_prod]
lemma D_icc (k : ℕ) : (∏ j ∈ Finset.Icc 1 k, (1 - (X : ℚ⟦X⟧)^(2*j-1))) = D k := by
  induction k with
  | zero => simp [D]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, D_succ]
    have h : 2*(k+1)-1=2*k+1 := by omega
    rw [h]

lemma neg_den (k : ℕ) :
    rescale (-1 : ℚ) (∏ j ∈ Finset.range (k+1), (1 + (X : ℚ⟦X⟧)^(2*j+1))) = D (k+1) := by
  simp only [D, map_prod, map_add, map_one, map_pow, rescale_neg_one_X]
  apply Finset.prod_congr rfl
  intro j hj
  rw [neg_pow]
  simp [pow_add, pow_mul, sub_eq_add_neg]
lemma neg_term (k : ℕ) : rescale (-1 : ℚ) (nuTerm k) =
    X^(k*(k+1)) * (D (k+1))⁻¹ := by
  have hc : constantCoeff (∏ j ∈ Finset.range (k+1), (1+(X : ℚ⟦X⟧)^(2*j+1))) ≠ 0 := by
    simp [map_prod]
  rw [nuTerm, map_mul, rescale_inverse _ hc, neg_den, map_pow, rescale_neg_one_X, neg_pow]
  have he : Even (k*(k+1)) := Nat.even_mul_succ_self k
  simp [he.neg_one_pow]

lemma term_relation (k : ℕ) : X * rescale (-1 : ℚ) (nuTerm k) =
    X * gTerm k + gTerm (k+1) := by
  have hc : constantCoeff (1 - (X : ℚ⟦X⟧)^(2*k+1)) ≠ 0 := by simp
  have hinv := PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧)^(2*k+1)) hc
  have hrel : (1 - X^(2*k+1)) * rescale (-1 : ℚ) (nuTerm k) = gTerm k := by
    rw [neg_term, D_succ, PowerSeries.mul_inv_rev]
    simp only [gTerm, D_icc]
    calc
      (1 - X^(2*k+1)) * (X^(k*(k+1)) * ((1-X^(2*k+1))⁻¹ * (D k)⁻¹)) =
          ((1-X^(2*k+1)) * (1-X^(2*k+1))⁻¹) * (X^(k*(k+1))*(D k)⁻¹) := by ring
      _ = X^(k*(k+1))*(D k)⁻¹ := by rw [hinv, one_mul]
  have hnext : gTerm (k+1) = X^(2*k+2) * rescale (-1 : ℚ) (nuTerm k) := by
    rw [gTerm,D_icc,neg_term]
    have h : (k+1)*(k+1+1) = (2*k+2)+k*(k+1) := by ring
    rw [h,pow_add]
    ring
  rw [hnext]
  linear_combination X*hrel

lemma g_zero : gTerm 0 = 1 := by simp [gTerm]
lemma telescope (N : ℕ) :
    X * (∑ k ∈ Finset.range N, rescale (-1 : ℚ) (nuTerm k)) =
      (1+X)*(∑ k ∈ Finset.range N, gTerm k) + gTerm N - 1 := by
  induction N with
  | zero => simp [g_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ, mul_add,ih,term_relation]
    ring
lemma g_tail (n : ℕ) : coeff (n+1) (gTerm (n+1)) = 0 := by
  unfold gTerm
  rw [coeff_X_pow_mul']
  have h : n+1 < (n+1)*(n+1+1) := by nlinarith
  simp [h]

lemma result (n : ℕ) : a053254 n = (-1)^n * (a376628 n + a376628 (n+1)) := by
  have h := congrArg (coeff (n+1)) (telescope (n+1))
  simp only [add_mul, one_mul, map_add, map_sub, coeff_succ_X_mul,
    coeff_one, Nat.add_one_ne_zero, if_false, sub_zero, g_tail, add_zero,
    map_sum, coeff_rescale, ← Finset.mul_sum] at h
  have ht : (∑ k ∈ Finset.range (n+1), coeff (n+1) (gTerm k)) = a376628 (n+1) := by
    unfold a376628
    symm
    rw [Finset.sum_range_succ, g_tail, add_zero]
  change (-1:ℚ)^n * a053254 n = _ at h
  rw [ht] at h
  change (-1:ℚ)^n * a053254 n = a376628 (n+1) + a376628 n at h
  have he : (-1:ℚ)^n * ((-1:ℚ)^n * a053254 n) = a053254 n := by
    rw [← mul_assoc, ← pow_add, ← two_mul]
    simp [pow_mul]
  have hh := congrArg (fun x : ℚ => (-1)^n*x) h
  rw [he] at hh
  simpa [add_comm] using hh
end OMA.S_oeis_a053254

theorem OMA.solution : type_of% @OMA.S_oeis_a053254.main := by
  intro n
  exact OMA.S_oeis_a053254.result n