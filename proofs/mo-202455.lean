import OMAStatements.S_mo_202455
import Mathlib
open Polynomial OMA.S_mo_202455
private noncomputable def J : Ideal R := Ideal.span {X^2, (C X)^2}
private noncomputable def axis : R →+* Polynomial ℚ := mapRingHom (evalRingHom 0)
private lemma diag (f : R) (i : ℕ) : (axis f).coeff i = ((pull f).coeff i).coeff i := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simp [hp,hq]
    | monomial m c =>
      change (map (evalRingHom (0:ℚ)) _).coeff i = ((eval₂ (eval₂RingHom (C.comp C : ℚ →+* R) X) (X * C X) _).coeff i).coeff i
      rw [map_monomial, eval₂_monomial]
      change ((monomial n) (eval 0 ((monomial m) c))).coeff i = ((eval₂ (C.comp C : ℚ →+* R) X ((monomial m) c) * (X * C X)^n).coeff i).coeff i
      rw [eval₂_monomial, RingHom.comp_apply, mul_pow, eval_monomial]
      rw [show C (C c) * X ^ m * (X ^ n * C X ^ n) = C (C c * X ^ n) * X ^ (m+n) by rw [map_mul,map_pow,pow_add]; ring]
      rw [C_mul_X_pow_eq_monomial, coeff_monomial, C_mul_X_pow_eq_monomial, coeff_monomial]
      by_cases hm : m = 0
      · subst m; simp [coeff_monomial] <;> split_ifs <;> simp_all [coeff_monomial]
      · simp [zero_pow hm, coeff_monomial] <;> split_ifs <;> simp_all [coeff_monomial] <;> omega
private lemma restriction : (J.comap pull).map axis ≤ Ideal.span {(X : Polynomial ℚ)^2} := by
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp (show pull f ∈ J from hf)
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro i hi
  rw [diag, ← hab, ← map_pow, coeff_add, coeff_mul_C, coeff_mul_X_pow', if_neg (by omega), zero_add, coeff_mul_X_pow', if_neg (by omega)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202455.main) := by
  intro h
  have hv : (C X : R)^2 ∈ J := Ideal.subset_span (by simp)
  have hu : (X : R)^2 ∈ J := Ideal.subset_span (by simp)
  have hd : dep J (pull X) := by
    refine ⟨2, by decide, fun i => if i = 0 then -(X^2 * (C X)^2) else 0, ?_, ?_⟩
    · intro i hi
      interval_cases i
      · change -(X^2 * (C X)^2) ∈ J^2
        rw [pow_two J]
        exact (J*J).neg_mem (Ideal.mul_mem_mul hu hv)
      · simp
    · simp [pull]; ring
  obtain ⟨n, hn, a, ha, he⟩ := (h J ⟨2,hv⟩ X).mp hd
  have ha' (i : ℕ) (hi : i < n) : (X : Polynomial ℚ)^(n+1) ∣ axis (a i * X^i) := by
    have hm := Ideal.mem_map_of_mem axis (ha i hi)
    rw [Ideal.map_pow] at hm
    have hs := Ideal.pow_right_mono restriction (n-i) hm
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← pow_mul] at hs
    have hdvd : (X : Polynomial ℚ)^(n+1) ∣ X^(2*(n-i)) * X^i := by
      rw [← pow_add]; apply pow_dvd_pow; omega
    rw [map_mul,map_pow,show axis X = X by simp [axis]]
    exact dvd_trans hdvd (mul_dvd_mul_right hs _)
  have hz : X^n + ∑ i ∈ Finset.range n, axis (a i * X^i) = 0 := by
    simpa only [map_add,map_sum,map_zero,map_pow,show axis X = X by simp [axis]] using congrArg axis he
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff n) hz
  have hzcoeff : ∀ i ∈ Finset.range n, (axis (a i * X^i)).coeff n = 0 := by
    intro i hi
    apply (X_pow_dvd_iff.mp (ha' i (Finset.mem_range.mp hi))) n
    omega
  change (X^n + _ : Polynomial ℚ).coeff n = _ at hc
  rw [coeff_add,finsetSum_coeff,Finset.sum_eq_zero hzcoeff] at hc
  simpa using hc
