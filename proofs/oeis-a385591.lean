import OMAStatements.S_oeis_a385591

namespace OMA.A385591Aux
open Polynomial

noncomputable def f1 : ℤ[X] := C 7 * X + C 6
noncomputable def f2 : ℤ[X] := C 35 * X + C 32
noncomputable def f3 : ℤ[X] := C 1225 * X ^ 2 + C 2205 * X + C 993
noncomputable def f4 : ℤ[X] := C 175 * X ^ 2 + C 305 * X + C 133

lemma relprime {a b : ℤ} (h : Int.gcd a b = 1) : IsRelPrime a b :=
  (Int.isCoprime_iff_gcd_eq_one.mpr h).isRelPrime

lemma f1_irr : Irreducible f1 := by
  apply irreducible_of_degree_eq_one_of_isRelPrime_coeff
  · unfold f1; compute_degree!
  · unfold f1; simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, coeff_X_one,
      coeff_C_succ]; norm_num; exact relprime (by norm_num)

lemma f2_irr : Irreducible f2 := by
  apply irreducible_of_degree_eq_one_of_isRelPrime_coeff
  · unfold f2; compute_degree!
  · unfold f2; simp only [coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero, coeff_X_one,
      coeff_C_succ]; norm_num; exact relprime (by norm_num)

lemma prim_of {p : ℤ[X]} (i j : ℕ) (h : Int.gcd (p.coeff i) (p.coeff j) = 1) : p.IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h1 : r ∣ (Int.gcd (p.coeff i) (p.coeff j) : ℤ) := Int.dvd_coe_gcd (hr i) (hr j)
  rw [h] at h1
  exact isUnit_of_dvd_one (by exact_mod_cast h1)

lemma f3_irr : Irreducible f3 := by
  have hp : f3.IsPrimitive := prim_of 0 2 (by unfold f3; simp [coeff_X, coeff_C]; norm_num)
  rw [hp.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (f3.map (algebraMap ℤ ℚ)).natDegree = 2 := by
      unfold f3; simp [map_C, map_X]
      compute_degree!
    rw [h]; decide
  · intro x hx
    unfold f3 at hx
    simp [map_C, map_X, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
    norm_num at hx
    nlinarith [sq_nonneg (35 * x + 63 / 2)]

lemma f4_irr : Irreducible f4 := by
  have hp : f4.IsPrimitive := prim_of 0 1 (by unfold f4; simp [coeff_X, coeff_C]; norm_num)
  rw [hp.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (f4.map (algebraMap ℤ ℚ)).natDegree = 2 := by
      unfold f4; simp [map_C, map_X]
      compute_degree!
    rw [h]; decide
  · intro x hx
    unfold f4 at hx
    simp [map_C, map_X, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
    norm_num at hx
    nlinarith [sq_nonneg (350 * x + 305)]

lemma lc1 : 0 < f1.leadingCoeff := by
  unfold f1; rw [leadingCoeff, show (C 7 * X + C 6 : ℤ[X]).natDegree = 1 by compute_degree!]
  simp
lemma lc2 : 0 < f2.leadingCoeff := by
  unfold f2; rw [leadingCoeff, show (C 35 * X + C 32 : ℤ[X]).natDegree = 1 by compute_degree!]
  simp
lemma lc3 : 0 < f3.leadingCoeff := by
  unfold f3
  rw [leadingCoeff, show (C 1225 * X ^ 2 + C 2205 * X + C 993 : ℤ[X]).natDegree = 2 by
    compute_degree!]
  simp [coeff_X, coeff_C]
lemma lc4 : 0 < f4.leadingCoeff := by
  unfold f4
  rw [leadingCoeff, show (C 175 * X ^ 2 + C 305 * X + C 133 : ℤ[X]).natDegree = 2 by
    compute_degree!]
  simp [coeff_X, coeff_C]

noncomputable def F : Fin 4 → ℤ[X] := ![f1, f2, f3, f4]

lemma evalF (m : ℤ) : ∏ i, (F i).eval m =
    (7 * m + 6) * (35 * m + 32) * (1225 * m ^ 2 + 2205 * m + 993) * (175 * m ^ 2 + 305 * m + 133) := by
  simp [F, Fin.prod_univ_four, f1, f2, f3, f4]
  try ring

lemma local_ok : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (F i).eval m := by
  intro p hp
  by_cases h0 : (p : ℤ) ∣ ∏ i, (F i).eval 0
  · refine ⟨1, fun h1 => ?_⟩
    rw [evalF] at h0 h1
    norm_num at h0 h1
    have := Int.dvd_coe_gcd h0 h1
    norm_num at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast this))
  · exact ⟨0, h0⟩

end OMA.A385591Aux

open OMA.S_oeis_a385591 in
theorem OMA.solution : type_of% @OMA.S_oeis_a385591.main := by
  intro H
  have hJ : Set.Infinite {j : ℕ | (6 + 7 * j).Prime ∧ (32 + 35 * j).Prime ∧
      (1225 * j ^ 2 + 2205 * j + 993).Prime ∧ (175 * j ^ 2 + 305 * j + 133).Prime} := by
    have hI := H 4 OMA.A385591Aux.F (by
      intro i
      fin_cases i
      · exact ⟨OMA.A385591Aux.f1_irr, OMA.A385591Aux.lc1⟩
      · exact ⟨OMA.A385591Aux.f2_irr, OMA.A385591Aux.lc2⟩
      · exact ⟨OMA.A385591Aux.f3_irr, OMA.A385591Aux.lc3⟩
      · exact ⟨OMA.A385591Aux.f4_irr, OMA.A385591Aux.lc4⟩) OMA.A385591Aux.local_ok
    apply hI.mono
    intro m hm
    have h1 := (hm 0).2
    have h2 := (hm 1).2
    have h3 := (hm 2).2
    have h4 := (hm 3).2
    simp [OMA.A385591Aux.F, OMA.A385591Aux.f1, OMA.A385591Aux.f2, OMA.A385591Aux.f3,
      OMA.A385591Aux.f4] at h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert h1 using 1; omega
    · convert h2 using 1; omega
    · convert h3 using 1
      zify; push_cast; rw [abs_of_nonneg (by positivity)]
    · convert h4 using 1
      zify; push_cast; rw [abs_of_nonneg (by positivity)]
  refine ⟨hJ, ?_⟩
  have hinj : Set.InjOn (fun j : ℕ => 31 + 35 * j) {j : ℕ | (6 + 7 * j).Prime ∧ (32 + 35 * j).Prime ∧
      (1225 * j ^ 2 + 2205 * j + 993).Prime ∧ (175 * j ^ 2 + 305 * j + 133).Prime} := by
    intro a _ b _ hab; simp only at hab; omega
  apply (hJ.image hinj).mono
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨p1, p2, p3, p4⟩ := hj
    have e1 : (31 + 35 * j) ^ 3 - 1 = 5 * ((6 + 7 * j) * (1225 * j ^ 2 + 2205 * j + 993)) := by
      have : (31 + 35 * j) ^ 3 = 5 * ((6 + 7 * j) * (1225 * j ^ 2 + 2205 * j + 993)) + 1 := by ring
      omega
    have e2 : (31 + 35 * j) ^ 3 + 1 = 7 * ((32 + 35 * j) * (175 * j ^ 2 + 305 * j + 133)) := by ring
    have hn : ∀ q : ℕ, q.Prime → q ≠ 0 := fun q hq => hq.ne_zero
    constructor
    · rw [e1, ArithmeticFunction.cardFactors_mul (by norm_num)
        (Nat.mul_ne_zero (hn _ p1) (hn _ p3)), ArithmeticFunction.cardFactors_mul (hn _ p1) (hn _ p3),
        ArithmeticFunction.cardFactors_apply_prime p1, ArithmeticFunction.cardFactors_apply_prime p3,
        ArithmeticFunction.cardFactors_apply_prime (by norm_num)]
    · rw [e2, ArithmeticFunction.cardFactors_mul (by norm_num)
        (Nat.mul_ne_zero (hn _ p2) (hn _ p4)), ArithmeticFunction.cardFactors_mul (hn _ p2) (hn _ p4),
        ArithmeticFunction.cardFactors_apply_prime p2, ArithmeticFunction.cardFactors_apply_prime p4,
        ArithmeticFunction.cardFactors_apply_prime (by norm_num)]

-- The statement statements/oeis-a385591.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
