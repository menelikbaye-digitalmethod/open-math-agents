import OMAStatements.S_mo_334644
import Mathlib

/-! Proof for mo-334644 (own argument): the k = q and k = q - 1 conditions force
d f - (X - gamma) f' to have degree below m for some gamma; the top three coefficient
relations of this, together with the q-recursion of the coefficients of f coming from
f(gX) = ..., give (g - 1)^2 (g^(d+1) - 1) = 0, impossible since g has infinite order. -/

namespace OMA.P334644

open Polynomial

universe u

theorem funeq {K : Type*} [Field K] (g : K) (k : ℕ) :
    (X - C (g ^ k)) * (∏ i ∈ Finset.range (k + 1), (X - C (g ^ i))).comp (C g * X) =
      C (g ^ k) * (C g * X - 1) * ∏ i ∈ Finset.range (k + 1), (X - C (g ^ i)) := by
  rw [prod_comp]
  simp only [sub_comp, X_comp, C_comp]
  rw [Finset.prod_range_succ', Finset.prod_range_succ]
  have : ∀ i ∈ Finset.range k, C g * X - C (g ^ (i + 1)) = C g * (X - C (g ^ i)) := by
    intro i _; rw [pow_succ, C_mul]; ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  simp only [pow_zero, C_1, map_pow]
  ring

theorem alg {K : Type*} [Field K] (g t e1 e2 e3 : K) (hg1 : g ≠ 1) (ht : t ≠ 0) (hg : g ≠ 0)
    (h3 : t * g ^ 3 ≠ 1) (h2 : t * g ^ 2 ≠ 1) (h4 : t * g ^ 4 ≠ 1)
    (hA : e1 * (t * g ^ 2 - t * g ^ 3) = t * g ^ 2 * (t * g ^ 3 - 1))
    (hB : e2 * (t * g - t * g ^ 3) = t * g ^ 2 * e1 * (t * g ^ 2 - 1))
    (hC : e3 * (t - t * g ^ 3) = t * g ^ 2 * e2 * (t * g - 1))
    (hK : 3 * e1 * e3 + e1 ^ 2 * e2 - 4 * e2 ^ 2 = 0) : False := by
  have htg : t * g ^ 2 ≠ 0 := mul_ne_zero ht (pow_ne_zero _ hg)
  have hA' : e1 * (1 - g) = t * g ^ 3 - 1 := by
    apply mul_left_cancel₀ htg; linear_combination hA
  have hB' : e2 * (1 - g ^ 2) = g * e1 * (t * g ^ 2 - 1) := by
    apply mul_left_cancel₀ (mul_ne_zero ht hg); linear_combination hB
  have hC' : e3 * (1 - g ^ 3) = g ^ 2 * e2 * (t * g - 1) := by
    apply mul_left_cancel₀ ht; linear_combination hC
  have he1 : e1 ≠ 0 := by
    rintro rfl; apply h3; linear_combination -hA'
  have he2 : e2 ≠ 0 := by
    rintro rfl
    have : g * e1 * (t * g ^ 2 - 1) = 0 := by linear_combination -hB'
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hg h
      · exact he1 h
    · exact h2 (sub_eq_zero.1 h)
  have key : e1 * e2 * (g - 1) ^ 4 * (t * g ^ 4 - 1) = 0 := by
    linear_combination (1 - g ^ 3) * (1 - g ^ 2) * (1 - g) * hK
      - e1 * e2 * (1 - g ^ 3) * (1 - g ^ 2) * hA' - 3 * e1 * (1 - g ^ 2) * (1 - g) * hC'
      + 4 * e2 * (1 - g ^ 3) * (1 - g) * hB'
  rcases mul_eq_zero.1 key with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact he1 h
      · exact he2 h
    · exact hg1 (sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h))
  · exact h4 (sub_eq_zero.1 h)


theorem mainP : ∀ {K : Type u} [Field K] [CharZero K]
    (g : K) (hg : g ≠ 0) (horder : ∀ j : ℕ, 0 < j → g ^ j ≠ 1)
    (d m : ℕ) (hd : 0 < d) (hm : 1 < m) (hmd : 2 * m < d),
    let f : K[X] := ∏ i ∈ Finset.range d, (X - C (g ^ i))
    IsGreatest {q : ℕ | ∃ Q : K[X], Q ≠ 0 ∧ Q.natDegree = q ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ q → ∃ P R : K[X],
        (derivative^[k]) (Q * f) = P * f + R ∧ R.degree < (m : WithBot ℕ)} 0 := by
  intro K _ _ g hg horder d m hd hm hmd f
  refine ⟨⟨1, one_ne_zero, natDegree_one, fun k h1 h2 => absurd (h1.trans h2) (by omega)⟩, ?_⟩
  rintro q ⟨Q, hQ0, hQdeg, hcond⟩
  by_contra hq
  push Not at hq
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  have hmn : m ≤ n := by omega
  have hfm : f.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hfdeg : f.natDegree = n + 3 := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hf0 : f ≠ 0 := hfm.ne_zero
  have hfc : f.coeff (n + 3) = 1 := by rw [← hfdeg]; exact hfm.coeff_natDegree
  have hfc4 : f.coeff (n + 4) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  -- first relation
  obtain ⟨P, R, hP, hR⟩ : ∃ P R : K[X], (derivative^[q - 1]) (Q * f) = P * f + R ∧
      R.degree < (m : WithBot ℕ) := by
    rcases Nat.eq_zero_or_pos (q - 1) with h | h
    · refine ⟨Q, 0, ?_, ?_⟩
      · rw [h]; simp
      · simp
    · exact hcond (q - 1) h (by omega)
  obtain ⟨P2, R2, hP2, hR2⟩ := hcond q hq le_rfl
  have hRcoeff : ∀ j, m ≤ j → R.coeff j = 0 := fun j hj =>
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hR (by exact_mod_cast hj))
  have hR2coeff : ∀ j, m ≤ j → R2.coeff j = 0 := fun j hj =>
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hR2 (by exact_mod_cast hj))
  have hRdeg : R.natDegree ≤ n := by
    rcases eq_or_ne R 0 with h | h
    · simp [h]
    · have := (natDegree_lt_iff_degree_lt h).2 hR; omega
  have hR2deg : R2.natDegree ≤ n := by
    rcases eq_or_ne R2 0 with h | h
    · simp [h]
    · have := (natDegree_lt_iff_degree_lt h).2 hR2; omega
  have hQf : (Q * f).natDegree ≤ q + (n + 3) := by
    have := natDegree_mul_le (p := Q) (q := f); omega
  have hG1 : (derivative^[q - 1] (Q * f)).natDegree ≤ n + 4 := by
    have := natDegree_iterate_derivative (Q * f) (q - 1); omega
  have hG2 : (derivative^[q] (Q * f)).natDegree ≤ n + 3 := by
    have := natDegree_iterate_derivative (Q * f) q; omega
  have hPdeg : P.natDegree ≤ 1 := by
    rcases eq_or_ne P 0 with h | h
    · simp [h]
    · have e : P * f = derivative^[q - 1] (Q * f) - R := by rw [hP]; ring
      have h1 : (P * f).natDegree ≤ n + 4 := by
        rw [e]; exact (natDegree_sub_le _ _).trans (max_le hG1 (by omega))
      rw [natDegree_mul h hf0, hfdeg] at h1; omega
  have hP2deg : P2.natDegree ≤ 0 := by
    rcases eq_or_ne P2 0 with h | h
    · simp [h]
    · have e : P2 * f = derivative^[q] (Q * f) - R2 := by rw [hP2]; ring
      have h1 : (P2 * f).natDegree ≤ n + 3 := by
        rw [e]; exact (natDegree_sub_le _ _).trans (max_le hG2 (by omega))
      rw [natDegree_mul h hf0, hfdeg] at h1; omega
  have hPe := eq_X_add_C_of_natDegree_le_one hPdeg
  have hP2e := eq_C_of_natDegree_le_zero hP2deg
  set a := P.coeff 1
  set b := P.coeff 0
  set c := P2.coeff 0
  -- leading coefficient
  have hc : c ≠ 0 := by
    have h1 := congrArg (fun p => p.coeff (n + 3)) hP2
    simp only [coeff_iterate_derivative] at h1
    rw [hP2e, coeff_add, coeff_C_mul, hfc, hR2coeff _ (by omega), mul_one, add_zero] at h1
    rw [← h1]
    have hlc : (Q * f).coeff (n + 3 + q) = Q.coeff q := by
      rw [show n + 3 + q = q + (n + 3) by ring, coeff_mul_add_eq_of_natDegree_le hQdeg.le hfdeg.le,
        hfc, mul_one]
    rw [hlc]
    refine smul_ne_zero ?_ ?_
    · exact (Nat.descFactorial_pos.2 (by omega)).ne'
    · rw [← hQdeg]; exact leadingCoeff_ne_zero.2 hQ0
  -- derivative relation
  have hrel : derivative (P * f + R) = P2 * f + R2 := by
    rw [← hP, ← hP2, ← Function.iterate_succ_apply' derivative]
    congr 2; omega
  rw [hPe, hP2e] at hrel
  have hco : ∀ i, m ≤ i → 1 ≤ i → a * f.coeff i + a * (f.coeff i * i) + b * (f.coeff (i + 1) * (i + 1))
      = c * f.coeff i := by
    intro i hi hi1
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h1 := congrArg (fun p => p.coeff (j + 1)) hrel
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, coeff_add, coeff_C_mul,
      coeff_derivative, zero_mul, add_zero, zero_add, mul_one, add_mul, mul_assoc, coeff_X_mul] at h1
    rw [hRcoeff _ (by omega), hR2coeff _ (by omega)] at h1
    simp only [one_mul] at h1
    push_cast at h1 ⊢
    linear_combination h1
  have hfun : (X - C (g ^ (n + 2))) * f.comp (C g * X) =
      C (g ^ (n + 2) * g) * (X * f) - C (g ^ (n + 2)) * f := by
    rw [funeq g (n + 2), C_mul]; ring
  have hfe : ∀ j, f.coeff j * g ^ j - g ^ (n + 2) * (f.coeff (j + 1) * g ^ (j + 1)) =
      g ^ (n + 2) * g * f.coeff j - g ^ (n + 2) * f.coeff (j + 1) := by
    intro j
    have h1 := congrArg (fun p => p.coeff (j + 1)) hfun
    simpa only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, comp_C_mul_X_coeff] using h1
  have E3 := hco (n + 3) (by omega) (by omega)
  have E2 := hco (n + 2) (by omega) (by omega)
  have E1 := hco (n + 1) (by omega) (by omega)
  have E0 := hco n (by omega) (by omega)
  have F2 := hfe (n + 2)
  have F1 := hfe (n + 1)
  have F0 := hfe n
  rw [hfc4] at E3
  rw [hfc] at E3 E2 F2
  push_cast at E3 E2 E1 E0
  set e1 := f.coeff (n + 2)
  set e2 := f.coeff (n + 1)
  set e3 := f.coeff n
  have h1 : b * (n + 3) = a * e1 := by linear_combination E2 - e1 * E3
  have h2 : b * (n + 2) * e1 = 2 * a * e2 := by linear_combination E1 - e2 * E3
  have h3 : b * (n + 1) * e2 = 3 * a * e3 := by linear_combination E0 - e3 * E3
  have ha : a ≠ 0 := by
    rintro ha; apply hc; rw [← sub_eq_zero]; linear_combination -E3 + (n + 4) * ha
  have hK0 : a * (3 * e1 * e3 + e1 ^ 2 * e2 - 4 * e2 ^ 2) = 0 := by
    linear_combination -e1 * h3 + 2 * e2 * h2 - e1 * e2 * h1
  have hK := (mul_eq_zero.1 hK0).resolve_left ha
  set t := g ^ n
  simp only [pow_add] at F2 F1 F0
  refine alg g t e1 e2 e3 (horder 1 one_pos ∘ by simpa using id) (pow_ne_zero _ hg) hg ?_ ?_ ?_
    ?_ ?_ ?_ hK
  · rw [← pow_add]; exact horder _ (by omega)
  · rw [← pow_add]; exact horder _ (by omega)
  · rw [← pow_add]; exact horder _ (by omega)
  · linear_combination F2
  · linear_combination F1
  · linear_combination F0

end OMA.P334644

theorem OMA.solution : type_of% @OMA.S_mo_334644.main := by
  intro K _ _ g hg horder d m hd hm hmd
  exact OMA.P334644.mainP g hg horder d m hd hm hmd
