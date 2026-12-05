import OMAStatements.S_mo_330862
import Mathlib

namespace OMA.W206F
open Polynomial

theorem coeff_op {K : Type} [CommRing K] (W : K[X]) (c : K) (j : ℕ) :
    (X * derivative W + C c * W).coeff j = ((j : K) + c) * W.coeff j := by
  rcases j with _ | k
  · simp
  · rw [coeff_add, coeff_X_mul, coeff_derivative, coeff_C_mul]; push_cast; ring

end OMA.W206F

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_330862.main := by
  intro p hp n hn R hsplit
  by_contra hlt0
  have hlt := not_le.mp hlt0
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 4 := ⟨p - 4, by omega⟩
  have := Fact.mk hp
  set d := R.natDegree with hd
  have hk : (k : ZMod (k + 4)) + 4 = 0 := by
    have := ZMod.natCast_self (k + 4); push_cast at this; exact this
  have e1 : k + 4 - 1 = k + 3 := by omega
  have e3 : k + 4 - 3 = k + 1 := by omega
  rw [e1, e3] at hsplit
  set Q : (ZMod (k + 4))[X] := X ^ (k + 3) - C n * X ^ (k + 1) + R with hQ
  have hn0 : n ≠ 0 := by rintro rfl; exact hn ⟨0, by simp⟩
  have hRlt : R.natDegree < k + 1 := by omega
  have h1 : (X ^ (k + 3) - C n * X ^ (k + 1) : (ZMod (k + 4))[X]).natDegree = k + 3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
    rw [natDegree_C_mul_X_pow _ _ hn0]; omega
  have hQdeg : Q.natDegree = k + 3 := by
    rw [hQ, natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; omega), h1]
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hQdeg; omega
  have hQc : ∀ j, Q.coeff j = ((if j = k + 3 then 1 else 0) - (if j = k + 1 then n else 0)
      + R.coeff j) := by
    intro j; simp only [hQ, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow]
  set D : (ZMod (k + 4))[X] := X * derivative Q + C 1 * Q with hD
  set E : (ZMod (k + 4))[X] := X * derivative D + C 3 * D with hE
  have hEc : ∀ j, E.coeff j = ((j : ZMod (k + 4)) + 3) * ((j : ZMod (k + 4)) + 1) * R.coeff j := by
    intro j
    rw [hE, OMA.W206F.coeff_op, hD, OMA.W206F.coeff_op, hQc]
    by_cases h3 : j = k + 3
    · subst h3
      simp only [if_neg (show k + 3 ≠ k + 1 by omega)]
      push_cast
      linear_combination ((k : ZMod (k + 4)) + 6) * hk
    · by_cases h4 : j = k + 1
      · subst h4
        simp only [if_neg (show k + 1 ≠ k + 3 by omega)]
        push_cast
        linear_combination (-((k : ZMod (k + 4)) + 2) * n) * hk
      · simp only [if_neg h3, if_neg h4]; ring
  have hEdeg : E.natDegree ≤ d := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hEc, coeff_eq_zero_of_natDegree_lt hj, mul_zero]
  have hcast : ∀ j : ℕ, 0 < j → j < k + 4 → (j : ZMod (k + 4)) ≠ 0 := by
    intro j hj0 hj1 h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd hj0 h
    omega
  by_cases hE0 : E = 0
  · have hR0 : R = 0 := by
      ext j
      rw [coeff_zero]
      by_cases hj : j ≤ d
      · have := congrArg (fun P => P.coeff j) hE0
        simp only [hEc, coeff_zero] at this
        have a1 : ((j : ZMod (k + 4)) + 3) ≠ 0 := by
          have := hcast (j + 3) (by omega) (by omega); push_cast at this; exact this
        have a2 : ((j : ZMod (k + 4)) + 1) ≠ 0 := by
          have := hcast (j + 1) (by omega) (by omega); push_cast at this; exact this
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h (mul_ne_zero a1 a2)
        · exact h
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hdvd : (X ^ 2 - C n : (ZMod (k + 4))[X]) ∣ Q :=
      ⟨X ^ (k + 1), by rw [hQ, hR0]; ring⟩
    have hs2 := hsplit.of_dvd hQ0 hdvd
    obtain ⟨a, ha⟩ := hs2.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
    apply hn
    refine ⟨a, ?_⟩
    simp only [eval_sub, eval_pow, eval_X, eval_C] at ha
    linear_combination -ha
  · set S : (ZMod (k + 4))[X] := X ^ 2 - C n + X ^ 2 * R with hS
    have hS0 : S ≠ 0 := by
      intro h
      have := congrArg (eval 0) h
      simp [hS] at this
      exact hn0 this
    have hF0 : E * (X * S) ^ 2 ≠ 0 :=
      mul_ne_zero hE0 (pow_ne_zero _ (mul_ne_zero X_ne_zero hS0))
    have hle : Q.roots ≤ (E * (X * S) ^ 2).roots := by
      classical
      rw [Multiset.le_iff_count]
      intro a
      rw [count_roots, count_roots]
      set m := rootMultiplicity a Q with hm
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0]; exact Nat.zero_le _
      rw [le_rootMultiplicity_iff hF0]
      have hroot : Q.IsRoot a := (rootMultiplicity_pos hQ0).mp hpos
      have hmQ : (X - C a) ^ m ∣ Q := pow_rootMultiplicity_dvd Q a
      have hmQ' : (X - C a) ^ (m - 1) ∣ Q := (pow_dvd_pow _ (Nat.sub_le m 1)).trans hmQ
      have hd1 : (X - C a) ^ (m - 1) ∣ D :=
        dvd_add (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hmQ) _)
          (dvd_mul_of_dvd_right hmQ' _)
      have hd1' : (X - C a) ^ (m - 1 - 1) ∣ D := (pow_dvd_pow _ (Nat.sub_le _ 1)).trans hd1
      have hE1 : (X - C a) ^ (m - 1 - 1) ∣ E :=
        dvd_add (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hd1) _)
          (dvd_mul_of_dvd_right hd1' _)
      have hXS : (X - C a) ∣ X * S := by
        rw [dvd_iff_isRoot, IsRoot, eval_mul, eval_X]
        by_cases ha : a = 0
        · rw [ha, zero_mul]
        · have hpow : a ^ (k + 3) = 1 := by
            have := ZMod.pow_card_sub_one_eq_one ha; rwa [e1] at this
          have hQa : eval a Q = 0 := hroot
          simp only [hQ, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hQa
          simp only [hS, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
          linear_combination a * (a ^ 2 * hQa - (a ^ 2 - n) * hpow)
      calc (X - C a) ^ m ∣ (X - C a) ^ (m - 1 - 1) * (X - C a) ^ 2 := by
            rw [← pow_add]; exact pow_dvd_pow _ (by omega)
        _ ∣ E * (X * S) ^ 2 := mul_dvd_mul hE1 (pow_dvd_pow_of_dvd hXS 2)
    have hdiv := hsplit.dvd_of_roots_le_roots hQ0 hle
    have hdeg := natDegree_le_of_dvd hdiv hF0
    have hSdeg : S.natDegree ≤ d + 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [natDegree_X_pow]; omega
        · rw [natDegree_C]; omega
      · refine (natDegree_mul_le).trans ?_
        rw [natDegree_X_pow]; omega
    have hFdeg : (E * (X * S) ^ 2).natDegree ≤ d + 2 * (1 + (d + 2)) := by
      refine (natDegree_mul_le).trans ?_
      have : ((X * S) ^ 2).natDegree ≤ 2 * (1 + (d + 2)) := by
        refine (natDegree_pow_le).trans ?_
        have : (X * S).natDegree ≤ 1 + (d + 2) := by
          refine (natDegree_mul_le).trans ?_
          rw [natDegree_X]; omega
        exact Nat.mul_le_mul_left 2 this
      omega
    rw [hQdeg] at hdeg
    omega
