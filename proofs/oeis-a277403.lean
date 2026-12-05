import OMAStatements.S_oeis_a277403

namespace OMA.P_oeis_a277403

open PowerSeries Finset

private def IsH (F : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, coeff n F = (z : ℚ) / (n.factorial : ℚ)

private lemma IsH.mul {F G : PowerSeries ℚ} (hF : IsH F) (hG : IsH G) : IsH (F * G) := fun n => by
  choose a ha using hF; choose b hb using hG
  refine ⟨∑ k ∈ range (n + 1), (n.choose k : ℤ) * a k * b (n - k), ?_⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i F * coeff j G),
    Int.cast_sum, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [ha k, hb (n - k)]; push_cast; rw [Nat.cast_choose ℚ hkn]; field_simp

private lemma IsH.of_deriv {F : PowerSeries ℚ} (h0 : coeff 0 F = 0) (hd : IsH (derivative ℚ F)) :
    IsH F := fun n => by
  cases n with
  | zero => exact ⟨0, by simp [h0]⟩
  | succ n =>
    obtain ⟨a, ha⟩ := hd n; rw [coeff_derivative] at ha
    refine ⟨a, ?_⟩
    rw [Nat.factorial_succ]; push_cast
    apply mul_right_cancel₀ (by positivity : ((n : ℚ) + 1) ≠ 0)
    rw [ha]; field_simp

private lemma IsH.div_pow {F : PowerSeries ℚ} (hF : IsH F) (h0 : coeff 0 F = 0) :
    ∀ m : ℕ, IsH ((1 / (m.factorial : ℚ)) • F ^ m)
  | 0 => fun n => ⟨if n = 0 then 1 else 0, by
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_smul, coeff_one]
      split_ifs with h <;> simp [h]⟩
  | m + 1 => by
    apply IsH.of_deriv
    · rw [coeff_smul, smul_eq_mul, coeff_zero_eq_constantCoeff, map_pow,
        ← coeff_zero_eq_constantCoeff, h0, zero_pow (Nat.succ_ne_zero m), mul_zero]
    · have hd : derivative ℚ ((1 / ((m + 1).factorial : ℚ)) • F ^ (m + 1)) =
          ((1 / (m.factorial : ℚ)) • F ^ m) * derivative ℚ F := by
        change (derivative ℚ).toLinearMap _ = _
        rw [map_smul]
        change (1 / ((m + 1).factorial : ℚ)) • derivative ℚ (F ^ (m + 1)) = _
        rw [derivative_pow, Nat.add_sub_cancel, ← smul_mul_assoc]
        congr 1; ext k
        rw [coeff_smul, coeff_smul, ← nsmul_eq_mul, map_nsmul, smul_eq_mul, smul_eq_mul,
          nsmul_eq_mul, Nat.factorial_succ]
        push_cast; field_simp
      rw [hd]
      exact (hF.div_pow h0 m).mul fun k => by
        obtain ⟨a, ha⟩ := hF (k + 1)
        exact ⟨a, by rw [coeff_derivative, ha, Nat.factorial_succ]; push_cast; field_simp⟩

private def a0 : ℕ → ℤ
  | 1 => 1
  | 2 => 2
  | _ => 0

private theorem main_proved : type_of% @OMA.S_oeis_a277403.main := by
  intro a A I hA ha0 hI0 hI' hsubst
  let A0 : PowerSeries ℚ := X + X ^ 2
  let I0 : PowerSeries ℚ := C (1 / 2 : ℚ) * X ^ 2 + C (1 / 3 : ℚ) * X ^ 3
  let G : PowerSeries ℚ := X - I
  let G0 : PowerSeries ℚ := X - I0
  let J : PowerSeries ℚ := I - I0
  have hI_H : IsH I := IsH.of_deriv (by rw [coeff_zero_eq_constantCoeff, hI0]) (by
    rw [hI']; exact fun n => ⟨a n, by simp [hA]⟩)
  have hG_H : IsH G := fun n => by
    obtain ⟨u, hu⟩ := hI_H n
    exact ⟨(if n = 1 then 1 else 0) - u, by
      rw [map_sub, coeff_X, hu]; split_ifs with h <;> simp [h]; ring⟩
  have h2GG0_H : IsH (2 + G + G0) := fun n => by
    obtain ⟨u, hu⟩ := hG_H n
    have hC2 : (2 : PowerSeries ℚ) = C 2 := (map_ofNat C 2).symm
    have h2 : coeff n (2 + G + G0) = coeff n G + coeff n (C 2 + X - I0) := by
      dsimp only [G0]; rw [hC2]; simp only [map_add, map_sub]; ring
    rw [h2, hu]
    match n with
    | 0 => exact ⟨u + 2, by simp [I0]⟩
    | 1 => exact ⟨u + 1, by simp [I0]⟩
    | 2 => exact ⟨u - 1, by simp [I0, coeff_X, Nat.factorial]; ring⟩
    | 3 => exact ⟨u - 2, by simp [I0, coeff_X, Nat.factorial]; ring⟩
    | n + 4 => exact ⟨u, by simp [I0, coeff_X, coeff_X_pow]⟩
  have hG0c : coeff 0 G = 0 := by simp [G, coeff_zero_eq_constantCoeff, hI0]
  have hG1c : coeff 1 G = 1 := by
    have h0 := congrArg (coeff 0) hI'; rw [coeff_derivative] at h0
    simp [G, show coeff 1 I = 0 by simpa [hA, ha0] using h0]
  have hGs : HasSubst G := HasSubst.of_constantCoeff_zero (by
    change constantCoeff G = 0; rw [← coeff_zero_eq_constantCoeff, hG0c])
  obtain ⟨U, hGU⟩ : X ∣ G := by
    rw [← pow_one (X : PowerSeries ℚ), X_pow_dvd_iff]
    intro m hm; rw [show m = 0 by omega]; exact hG0c
  have hU0 : coeff 0 U = 1 := by
    have := congrArg (coeff 1) hGU; rw [coeff_succ_X_mul, hG1c] at this; exact this.symm
  have hGk_lt (k n : ℕ) (h : n < k) : coeff n (G ^ k) = 0 := by
    rw [hGU, mul_pow, coeff_X_pow_mul', if_neg (by omega)]
  have hGk_self (k : ℕ) : coeff k (G ^ k) = 1 := by
    rw [hGU, mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, hU0, one_pow]
  have hA0_c (k : ℕ) : coeff k A0 = (a0 k : ℚ) / (k.factorial : ℚ) := by
    match k with
    | 0 => simp [A0, a0]
    | 1 => simp [A0, a0]
    | 2 => simp [A0, a0, coeff_X, Nat.factorial]
    | k + 3 => simp [A0, a0, coeff_X, coeff_X_pow]
  have hI0' : derivative ℚ I0 = A0 := by
    ext n; rw [coeff_derivative]
    match n with
    | 0 => simp [I0, A0]
    | 1 => simp [I0, A0]; norm_num
    | 2 => simp [I0, A0, coeff_X]; norm_num
    | n + 3 => simp [I0, A0, coeff_X, coeff_X_pow]
  have hmodel (n : ℕ) : ∃ z : ℤ, coeff n (G0 + G0 ^ 2 - (X + I0)) = ((10 * z : ℤ) : ℚ) / (n.factorial : ℚ) := by
    have hexp : G0 + G0 ^ 2 - (X + I0) =
        C (-5 / 3 : ℚ) * X ^ 3 + C (-5 / 12 : ℚ) * X ^ 4 + C (1 / 3 : ℚ) * X ^ 5 + C (1 / 9 : ℚ) * X ^ 6 := by
      have hpoly (b c : ℚ) :
          (X - (C b * X ^ 2 + C c * X ^ 3)) + (X - (C b * X ^ 2 + C c * X ^ 3)) ^ 2 -
            (X + (C b * X ^ 2 + C c * X ^ 3)) =
          C (1 - 2 * b) * X ^ 2 + C (-2 * b - 2 * c) * X ^ 3 + C (b ^ 2 - 2 * c) * X ^ 4 +
            C (2 * b * c) * X ^ 5 + C (c ^ 2) * X ^ 6 := by
        simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]; ring
      dsimp only [G0, I0]; rw [hpoly]; norm_num
    rw [hexp]
    match n with
    | 0 | 1 | 2 => exact ⟨0, by simp [coeff_X_pow]⟩
    | 3 => exact ⟨-1, by simp [coeff_X_pow, Nat.factorial]; norm_num⟩
    | 4 => exact ⟨-1, by simp [coeff_X_pow, Nat.factorial]; norm_num⟩
    | 5 => exact ⟨4, by simp [coeff_X_pow, Nat.factorial]; norm_num⟩
    | 6 => exact ⟨8, by simp [coeff_X_pow, Nat.factorial]; norm_num⟩
    | n + 7 => exact ⟨0, by simp [coeff_X_pow]⟩
  have hmain : ∀ n : ℕ, (10 : ℤ) ∣ a n - a0 n := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [ha0, a0]
      | succ m =>
        have hJ (k : ℕ) (hk : k ≤ m + 1) : ∃ z : ℤ, coeff k J = ((10 * z : ℤ) : ℚ) / (k.factorial : ℚ) := by
          cases k with
          | zero => exact ⟨0, by simp [J, I0, coeff_zero_eq_constantCoeff, hI0]⟩
          | succ r =>
            obtain ⟨d, hd⟩ := ih r (by omega)
            refine ⟨d, ?_⟩
            have hder := congrArg (coeff r) (show derivative ℚ J = A - A0 by
              rw [show J = I - I0 from rfl, map_sub, hI', hI0'])
            rw [coeff_derivative] at hder
            conv_rhs at hder => rw [map_sub, hA, coeff_mk, hA0_c r]
            rw [Nat.factorial_succ]; push_cast
            apply mul_right_cancel₀ (by positivity : ((r : ℚ) + 1) ≠ 0)
            rw [hder, ← sub_div, ← Int.cast_sub, hd]; push_cast; field_simp
        have hsub := congrArg (coeff (m + 1)) hsubst
        rw [coeff_subst' hGs, finsum_eq_sum_of_support_subset _ (s := range (m + 2))] at hsub
        · have hA0_sum : ∑ k ∈ range (m + 2), ((a0 k : ℚ) / (k.factorial : ℚ)) * coeff (m + 1) (G ^ k) =
              coeff (m + 1) (G + G ^ 2) := by
            rw [map_add]
            cases m with
            | zero => simp [sum_range_succ, a0, hGk_lt 2 1 (by omega)]
            | succ m =>
              rw [sum_range_succ', sum_range_succ', sum_range_succ',
                sum_eq_zero fun k _ => by simp [a0]]
              norm_num [a0, Nat.factorial]; ring
          have hsplit : ∑ k ∈ range (m + 2), coeff k A • coeff (m + 1) (G ^ k) =
              coeff (m + 1) (G + G ^ 2) + ((a (m + 1) - a0 (m + 1) : ℤ) : ℚ) / ((m + 1).factorial : ℚ) +
              ∑ k ∈ range (m + 1), ((a k - a0 k : ℤ) : ℚ) * coeff (m + 1) ((1 / (k.factorial : ℚ)) • G ^ k) := by
            rw [← hA0_sum]
            conv_lhs => rw [sum_range_succ, hA, coeff_mk, hGk_self (m + 1), smul_eq_mul, mul_one]
            conv_rhs => rw [sum_range_succ, hGk_self (m + 1), mul_one]
            have hrest : ∑ k ∈ range (m + 1), ((a k : ℚ) / (k.factorial : ℚ)) * coeff (m + 1) (G ^ k) =
                (∑ k ∈ range (m + 1), ((a0 k : ℚ) / (k.factorial : ℚ)) * coeff (m + 1) (G ^ k)) +
                ∑ k ∈ range (m + 1), ((a k - a0 k : ℤ) : ℚ) * coeff (m + 1) ((1 / (k.factorial : ℚ)) • G ^ k) := by
              rw [← sum_add_distrib]
              exact sum_congr rfl fun k _ => by rw [coeff_smul, smul_eq_mul]; push_cast; ring
            simp only [coeff_mk, smul_eq_mul] at hrest ⊢
            rw [hrest]; push_cast; ring
          rw [hsplit] at hsub
          have hdiff : (G + G ^ 2) - (X + I) = (G0 + G0 ^ 2 - (X + I0)) - J * (2 + G + G0) := by
            dsimp only [G, G0, J]; ring
          obtain ⟨z1, hz1⟩ := hmodel (m + 1)
          have hz2_ex : ∃ z2 : ℤ, coeff (m + 1) (J * (2 + G + G0)) =
              ((10 * z2 : ℤ) : ℚ) / ((m + 1).factorial : ℚ) := by
            choose jc hjc using hJ; choose bc hbc using h2GG0_H
            refine ⟨∑ k ∈ range (m + 2), ((m + 1).choose k : ℤ) *
              (if hk : k ≤ m + 1 then jc k hk else 0) * bc (m + 1 - k), ?_⟩
            rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (f := fun i j => coeff i J * coeff j (2 + G + G0)), Int.cast_mul, Int.cast_sum,
              mul_sum, sum_div]
            refine sum_congr rfl fun k hk => ?_
            have hkm : k ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
            rw [dif_pos hkm, hjc k hkm, hbc (m + 1 - k)]; push_cast
            rw [Nat.cast_choose ℚ hkm]; field_simp
          obtain ⟨z2, hz2⟩ := hz2_ex
          have hz3_ex : ∃ z3 : ℤ,
              ∑ k ∈ range (m + 1), ((a k - a0 k : ℤ) : ℚ) * coeff (m + 1) ((1 / (k.factorial : ℚ)) • G ^ k) =
                ((10 * z3 : ℤ) : ℚ) / ((m + 1).factorial : ℚ) := by
            choose d hd using fun k (hk : k ≤ m) => ih k (by omega)
            choose w hw using fun k => hG_H.div_pow hG0c k (m + 1)
            refine ⟨∑ k ∈ range (m + 1), (if hk : k ≤ m then d k hk else 0) * w k, ?_⟩
            rw [Int.cast_mul, Int.cast_sum, mul_sum, sum_div]
            refine sum_congr rfl fun k hk => ?_
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
            rw [dif_pos hkm, hd k hkm, hw k]; push_cast; ring
          obtain ⟨z3, hz3⟩ := hz3_ex
          have hgd := congrArg (coeff (m + 1)) hdiff
          rw [map_sub, map_sub, hz1, hz2] at hgd
          refine ⟨z2 - z1 - z3, ?_⟩
          have hq : ((a (m + 1) - a0 (m + 1) : ℤ) : ℚ) / ((m + 1).factorial : ℚ) =
              ((10 * (z2 - z1 - z3) : ℤ) : ℚ) / ((m + 1).factorial : ℚ) := by
            push_cast at hsub hgd hz3 ⊢; linear_combination hsub - hgd - hz3
          exact_mod_cast (div_left_inj' (by positivity : ((m + 1).factorial : ℚ) ≠ 0)).mp hq
        · intro k hk
          simp only [Function.mem_support, ne_eq] at hk
          by_contra hnot
          simp only [mem_coe, mem_range, not_lt] at hnot
          exact hk (by rw [hGk_lt k (m + 1) (by omega), smul_zero])
  intro n hn
  have h := hmain n
  have ha0n : a0 n = 0 := by match n with | 0 | 1 | 2 => omega | n + 3 => rfl
  rwa [ha0n, sub_zero] at h

end OMA.P_oeis_a277403

theorem OMA.solution : type_of% @OMA.S_oeis_a277403.main :=
  OMA.P_oeis_a277403.main_proved
