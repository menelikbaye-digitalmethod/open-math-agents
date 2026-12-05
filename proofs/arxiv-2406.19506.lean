import OMAStatements.S_arxiv_2406_19506
import Mathlib
open PowerSeries OMA.S_arxiv_2406_19506

lemma myexp {R : Type*} [Ring R] (i : ℕ) (hi : i ≠ 0) :
    expandSeries i (1 - X : PowerSeries R) = 1 - X ^ i := by
  ext n
  simp only [expandSeries, coeff_mk, map_sub, coeff_one, coeff_X_pow, coeff_X]
  by_cases h : i ∣ n
  · obtain ⟨k, rfl⟩ := h
    have : i * k / i = k := Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hi)
    rw [if_pos ⟨k, rfl⟩, this]
    by_cases hk : k = 0
    · subst hk; simp [hi.symm]
    · by_cases hk1 : k = 1
      · subst hk1; simp [hi]
      · have : i * k ≠ 0 := mul_ne_zero hi hk
        have h2 : i * k ≠ i := by
          intro h; apply hk1; nlinarith [Nat.pos_of_ne_zero hi]
        simp [hk, hk1, this, h2]
  · have h0 : n ≠ 0 := by rintro rfl; exact h (dvd_zero _)
    have h2 : n ≠ i := by rintro rfl; exact h dvd_rfl
    simp [h, h0, h2]

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_19506.main := by
  intro R _ P F
  have hc : ∀ A r, constantCoeff (P.pow A r).val = 1 := fun A r => (P.pow A r).property
  have e1 : (oneSubXPow (R := R) 1 one_ne_zero).val = 1 - X := by simp [oneSubXPow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := P.pow_add (oneSubXPow (R := R) 1 one_ne_zero) (-1) 1
    rw [neg_add_cancel, P.pow_zero, P.pow_one, e1] at h
    set G := (P.pow (oneSubXPow (R := R) 1 one_ne_zero) (-1)).val with hG
    have h' : G = 1 + G * X := by
      have : G * (1 - X) = G - G * X := by rw [mul_sub, mul_one]
      rw [this] at h
      rw [h]; abel
    show G = _
    ext n
    induction n with
    | zero =>
      have := congrArg (coeff 0) h'
      simpa [coeff_zero_eq_constantCoeff] using this
    | succ n ih =>
      have := congrArg (coeff (n+1)) h'
      rw [map_add, coeff_succ_mul_X] at this
      simpa [ih] using this
  · intro a
    have hm := P.mul_pow (oneSubXPow (R := R) 1 one_ne_zero) oneAddX (-a)
    have hprod : (⟨(oneSubXPow (R := R) 1 one_ne_zero).val * oneAddX.val, by simp [(oneSubXPow (R := R) 1 one_ne_zero).property, oneAddX.property]⟩ : UnitSeries R) = oneSubXPow 2 (by norm_num) := by
      apply Subtype.ext
      simp only [oneSubXPow, oneAddX]
      simp [sub_mul, mul_add, pow_two]
    rw [hprod] at hm
    have he := P.pow_expand (oneSubXPow (R := R) 1 one_ne_zero) 2 (by norm_num) (-a)
    have e2 : (⟨expandSeries 2 (oneSubXPow (R := R) 1 one_ne_zero).val, by
        simp [expandSeries, coeff_zero_eq_constantCoeff, (oneSubXPow (R := R) 1 one_ne_zero).property]⟩ : UnitSeries R) = oneSubXPow 2 (by norm_num) := by
      apply Subtype.ext
      show expandSeries 2 (oneSubXPow (R := R) 1 one_ne_zero).val = (oneSubXPow 2 (by norm_num)).val
      rw [e1]; simpa [oneSubXPow] using myexp 2 (by norm_num)
    rw [e2] at he
    rw [he] at hm
    have h1 := congrArg (coeff 1) hm
    have h2 := P.coeff_one_add_X (-a)
    have hA := hc (oneSubXPow (R := R) 1 one_ne_zero) (-a)
    have hB := hc oneAddX (-a)
    simp only [expandSeries, coeff_mk] at h1
    rw [coeff_mul] at h1
    simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff] at h1
    rw [hA, hB, h2, one_mul, mul_one, eq_comm, neg_add_eq_zero] at h1
    exact h1.symm
  · intro a b
    show (P.pow _ (-(a+b))).val = _
    rw [neg_add, P.pow_add]
  · intro i hi a
    have he := P.pow_expand (oneSubXPow (R := R) 1 one_ne_zero) i hi a
    have e2 : (⟨expandSeries i (oneSubXPow (R := R) 1 one_ne_zero).val, by
        simp [expandSeries, coeff_zero_eq_constantCoeff, (oneSubXPow (R := R) 1 one_ne_zero).property]⟩ : UnitSeries R) = oneSubXPow i hi := by
      apply Subtype.ext
      show expandSeries i (oneSubXPow (R := R) 1 one_ne_zero).val = (oneSubXPow i hi).val
      rw [e1]; simpa [oneSubXPow] using myexp i hi
    rw [e2] at he
    exact he
