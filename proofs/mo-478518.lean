import OMAStatements.S_mo_478518
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_478518.main := by
  constructor
  · intro q hq lam hlam
    let L : ℂ := (Real.log q : ℂ)
    let P : ℂ := 2 * (Real.pi : ℂ) * Complex.I
    let a : ℂ := Complex.log lam / L
    let D : ℂ := P / L
    have hp : 0 < Real.log q := Real.log_pos hq
    have hL : L ≠ 0 := by
      dsimp [L]
      exact_mod_cast hp.ne'
    have hP : P ≠ 0 := Complex.two_pi_I_ne_zero
    have hD : D ≠ 0 := div_ne_zero hP hL
    have hDi : 0 < D.im := by
      change 0 < ((2 * (Real.pi : ℂ) * Complex.I) / (Real.log q : ℂ)).im
      rw [Complex.div_ofReal_im]
      simp [Complex.mul_im, hp, Real.pi_pos]
    have ha : Complex.exp (L * a) = lam := by
      have h : L * a = Complex.log lam := by dsimp [a]; field_simp
      rw [h, Complex.exp_log hlam]
    change (∀ s : ℂ, 1 - lam * Complex.exp (-L * s) = 0 ↔
        ∃ k : ℤ, (L / P) * (s - a) = (k : ℂ)) ∧ _
    have hf (s : ℂ) : 1 - lam * Complex.exp (-L * s) = 0 ↔
        ∃ k : ℤ, s = a + (k : ℂ) * D := by
      have hargs : L * a + -L * s = L * (a - s) := by ring
      rw [sub_eq_zero, ← ha, ← Complex.exp_add, hargs, eq_comm, Complex.exp_eq_one_iff]
      change (∃ k : ℤ, L * (a - s) = (k : ℂ) * P) ↔ _
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        change s = a + ((-k : ℤ) : ℂ) * (P / L)
        push_cast
        field_simp [hL]
        linear_combination -hk
      · rintro ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        change s = a + (k : ℂ) * (P / L) at hk
        field_simp [hL] at hk
        push_cast
        linear_combination -hk
    constructor
    · intro s
      rw [hf]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨k, ?_⟩
        change (L / P) * (a + (k : ℂ) * (P / L) - a) = (k : ℂ)
        field_simp [hL, hP]
        <;> ring
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        change s = a + (k : ℂ) * (P / L)
        field_simp [hP] at hk
        field_simp [hL]
        linear_combination hk
    · intro d hdi hd
      change (∀ s : ℂ, 1 - lam * Complex.exp (-L * s) = 0 ↔
        ∃ k : ℤ, s = a + (k : ℂ) * d) at hd
      obtain ⟨k, hk⟩ := (hf (a + d)).1 ((hd (a+d)).2 ⟨1, by simp⟩)
      obtain ⟨j, hj⟩ := (hd (a + D)).1 ((hf (a+D)).2 ⟨1, by simp⟩)
      have hk' : d = (k : ℂ) * D := add_left_cancel hk
      have hj' : D = (j : ℂ) * d := add_left_cancel hj
      have hkj : j * k = 1 := by
        have h : ((j : ℂ) * (k : ℂ)) * D = 1 * D := by rw [mul_assoc, ← hk', ← hj', one_mul]
        exact_mod_cast mul_right_cancel₀ hD h
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hkj with h | h
      · rw [h.2, Int.cast_one, one_mul] at hk'
        rw [hk']
        exact inv_div P L
      · rw [h.2, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hk'
        rw [hk', Complex.neg_im] at hdi
        linarith
  · intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [Polynomial.derivative_X_pow, Polynomial.smul_eq_C_mul]
      rw [Nat.succ_sub_one, pow_succ]
      ring
