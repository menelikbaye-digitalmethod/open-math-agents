import OMAStatements.S_mo_320302
import Mathlib

open OMA.S_mo_320302

private lemma lb {a b c x y : ℤ} (R : Reduced a b c) :
    (y ≠ 0 → c ≤ a * x ^ 2 - 2 * b * x * y + c * y ^ 2) ∧
    (x ≠ 0 ∨ y ≠ 0 → a ≤ a * x ^ 2 - 2 * b * x * y + c * y ^ 2) := by
  obtain ⟨ha, hac, hb1, hb2, -⟩ := R
  have h1 : 2 * b * x * y ≤ a * |x| * |y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, hb2⟩) (abs_nonneg _)) (abs_nonneg _)
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have key (u v : ℤ) (hu : 0 ≤ u) (hv : 1 ≤ v) : a ≤ a * u ^ 2 - a * u * v + a * v ^ 2 := by
    have : 1 ≤ u ^ 2 + v ^ 2 - u * v := by
      rcases eq_or_lt_of_le hu with h | h
      · subst h; nlinarith
      · nlinarith [sq_nonneg (u - v)]
    nlinarith
  refine ⟨fun hy => ?_, fun hxy => ?_⟩
  · have hv := Int.one_le_abs hy
    have := key |x| |y| (abs_nonneg _) hv
    have : 1 ≤ y ^ 2 := by rw [hy2]; nlinarith
    nlinarith
  · rcases hxy with hx | hy
    · have := key |y| |x| (abs_nonneg _) (Int.one_le_abs hx); nlinarith [sq_nonneg y]
    · have hv := Int.one_le_abs hy
      have := key |x| |y| (abs_nonneg _) hv
      have : 1 ≤ y ^ 2 := by rw [hy2]; nlinarith
      nlinarith

private lemma core {a b c a' b' c' p q r s : ℤ} (hpos : 0 < a' * c' - b' ^ 2)
    (R : Reduced a b c) (R' : Reduced a' b' c')
    (e11 : p * b + q * a = b' * p - c' * r) (e21 : r * b + s * a = a' * p - b' * r)
    (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1) :
    p * s - q * r = 1 ∧ a' ≤ a ∧ (r ≠ 0 → c' ≤ a) := by
  have hF : a' * p ^ 2 - 2 * b' * p * r + c' * r ^ 2 = (p * s - q * r) * a := by linear_combination (-p) * e21 + r * e11
  have ha := R.1; have ha' := R'.1
  have hpr : p ≠ 0 ∨ r ≠ 0 := by by_contra h; simp only [not_or, not_not] at h; rcases hdet with h' | h' <;> simp [h.1, h.2] at h'
  have hFpos : 0 < a' * p ^ 2 - 2 * b' * p * r + c' * r ^ 2 := by
    refine pos_of_mul_pos_right ?_ ha'.le
    rw [show a' * (a' * p ^ 2 - 2 * b' * p * r + c' * r ^ 2) = (a' * p - b' * r) ^ 2 + (a' * c' - b' ^ 2) * r ^ 2 by ring]
    by_cases hr : r = 0
    · subst hr
      have h0 : a' * p ≠ 0 := mul_ne_zero ha'.ne' (hpr.resolve_right (by simp))
      have := lt_of_le_of_ne (sq_nonneg (a' * p)) (Ne.symm (pow_ne_zero 2 h0)); nlinarith
    · have : 0 < r ^ 2 := by rw [← sq_abs]; exact pow_pos (abs_pos.mpr hr) 2
      nlinarith [sq_nonneg (a' * p - b' * r), mul_pos hpos this]
  have hdet1 : p * s - q * r = 1 := hdet.resolve_right fun h => by rw [h] at hF; linarith
  refine ⟨hdet1, ?_, fun hr => ?_⟩
  · have := (lb R' (x := p) (y := r)).2 hpr; rwa [hF, hdet1, one_mul] at this
  · have := (lb R' (x := p) (y := r)).1 hr; rwa [hF, hdet1, one_mul] at this

theorem OMA.solution : type_of% @OMA.S_mo_320302.main := by
  rintro d hd a b c a' b' c' h1 h2 R R' ⟨P, hP⟩
  set Q : Matrix (Fin 2) (Fin 2) ℤ := ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
  set N : Matrix (Fin 2) (Fin 2) ℤ := (P : Matrix (Fin 2) (Fin 2) ℤ)
  have hQN : Q * N = 1 := by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hPM : N * mat a b c = mat a' b' c' * N := by rw [← hP, Matrix.mul_assoc _ Q N, hQN, Matrix.mul_one]
  have hPM' : Q * mat a' b' c' = mat a b c * Q := by rw [← hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQN, Matrix.one_mul]
  have hdetN : N.det = 1 ∨ N.det = -1 := Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det N).mp (Units.isUnit P))
  have hdetQ : Q.det = 1 ∨ Q.det = -1 := Int.isUnit_iff.mp ((Matrix.isUnit_iff_isUnit_det Q).mp (Units.isUnit P⁻¹))
  rw [Matrix.det_fin_two] at hdetN hdetQ
  have E (i j : Fin 2) := congrFun (congrFun hPM i) j
  have E' (i j : Fin 2) := congrFun (congrFun hPM' i) j
  have H (i j : Fin 2) := congrFun (congrFun hQN i) j
  have e11 := E 0 0; have e21 := E 1 0; have f11 := E' 0 0; have f21 := E' 1 0; have g10 := H 1 0; have g11 := H 1 1
  simp [mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at e11 e21 f11 f21 g10 g11
  obtain ⟨hd1, hle1, hc1⟩ := core (by omega) R R' (by linear_combination e11) (by linear_combination e21) hdetN
  obtain ⟨-, hle2, hc2⟩ := core (by omega) R' R (by linear_combination f11) (by linear_combination f21) hdetQ
  have haa : a = a' := le_antisymm hle2 hle1; subst haa
  have ha := R.1
  by_cases hr : N 1 0 = 0
  · rw [hr] at e11 hd1
    have hb : b' - b = N 0 0 * N 0 1 * a := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one (by linarith : N 0 0 * N 1 1 = 1) with h | h <;> (rw [h] at e11 ⊢; linarith)
    have hk : N 0 0 * N 0 1 = 0 := by
      have := R.2.2.1; have := R.2.2.2.1; have := R'.2.2.1; have := R'.2.2.2.1
      by_contra hk; rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
    rw [hk, zero_mul] at hb
    obtain rfl : b = b' := by linarith
    exact ⟨rfl, rfl, mul_left_cancel₀ ha.ne' (by linarith)⟩
  · have hr2 : Q 1 0 ≠ 0 := fun h0 => by
      rw [h0, zero_mul, zero_add] at g10 g11
      rw [(mul_eq_zero.mp g10).resolve_right hr, zero_mul] at g11; exact zero_ne_one g11
    have hcc : c = a := le_antisymm (hc2 hr2) R.2.1
    have hcc' : c' = a := le_antisymm (hc1 hr) R'.2.1
    subst hcc hcc'
    have := R.2.2.2.2 rfl; have := R'.2.2.2.2 rfl
    exact ⟨rfl, by nlinarith [sq_nonneg (b - b'), sq_nonneg (b + b')], rfl⟩
