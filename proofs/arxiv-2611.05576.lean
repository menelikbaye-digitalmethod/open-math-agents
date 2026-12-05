import OMAStatements.S_arxiv_2611_05576
import Mathlib

theorem OMA.between_of_prod_nonpos (r a b : ℝ) (hab : a ≤ b)
    (h : (r - a) * (r - b) ≤ 0) : a ≤ r ∧ r ≤ b := by
  constructor
  · by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 (lt_of_lt_of_le hc hab))]
  · by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos (sub_pos.2 (lt_of_le_of_lt hab hc)) (sub_pos.2 hc)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05576.main := by
  intro p r hp hr
  dsimp only
  have hA : 0 < 4 * p + 2 * p ^ 2 := by positivity
  have hΔ : (4 * p + 2 * p ^ 2) ^ 2 / 4 + (4 * p + 2 * p ^ 2) * p - (p ^ 4 + 2 * p ^ 3 - p ^ 2)
      = 9 * p ^ 2 + 4 * p ^ 3 := by ring
  rw [hΔ]
  set A := 4 * p + 2 * p ^ 2 with hAdef
  set B := p ^ 4 + 2 * p ^ 3 - p ^ 2 with hBdef
  set s := Real.sqrt (9 * p ^ 2 + 4 * p ^ 3) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 9 * p ^ 2 + 4 * p ^ 3 := Real.sq_sqrt (by positivity)
  have key : (r - (p + A / 2 - s)) * (r - (p + A / 2 + s)) = (r - p) ^ 2 - (A * r - B) := by
    rw [hAdef, hBdef]; ring_nf; rw [hs2]; ring
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hApB : A * p - B = p ^ 2 * (5 - p ^ 2) := by rw [hAdef, hBdef]; ring
  have hsA : s ^ 2 - A ^ 2 / 4 = A * p - B := by rw [hs2, hAdef, hBdef]; ring
  -- sqrt facts
  have fwd_sq : ∀ X : ℝ, 0 ≤ X → 0 ≤ r - p → r - p ≤ Real.sqrt X → (r - p) ^ 2 ≤ X := by
    intro X hX h1 h2
    have := Real.sq_sqrt hX
    nlinarith [Real.sqrt_nonneg X]
  have bwd_sq : ∀ X : ℝ, (r - p) ^ 2 ≤ X → r - p ≤ Real.sqrt X := by
    intro X h
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt h)
  split_ifs with hp5
  · have hp2 : p ^ 2 < 5 := by nlinarith
    have hsgt : A / 2 < s := by
      have : A ^ 2 / 4 < s ^ 2 := by nlinarith [mul_pos hp hp]
      nlinarith
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(div_le_iff₀ hA).2 (by linarith), ?_⟩
      by_cases hrp : r ≤ p
      · nlinarith
      · have := fwd_sq _ h1 (by linarith) h2
        nlinarith
    · rintro ⟨h1, h2⟩
      have h1' : B ≤ r * A := (div_le_iff₀ hA).1 h1
      refine ⟨by linarith, ?_⟩
      by_cases hrp : r ≤ p
      · linarith [Real.sqrt_nonneg (A * r - B)]
      · apply bwd_sq
        nlinarith
  · have hp2 : 5 ≤ p ^ 2 := by nlinarith
    have hsle : s ≤ A / 2 := by
      have : s ^ 2 ≤ A ^ 2 / 4 := by nlinarith [mul_pos hp hp]
      nlinarith
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hrp : r ≤ p
      · -- forces r = p, p^2 = 5
        have hle : A * r ≤ A * p := mul_le_mul_of_nonneg_left hrp hA.le
        have hBp : 0 ≤ p ^ 2 * (5 - p ^ 2) := by linarith
        have h5p : 0 ≤ 5 - p ^ 2 := by nlinarith [mul_pos hp hp]
        have hp2' : p ^ 2 = 5 := by linarith
        have hAB : A * p - B = 0 := by rw [hApB, hp2']; ring
        have hAr : A * r = A * p := by linarith
        have hreq : r = p := mul_left_cancel₀ hA.ne' hAr
        have hss : (s - A / 2) * (s + A / 2) = 0 := by nlinarith
        rcases mul_eq_zero.1 hss with h | h
        · constructor <;> linarith
        · linarith
      · have := fwd_sq _ h1 (by linarith) h2
        exact OMA.between_of_prod_nonpos r _ _ (by linarith) (by linarith)
    · rintro ⟨h1, h2⟩
      have hprod : (r - (p + A / 2 - s)) * (r - (p + A / 2 + s)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hsq : (r - p) ^ 2 ≤ A * r - B := by linarith
      exact ⟨by linarith [sq_nonneg (r - p)], bwd_sq _ hsq⟩
