import OMAStatements.S_arxiv_2402_17021
import Mathlib

open OMA.S_arxiv_2402_17021 in
theorem OMA.pair_lemma (q x y P Q : ℝ) (hq1 : q < 1) (hx : 0 < x) (hy : 0 ≤ y)
    (hP : 0 < P) (hQ0 : 0 < Q) (hQ1 : Q < 1) :
    (kappa 1 q x y = P ∧ kappa (-1) q x y = -Q) ↔
    (x = (1 - q) / ((1 - Q) * (1 + P)) ∧ y = P * Q * (1 - q) / ((1 - Q) * (1 + P))) := by
  have hrad : 0 ≤ (1 - q - x + y) ^ 2 + 4 * x * y := by positivity
  have hR := Real.sq_sqrt hrad
  have hRnn := Real.sqrt_nonneg ((1 - q - x + y) ^ 2 + 4 * x * y)
  have hD : 0 < (1 - Q) * (1 + P) := by
    apply mul_pos <;> linarith
  have hx2 : (2 * x) ≠ 0 := by positivity
  unfold kappa
  simp only [one_mul, neg_one_mul]
  set R := Real.sqrt ((1 - q - x + y) ^ 2 + 4 * x * y) with hRdef
  constructor
  · rintro ⟨h1, h2⟩
    rw [div_eq_iff hx2] at h1 h2
    have hRe : R = x * (P + Q) := by linarith
    have hse : 1 - q - x + y = x * (P - Q) := by linarith
    have hy' : y = x * P * Q := by
      have : (x * (P + Q)) ^ 2 = (x * (P - Q)) ^ 2 + 4 * x * y := by
        rw [← hRe, hR, hse]
      have h4 : 4 * x * (y - x * P * Q) = 0 := by nlinarith
      have : y - x * P * Q = 0 := by
        rcases mul_eq_zero.mp h4 with h | h
        · exfalso; nlinarith
        · exact h
      linarith
    have hxe : x * ((1 - Q) * (1 + P)) = 1 - q := by
      rw [hy'] at hse; nlinarith
    have hxv : x = (1 - q) / ((1 - Q) * (1 + P)) := by
      rw [eq_div_iff hD.ne']; linarith
    refine ⟨hxv, ?_⟩
    rw [hy', hxv]; field_simp
  · rintro ⟨hxv, hyv⟩
    have hxe : x * ((1 - Q) * (1 + P)) = 1 - q := by
      have hQne : 1 - Q ≠ 0 := by linarith
      have hPne : 1 + P ≠ 0 := by linarith
      rw [hxv]; field_simp
    have hy' : y = x * P * Q := by
      rw [hyv, hxv]; field_simp
    have hse : 1 - q - x + y = x * (P - Q) := by
      rw [hy']; nlinarith
    have hRe : R = x * (P + Q) := by
      rw [hRdef, hse]
      have : (x * (P - Q)) ^ 2 + 4 * x * (x * P * Q) = (x * (P + Q)) ^ 2 := by ring
      rw [hy', this]
      exact Real.sqrt_sq (by positivity)
    rw [hRe, hse]
    constructor
    · field_simp; ring
    · field_simp; ring

open OMA.S_arxiv_2402_17021 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_17021.main := by
  intro q u v w r α β γ δ hq0 hq1 _ hw hr hα hβ hγ hδ
  have hPv : 0 < q ^ v := Real.rpow_pos_of_pos hq0 v
  have hPu : 0 < q ^ u := Real.rpow_pos_of_pos hq0 u
  have hQw0 : 0 < q ^ w := Real.rpow_pos_of_pos hq0 w
  have hQr0 : 0 < q ^ r := Real.rpow_pos_of_pos hq0 r
  have hQw1 : q ^ w < 1 := Real.rpow_lt_one hq0.le hq1 hw
  have hQr1 : q ^ r < 1 := Real.rpow_lt_one hq0.le hq1 hr
  have L1 := OMA.pair_lemma q β δ (q ^ v) (q ^ w) hq1 hβ hδ hPv hQw0 hQw1
  have L2 := OMA.pair_lemma q α γ (q ^ u) (q ^ r) hq1 hα hγ hPu hQr0 hQr1
  rw [Real.rpow_add hq0, Real.rpow_add hq0]
  constructor
  · rintro ⟨a, b, c, d⟩
    obtain ⟨e1, e2⟩ := L1.mp ⟨a, b⟩
    obtain ⟨e3, e4⟩ := L2.mp ⟨c, d⟩
    exact ⟨e3, e1, e4, e2⟩
  · rintro ⟨a, b, c, d⟩
    obtain ⟨e1, e2⟩ := L1.mpr ⟨b, d⟩
    obtain ⟨e3, e4⟩ := L2.mpr ⟨a, c⟩
    exact ⟨e1, e2, e3, e4⟩
