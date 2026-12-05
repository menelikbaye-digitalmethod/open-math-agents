import OMAStatements.S_mo_416255
import Mathlib

open OMA.S_mo_416255 in
theorem OMA.mo416255_a (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) (hm : 1 ≤ m) : 1 - q ^ m ≠ 0 := by
  have : q ^ m < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  linarith

open OMA.S_mo_416255 in
theorem OMA.mo416255_qint (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) (hm : 1 ≤ m) : qint q m ≠ 0 := by
  unfold qint
  exact div_ne_zero (OMA.mo416255_a q hq0 hq1 m hm) (by linarith)

open OMA.S_mo_416255 in
theorem OMA.mo416255_qfact (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) : qfact q m ≠ 0 := by
  unfold qfact
  rw [Finset.prod_ne_zero_iff]
  intro l hl
  exact OMA.mo416255_qint q hq0 hq1 l (Finset.mem_Icc.mp hl).1

open OMA.S_mo_416255 in
theorem OMA.mo416255_phi (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : phi q n ≠ 0 := by
  unfold phi
  rw [Finset.prod_ne_zero_iff]
  intro m _
  exact OMA.mo416255_qfact q hq0 hq1 m

open OMA.S_mo_416255 in
theorem OMA.mo416255_qfact_succ (q : ℝ) (m : ℕ) : qfact q (m + 1) = qfact q m * qint q (m + 1) := by
  unfold qfact
  rw [Finset.prod_Icc_succ_top (by omega)]

open OMA.S_mo_416255 in
theorem OMA.mo416255_tele (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (c : ℕ) : ∀ r : ℕ,
    ∏ i ∈ Finset.Icc 1 r, (1 - q ^ (i + c + 1)) / (1 - q ^ (i + c)) =
      (1 - q ^ (r + c + 1)) / (1 - q ^ (c + 1)) := by
  intro r
  induction r with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (show 1 > 0 by omega), Finset.prod_empty, zero_add]
    rw [div_self (OMA.mo416255_a q hq0 hq1 (c + 1) (by omega))]
  | succ r ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have h1 := OMA.mo416255_a q hq0 hq1 (c + 1) (by omega)
    have h2 := OMA.mo416255_a q hq0 hq1 (r + 1 + c) (by omega)
    have e : r + 1 + c = r + c + 1 := by omega
    rw [e] at h2 ⊢
    field_simp

open OMA.S_mo_416255 in
theorem OMA.mo416255_G (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (r t : ℕ) : ∀ s : ℕ,
    ∏ i ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s, (1 - q ^ (i + j + t)) / (1 - q ^ (i + j + t - 1)) =
      qfact q (r + s + t) * qfact q t / (qfact q (r + t) * qfact q (s + t)) := by
  intro s
  induction s with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (show 1 > 0 by omega), Finset.prod_empty,
      Finset.prod_const_one, add_zero, zero_add]
    have h1 := OMA.mo416255_qfact q hq0 hq1 (r + t)
    have h2 := OMA.mo416255_qfact q hq0 hq1 t
    field_simp
  | succ s ih =>
    have hstep : ∀ i ∈ Finset.Icc 1 r,
        ∏ j ∈ Finset.Icc 1 (s + 1), (1 - q ^ (i + j + t)) / (1 - q ^ (i + j + t - 1)) =
        (∏ j ∈ Finset.Icc 1 s, (1 - q ^ (i + j + t)) / (1 - q ^ (i + j + t - 1))) *
          ((1 - q ^ (i + (s + t) + 1)) / (1 - q ^ (i + (s + t)))) := by
      intro i _
      rw [Finset.prod_Icc_succ_top (by omega)]
      have e1 : i + (s + 1) + t = i + (s + t) + 1 := by omega
      have e2 : i + (s + 1) + t - 1 = i + (s + t) := by omega
      rw [e2, e1]
    rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib, ih, OMA.mo416255_tele q hq0 hq1 (s + t) r]
    have e3 : r + (s + 1) + t = (r + s + t) + 1 := by omega
    have e4 : s + 1 + t = (s + t) + 1 := by omega
    rw [e3, e4, OMA.mo416255_qfact_succ, OMA.mo416255_qfact_succ]
    have h1 := OMA.mo416255_qfact q hq0 hq1 (r + t)
    have h2 := OMA.mo416255_qfact q hq0 hq1 (s + t)
    have h3 := OMA.mo416255_qint q hq0 hq1 (s + t + 1) (by omega)
    have h4 := OMA.mo416255_a q hq0 hq1 (s + t + 1) (by omega)
    have hq : (1 : ℝ) - q ≠ 0 := by linarith
    have e5 : r + (s + t) + 1 = r + s + t + 1 := by omega
    rw [e5]
    unfold qint at h3 ⊢
    field_simp

open OMA.S_mo_416255 in
theorem OMA.solution : type_of% @OMA.S_mo_416255.main := by
  intro q hq0 hq1 r s t
  induction t with
  | zero =>
    unfold box
    simp only [Finset.Icc_eq_empty_of_lt (show 1 > 0 by omega), Finset.prod_empty,
      Finset.prod_const_one, add_zero]
    unfold phi
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    have h1 := OMA.mo416255_phi q hq0 hq1 (r + s)
    have h2 := OMA.mo416255_phi q hq0 hq1 r
    have h3 := OMA.mo416255_phi q hq0 hq1 s
    unfold phi at h1 h2 h3
    field_simp
  | succ t ih =>
    have hstep : box q r s (t + 1) = box q r s t *
        ∏ i ∈ Finset.Icc 1 r, ∏ j ∈ Finset.Icc 1 s, (1 - q ^ (i + j + t)) / (1 - q ^ (i + j + t - 1)) := by
      unfold box
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      rw [Finset.prod_Icc_succ_top (by omega)]
      have e1 : i + j + (t + 1) - 1 = i + j + t := by omega
      have e2 : i + j + (t + 1) - 2 = i + j + t - 1 := by
        have := (Finset.mem_Icc.mp hi).1
        omega
      rw [e1, e2]
    rw [hstep, ih, OMA.mo416255_G q hq0 hq1 r t s]
    have e3 : r + s + (t + 1) = (r + s + t) + 1 := by omega
    have e4 : r + (t + 1) = (r + t) + 1 := by omega
    have e5 : s + (t + 1) = (s + t) + 1 := by omega
    rw [e3, e4, e5]
    unfold phi
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 := OMA.mo416255_phi q hq0 hq1 (r + s)
    have h2 := OMA.mo416255_phi q hq0 hq1 (r + t)
    have h3 := OMA.mo416255_phi q hq0 hq1 (s + t)
    have h4 := OMA.mo416255_qfact q hq0 hq1 (r + t)
    have h5 := OMA.mo416255_qfact q hq0 hq1 (s + t)
    unfold phi at h1 h2 h3
    field_simp
