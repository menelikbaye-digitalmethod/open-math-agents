import OMAStatements.S_mo_456779
import Mathlib

namespace Mo456779Proof

open scoped Topology BigOperators
open Filter Complex Metric Set OMA.S_mo_456779

/-! ### Section 1: Pochhammer symbols and the WZ pair -/

noncomputable def poch (x : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (x + (j : ℂ))

lemma poch_zero (x : ℂ) : poch x 0 = 1 := by
  simp [poch]

lemma poch_one (x : ℂ) : poch x 1 = x := by
  simp [poch]

lemma poch_succ (x : ℂ) (n : ℕ) : poch x (n + 1) = poch x n * (x + (n : ℂ)) := by
  simp [poch, Finset.prod_range_succ]

lemma poch_succ_left (x : ℂ) (n : ℕ) : poch x (n + 1) = x * poch (x + 1) n := by
  simp only [poch, Finset.prod_range_succ']
  push_cast
  have : ∀ j : ℕ, x + ((j : ℂ) + 1) = x + 1 + (j : ℂ) := fun j => by ring
  simp [this, mul_comm]

lemma poch_add (x : ℂ) (m n : ℕ) : poch x (m + n) = poch x m * poch (x + (m : ℂ)) n := by
  induction n with
  | zero => simp [poch_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, poch_succ, ih, poch_succ]
    push_cast
    ring

lemma poch_add_three_left (x : ℂ) (n : ℕ) :
    poch x (n + 3) = x * (x + 1) * (x + 2) * poch (x + 3) n := by
  have h1 := poch_add x 3 n
  rw [add_comm] at h1
  rw [h1]
  have h3 : poch x 3 = x * (x + 1) * (x + 2) := by
    simp [poch, Finset.prod_range_succ]
  rw [h3]
  simp only [Nat.cast_ofNat]

lemma poch_ne_zero {x : ℂ} {n : ℕ} (h : ∀ j < n, x + (j : ℂ) ≠ 0) : poch x n ≠ 0 := by
  rw [poch, Finset.prod_ne_zero_iff]
  intro j hj
  exact h j (Finset.mem_range.mp hj)

noncomputable def B (k : ℕ) (a b : ℂ) : ℂ :=
  poch (-1 / 2) (2 * k + 2) * poch (1 + 3 * a) k * poch (1 + 3 * b) k /
    (2 * poch (1 + 3 * (a + b)) (2 * k + 1) * poch (1 / 2 + a) (k + 1) *
      poch (1 / 2 + b) (k + 1) * 9 ^ (k + 1))

noncomputable def T (k : ℕ) (a b : ℂ) : ℂ :=
  -(8 * (k : ℂ) + 5 + 6 * (a + b)) * B k a b

noncomputable def R (a b : ℂ) : ℂ :=
  (1 + 3 * (a + b)) * (2 + 3 * (a + b)) * (3 + 3 * (a + b)) * (1 / 2 + a) /
    ((1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a) * (1 / 2 + (a + b)))

noncomputable def W (k : ℕ) (a b : ℂ) : ℂ :=
  -18 * R a b * ((k : ℂ) + 1 / 2 + b) * ((k : ℂ) + 1 + 2 * a + b) /
    (2 * (k : ℂ) + 2 + 3 * (a + b)) * B k a b

noncomputable def Q (a b : ℂ) : ℂ :=
  -(1 / 4) * (3 + 3 * (a + b)) * (1 + 2 * a + b) /
    ((1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a) * (1 / 2 + (a + b)))

lemma B_symm (k : ℕ) (a b : ℂ) : B k a b = B k b a := by
  simp only [B, add_comm a b]
  ring

lemma T_symm (k : ℕ) (a b : ℂ) : T k a b = T k b a := by
  simp only [T, B_symm, add_comm a b]

lemma B_succ_eq (k : ℕ) (a b : ℂ) :
    B (k + 1) a b =
      (2 * (k : ℂ) + 3 / 2) * (2 * (k : ℂ) + 5 / 2) * ((k : ℂ) + 1 + 3 * a) *
        ((k : ℂ) + 1 + 3 * b) /
      (9 * (2 * (k : ℂ) + 2 + 3 * (a + b)) * (2 * (k : ℂ) + 3 + 3 * (a + b)) *
        ((k : ℂ) + 3 / 2 + a) * ((k : ℂ) + 3 / 2 + b)) * B k a b := by
  unfold B
  have h1 : poch (-1 / 2) (2 * (k + 1) + 2) =
      poch (-1 / 2) (2 * k + 2) * (2 * (k : ℂ) + 3 / 2) * (2 * (k : ℂ) + 5 / 2) := by
    have : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
    rw [this, poch_succ, poch_succ]; push_cast; ring
  have h2 : poch (1 + 3 * a) (k + 1) = poch (1 + 3 * a) k * ((k : ℂ) + 1 + 3 * a) := by
    rw [poch_succ]; ring
  have h3 : poch (1 + 3 * b) (k + 1) = poch (1 + 3 * b) k * ((k : ℂ) + 1 + 3 * b) := by
    rw [poch_succ]; ring
  have h4 : poch (1 + 3 * (a + b)) (2 * (k + 1) + 1) =
      poch (1 + 3 * (a + b)) (2 * k + 1) * (2 * (k : ℂ) + 2 + 3 * (a + b)) *
        (2 * (k : ℂ) + 3 + 3 * (a + b)) := by
    have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [this, poch_succ, poch_succ]; push_cast; ring
  have h5 : poch (1 / 2 + a) (k + 1 + 1) = poch (1 / 2 + a) (k + 1) * ((k : ℂ) + 3 / 2 + a) := by
    rw [poch_succ]; push_cast; ring
  have h6 : poch (1 / 2 + b) (k + 1 + 1) = poch (1 / 2 + b) (k + 1) * ((k : ℂ) + 3 / 2 + b) := by
    rw [poch_succ]; push_cast; ring
  have h7 : (9 : ℂ) ^ (k + 1 + 1) = 9 ^ (k + 1) * 9 := by rw [pow_succ]
  rw [h1, h2, h3, h4, h5, h6, h7, div_mul_div_comm]
  congr 1 <;> ring

lemma B_shift_a (k : ℕ) (a b : ℂ)
    (ha1 : 1 + 3 * a ≠ 0) (ha2 : 2 + 3 * a ≠ 0) (ha3 : 3 + 3 * a ≠ 0)
    (hs01 : 1 + 3 * (a + b) ≠ 0) (hs02 : 2 + 3 * (a + b) ≠ 0) (hs03 : 3 + 3 * (a + b) ≠ 0)
    (ha0 : 1 / 2 + a ≠ 0) :
    B k (a + 1) b =
      ((k : ℂ) + 1 + 3 * a) * ((k : ℂ) + 2 + 3 * a) * ((k : ℂ) + 3 + 3 * a) *
        (1 + 3 * (a + b)) * (2 + 3 * (a + b)) * (3 + 3 * (a + b)) * (1 / 2 + a) /
      ((1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a) *
        (2 * (k : ℂ) + 2 + 3 * (a + b)) * (2 * (k : ℂ) + 3 + 3 * (a + b)) *
        (2 * (k : ℂ) + 4 + 3 * (a + b)) * ((k : ℂ) + 3 / 2 + a)) * B k a b := by
  unfold B
  have h1 : poch (1 + 3 * (a + 1)) k =
      poch (1 + 3 * a) k * ((k : ℂ) + 1 + 3 * a) * ((k : ℂ) + 2 + 3 * a) *
        ((k : ℂ) + 3 + 3 * a) / ((1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero ha1 ha2) ha3)]
    have hl := poch_add_three_left (1 + 3 * a) k
    have hr : poch (1 + 3 * a) (k + 3) =
        poch (1 + 3 * a) k * ((k : ℂ) + 1 + 3 * a) * ((k : ℂ) + 2 + 3 * a) *
          ((k : ℂ) + 3 + 3 * a) := by
      rw [show k + 3 = k + 1 + 1 + 1 by omega, poch_succ, poch_succ, poch_succ]
      push_cast; ring
    have heq : 1 + 3 * a + 3 = 1 + 3 * (a + 1) := by ring
    rw [heq] at hl
    calc poch (1 + 3 * (a + 1)) k * ((1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a))
        = (1 + 3 * a) * (1 + 3 * a + 1) * (1 + 3 * a + 2) * poch (1 + 3 * (a + 1)) k := by ring
      _ = poch (1 + 3 * a) (k + 3) := hl.symm
      _ = _ := hr
  have h2 : poch (1 + 3 * (a + 1 + b)) (2 * k + 1) =
      poch (1 + 3 * (a + b)) (2 * k + 1) *
        (2 * (k : ℂ) + 2 + 3 * (a + b)) * (2 * (k : ℂ) + 3 + 3 * (a + b)) *
        (2 * (k : ℂ) + 4 + 3 * (a + b)) /
      ((1 + 3 * (a + b)) * (2 + 3 * (a + b)) * (3 + 3 * (a + b))) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hs01 hs02) hs03)]
    have hl := poch_add_three_left (1 + 3 * (a + b)) (2 * k + 1)
    have hr : poch (1 + 3 * (a + b)) (2 * k + 1 + 3) =
        poch (1 + 3 * (a + b)) (2 * k + 1) *
          (2 * (k : ℂ) + 2 + 3 * (a + b)) * (2 * (k : ℂ) + 3 + 3 * (a + b)) *
          (2 * (k : ℂ) + 4 + 3 * (a + b)) := by
      rw [show 2 * k + 1 + 3 = (2 * k + 1) + 1 + 1 + 1 by omega, poch_succ, poch_succ, poch_succ]
      push_cast; ring
    have heq : 1 + 3 * (a + b) + 3 = 1 + 3 * (a + 1 + b) := by ring
    rw [heq] at hl
    calc poch (1 + 3 * (a + 1 + b)) (2 * k + 1) *
            ((1 + 3 * (a + b)) * (2 + 3 * (a + b)) * (3 + 3 * (a + b)))
        = (1 + 3 * (a + b)) * (1 + 3 * (a + b) + 1) * (1 + 3 * (a + b) + 2) *
            poch (1 + 3 * (a + 1 + b)) (2 * k + 1) := by ring
      _ = poch (1 + 3 * (a + b)) (2 * k + 1 + 3) := hl.symm
      _ = _ := hr
  have h3 : poch (1 / 2 + (a + 1)) (k + 1) =
      poch (1 / 2 + a) (k + 1) * ((k : ℂ) + 3 / 2 + a) / (1 / 2 + a) := by
    rw [eq_div_iff ha0]
    have hl := poch_succ_left (1 / 2 + a) (k + 1)
    have hr := poch_succ (1 / 2 + a) (k + 1)
    have heq : 1 / 2 + a + 1 = 1 / 2 + (a + 1) := by ring
    rw [heq] at hl
    calc poch (1 / 2 + (a + 1)) (k + 1) * (1 / 2 + a)
        = (1 / 2 + a) * poch (1 / 2 + (a + 1)) (k + 1) := by ring
      _ = poch (1 / 2 + a) (k + 1 + 1) := hl.symm
      _ = _ := by rw [hr]; push_cast; ring
  rw [h1, h2, h3]
  set P1 := poch (-1 / 2) (2 * k + 2)
  set P2 := poch (1 + 3 * a) k
  set P3 := poch (1 + 3 * b) k
  set Q1 := poch (1 + 3 * (a + b)) (2 * k + 1)
  set Q2 := poch (1 / 2 + a) (k + 1)
  set Q3 := poch (1 / 2 + b) (k + 1)
  set Q4 := (9 : ℂ) ^ (k + 1)
  set A := (1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a)
  set S0 := (1 + 3 * (a + b)) * (2 + 3 * (a + b)) * (3 + 3 * (a + b))
  set H0 := (1 / 2 + a)
  set N1 := ((k : ℂ) + 1 + 3 * a) * ((k : ℂ) + 2 + 3 * a) * ((k : ℂ) + 3 + 3 * a)
  set D1 := (2 * (k : ℂ) + 2 + 3 * (a + b)) * (2 * (k : ℂ) + 3 + 3 * (a + b)) *
      (2 * (k : ℂ) + 4 + 3 * (a + b))
  set D2 := (k : ℂ) + 3 / 2 + a
  have hL : P1 * (P2 * ((k : ℂ) + 1 + 3 * a) * ((k : ℂ) + 2 + 3 * a) * ((k : ℂ) + 3 + 3 * a) / A) * P3 /
      (2 * (Q1 * (2 * (k : ℂ) + 2 + 3 * (a + b)) * (2 * (k : ℂ) + 3 + 3 * (a + b)) *
        (2 * (k : ℂ) + 4 + 3 * (a + b)) / S0) * (Q2 * D2 / H0) * Q3 * Q4) =
      (P1 * P2 * P3 * N1 * S0 * H0) / (2 * Q1 * Q2 * Q3 * Q4 * A * D1 * D2) := by
    have hnum : P1 * (P2 * ((k : ℂ) + 1 + 3 * a) * ((k : ℂ) + 2 + 3 * a) * ((k : ℂ) + 3 + 3 * a) / A) * P3 =
        (P1 * P2 * P3 * N1) / A := by
      simp only [N1]; ring
    have hden : 2 * (Q1 * (2 * (k : ℂ) + 2 + 3 * (a + b)) * (2 * (k : ℂ) + 3 + 3 * (a + b)) *
        (2 * (k : ℂ) + 4 + 3 * (a + b)) / S0) * (Q2 * D2 / H0) * Q3 * Q4 =
        (2 * Q1 * Q2 * Q3 * Q4 * D1 * D2) / (S0 * H0) := by
      simp only [D1]; ring
    rw [hnum, hden, div_div_div_eq]
    congr 1 <;> ring
  rw [hL, div_mul_div_comm]
  congr 1 <;> simp only [N1, S0, H0, A, D1, D2] <;> ring

lemma WZ_step (k : ℕ) (a b : ℂ)
    (ha1 : 1 + 3 * a ≠ 0) (ha2 : 2 + 3 * a ≠ 0) (ha3 : 3 + 3 * a ≠ 0)
    (hs01 : 1 + 3 * (a + b) ≠ 0) (hs02 : 2 + 3 * (a + b) ≠ 0) (hs03 : 3 + 3 * (a + b) ≠ 0)
    (ha0 : 1 / 2 + a ≠ 0) (hs_half : 1 / 2 + (a + b) ≠ 0)
    (hs1 : 2 * (k : ℂ) + 2 + 3 * (a + b) ≠ 0)
    (hs2 : 2 * (k : ℂ) + 3 + 3 * (a + b) ≠ 0)
    (hs3 : 2 * (k : ℂ) + 4 + 3 * (a + b) ≠ 0)
    (hak : (k : ℂ) + 3 / 2 + a ≠ 0)
    (hbk : (k : ℂ) + 3 / 2 + b ≠ 0) :
    T k (a + 1) b - R a b * T k a b = W (k + 1) a b - W k a b := by
  unfold T W
  rw [B_shift_a k a b ha1 ha2 ha3 hs01 hs02 hs03 ha0, B_succ_eq k a b]
  set s : ℂ := a + b
  set K : ℂ := (k : ℂ)
  set D : ℂ := (2 * K + 2 + 3 * s) * (2 * K + 3 + 3 * s) * (2 * K + 4 + 3 * s) * (K + 3 / 2 + a)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hs1 hs2) hs3) hak
  have hshift :
      ((K + 1 + 3 * a) * (K + 2 + 3 * a) * (K + 3 + 3 * a) *
        (1 + 3 * s) * (2 + 3 * s) * (3 + 3 * s) * (1 / 2 + a) /
      ((1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a) *
        (2 * K + 2 + 3 * s) * (2 * K + 3 + 3 * s) * (2 * K + 4 + 3 * s) * (K + 3 / 2 + a))) =
      R a b * ((1 / 2 + s) * (K + 1 + 3 * a) * (K + 2 + 3 * a) * (K + 3 + 3 * a) / D) := by
    unfold R
    simp only [s, D]
    rw [div_mul_div_comm]
    have hnum : (1 + 3 * (a + b)) * (2 + 3 * (a + b)) * (3 + 3 * (a + b)) * (1 / 2 + a) *
        ((1 / 2 + (a + b)) * (K + 1 + 3 * a) * (K + 2 + 3 * a) * (K + 3 + 3 * a)) =
        ((K + 1 + 3 * a) * (K + 2 + 3 * a) * (K + 3 + 3 * a) *
          (1 + 3 * (a + b)) * (2 + 3 * (a + b)) * (3 + 3 * (a + b)) * (1 / 2 + a)) *
          (1 / 2 + (a + b)) := by ring
    have hden : (1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a) * (1 / 2 + (a + b)) *
        ((2 * K + 2 + 3 * (a + b)) * (2 * K + 3 + 3 * (a + b)) * (2 * K + 4 + 3 * (a + b)) *
          (K + 3 / 2 + a)) =
        ((1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a) *
          (2 * K + 2 + 3 * (a + b)) * (2 * K + 3 + 3 * (a + b)) * (2 * K + 4 + 3 * (a + b)) *
          (K + 3 / 2 + a)) * (1 / 2 + (a + b)) := by ring
    rw [hnum, hden, mul_div_mul_right _ _ hs_half]
  have hW1 :
      (-18 * R a b * (((k + 1 : ℕ) : ℂ) + 1 / 2 + b) * (((k + 1 : ℕ) : ℂ) + 1 + 2 * a + b) /
        (2 * ((k + 1 : ℕ) : ℂ) + 2 + 3 * s)) *
      ((2 * K + 3 / 2) * (2 * K + 5 / 2) * (K + 1 + 3 * a) * (K + 1 + 3 * b) /
        (9 * (2 * K + 2 + 3 * s) * (2 * K + 3 + 3 * s) * (K + 3 / 2 + a) * (K + 3 / 2 + b))) =
      R a b * (-2 * (K + 2 + 2 * a + b) * (2 * K + 3 / 2) * (2 * K + 5 / 2) *
        (K + 1 + 3 * a) * (K + 1 + 3 * b) / D) := by
    push_cast
    rw [div_mul_div_comm]
    have hnum : -18 * R a b * (K + 1 + 1 / 2 + b) * (K + 1 + 1 + 2 * a + b) *
        ((2 * K + 3 / 2) * (2 * K + 5 / 2) * (K + 1 + 3 * a) * (K + 1 + 3 * b)) =
        (R a b * (-2 * (K + 2 + 2 * a + b) * (2 * K + 3 / 2) * (2 * K + 5 / 2) *
          (K + 1 + 3 * a) * (K + 1 + 3 * b))) * (9 * (K + 3 / 2 + b)) := by ring
    have hden : (2 * (K + 1) + 2 + 3 * s) *
        (9 * (2 * K + 2 + 3 * s) * (2 * K + 3 + 3 * s) * (K + 3 / 2 + a) * (K + 3 / 2 + b)) =
        D * (9 * (K + 3 / 2 + b)) := by simp only [D]; ring
    rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero (by norm_num) hbk), mul_div_assoc]
  have hW0 :
      (-18 * R a b * (K + 1 / 2 + b) * (K + 1 + 2 * a + b) / (2 * K + 2 + 3 * s)) =
      R a b * (-18 * (K + 1 / 2 + b) * (K + 1 + 2 * a + b) *
        (2 * K + 3 + 3 * s) * (2 * K + 4 + 3 * s) * (K + 3 / 2 + a) / D) := by
    have hfac : (2 * K + 3 + 3 * s) * (2 * K + 4 + 3 * s) * (K + 3 / 2 + a) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs2 hs3) hak
    have hden : D = (2 * K + 2 + 3 * s) * ((2 * K + 3 + 3 * s) * (2 * K + 4 + 3 * s) * (K + 3 / 2 + a)) := by
      simp only [D]; ring
    have hnum : R a b * (-18 * (K + 1 / 2 + b) * (K + 1 + 2 * a + b) *
        (2 * K + 3 + 3 * s) * (2 * K + 4 + 3 * s) * (K + 3 / 2 + a)) =
        (-18 * R a b * (K + 1 / 2 + b) * (K + 1 + 2 * a + b)) *
        ((2 * K + 3 + 3 * s) * (2 * K + 4 + 3 * s) * (K + 3 / 2 + a)) := by ring
    rw [← mul_div_assoc, hnum, hden, mul_div_mul_right _ _ hfac]
  have hpoly :
      -(8 * K + 5 + 6 * (a + 1 + b)) * ((1 / 2 + s) * (K + 1 + 3 * a) * (K + 2 + 3 * a) * (K + 3 + 3 * a)) +
      (8 * K + 5 + 6 * s) * D =
      (-2 * (K + 2 + 2 * a + b) * (2 * K + 3 / 2) * (2 * K + 5 / 2) * (K + 1 + 3 * a) * (K + 1 + 3 * b)) -
      (-18 * (K + 1 / 2 + b) * (K + 1 + 2 * a + b) *
        (2 * K + 3 + 3 * s) * (2 * K + 4 + 3 * s) * (K + 3 / 2 + a)) := by
    simp only [D, s]
    ring
  have hdiv :
      -(8 * K + 5 + 6 * (a + 1 + b)) * ((1 / 2 + s) * (K + 1 + 3 * a) * (K + 2 + 3 * a) * (K + 3 + 3 * a) / D) -
      (-(8 * K + 5 + 6 * s)) =
      (-2 * (K + 2 + 2 * a + b) * (2 * K + 3 / 2) * (2 * K + 5 / 2) * (K + 1 + 3 * a) * (K + 1 + 3 * b) / D) -
      (-18 * (K + 1 / 2 + b) * (K + 1 + 2 * a + b) *
        (2 * K + 3 + 3 * s) * (2 * K + 4 + 3 * s) * (K + 3 / 2 + a) / D) := by
    apply mul_right_cancel₀ hD
    rw [sub_mul, sub_mul, mul_assoc, div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD]
    linear_combination hpoly
  have hgoal_lhs :
      -(8 * K + 5 + 6 * (a + 1 + b)) *
        (((K + 1 + 3 * a) * (K + 2 + 3 * a) * (K + 3 + 3 * a) *
          (1 + 3 * s) * (2 + 3 * s) * (3 + 3 * s) * (1 / 2 + a) /
        ((1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a) *
          (2 * K + 2 + 3 * s) * (2 * K + 3 + 3 * s) * (2 * K + 4 + 3 * s) * (K + 3 / 2 + a))) * B k a b) -
      R a b * (-(8 * K + 5 + 6 * s) * B k a b) =
      R a b * B k a b *
        (-(8 * K + 5 + 6 * (a + 1 + b)) *
          ((1 / 2 + s) * (K + 1 + 3 * a) * (K + 2 + 3 * a) * (K + 3 + 3 * a) / D) -
        (-(8 * K + 5 + 6 * s))) := by
    rw [hshift]; ring
  have hgoal_rhs :
      (-18 * R a b * (((k + 1 : ℕ) : ℂ) + 1 / 2 + b) * (((k + 1 : ℕ) : ℂ) + 1 + 2 * a + b) /
        (2 * ((k + 1 : ℕ) : ℂ) + 2 + 3 * s)) *
        (((2 * K + 3 / 2) * (2 * K + 5 / 2) * (K + 1 + 3 * a) * (K + 1 + 3 * b) /
        (9 * (2 * K + 2 + 3 * s) * (2 * K + 3 + 3 * s) * (K + 3 / 2 + a) * (K + 3 / 2 + b))) * B k a b) -
      (-18 * R a b * (K + 1 / 2 + b) * (K + 1 + 2 * a + b) / (2 * K + 2 + 3 * s)) * B k a b =
      R a b * B k a b *
        ((-2 * (K + 2 + 2 * a + b) * (2 * K + 3 / 2) * (2 * K + 5 / 2) *
          (K + 1 + 3 * a) * (K + 1 + 3 * b) / D) -
        (-18 * (K + 1 / 2 + b) * (K + 1 + 2 * a + b) *
          (2 * K + 3 + 3 * s) * (2 * K + 4 + 3 * s) * (K + 3 / 2 + a) / D)) := by
    rw [← mul_assoc, hW1, hW0]; ring
  exact hgoal_lhs.trans ((congrArg (R a b * B k a b * ·) hdiv).trans hgoal_rhs.symm)

lemma neg_W_zero (a b : ℂ)
    (hs01 : 1 + 3 * (a + b) ≠ 0) (hs02 : 2 + 3 * (a + b) ≠ 0)
    (ha0 : 1 / 2 + a ≠ 0) (hb0 : 1 / 2 + b ≠ 0) :
    -W 0 a b = Q a b := by
  unfold W Q R B
  have hp2 : poch (-1 / 2) 2 = -(1 / 4 : ℂ) := by
    simp [poch, Finset.prod_range_succ]; ring
  simp only [Nat.cast_zero, mul_zero, zero_add, poch_zero, poch_one, hp2, pow_one]
  set s : ℂ := a + b
  set A : ℂ := (1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a) * (1 / 2 + s)
  have hC : (1 + 3 * s) * (2 + 3 * s) * (1 / 2 + a) * (1 / 2 + b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hs01 hs02) ha0) hb0
  have hL : -(-18 * ((1 + 3 * s) * (2 + 3 * s) * (3 + 3 * s) * (1 / 2 + a) / A) *
      (1 / 2 + b) * (1 + 2 * a + b) / (2 + 3 * s)) =
      (18 * (1 + 3 * s) * (2 + 3 * s) * (3 + 3 * s) * (1 / 2 + a) * (1 / 2 + b) * (1 + 2 * a + b)) /
      (A * (2 + 3 * s)) := by
    rw [← neg_div, neg_mul, neg_mul, neg_mul, neg_neg, mul_div_assoc', div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_div]
    congr 1; ring
  have h1 : -(-18 * ((1 + 3 * s) * (2 + 3 * s) * (3 + 3 * s) * (1 / 2 + a) / A) *
      (1 / 2 + b) * (1 + 2 * a + b) / (2 + 3 * s) *
      (-(1 / 4) * 1 * 1 / (2 * (1 + 3 * s) * (1 / 2 + a) * (1 / 2 + b) * 9))) =
      (-(1 / 4) * (3 + 3 * s) * (1 + 2 * a + b) *
        ((1 + 3 * s) * (2 + 3 * s) * (1 / 2 + a) * (1 / 2 + b))) /
      (A * ((1 + 3 * s) * (2 + 3 * s) * (1 / 2 + a) * (1 / 2 + b))) := by
    rw [← neg_mul, hL, div_mul_div_comm]
    have hnum : (18 * (1 + 3 * s) * (2 + 3 * s) * (3 + 3 * s) * (1 / 2 + a) * (1 / 2 + b) * (1 + 2 * a + b)) *
        (-(1 / 4) * 1 * 1) =
        (-(1 / 4) * (3 + 3 * s) * (1 + 2 * a + b) *
          ((1 + 3 * s) * (2 + 3 * s) * (1 / 2 + a) * (1 / 2 + b))) * 18 := by ring
    have hden : A * (2 + 3 * s) * (2 * (1 + 3 * s) * (1 / 2 + a) * (1 / 2 + b) * 9) =
        (A * ((1 + 3 * s) * (2 + 3 * s) * (1 / 2 + a) * (1 / 2 + b))) * 18 := by ring
    rw [hnum, hden, mul_div_mul_right _ _ (by norm_num : (18 : ℂ) ≠ 0)]
  rw [h1, mul_div_mul_right _ _ hC]

/-! ### Section 2: Convergence of `S a b` and the shift identity `S_shift` -/

noncomputable def S (a b : ℂ) : ℂ := ∑' k : ℕ, T k a b

lemma S_symm (a b : ℂ) : S a b = S b a := by
  simp only [S, T_symm]

/-- Ratio bound for `B k a b` at any fixed `(a, b)`. -/
lemma B_norm_geometric (a b : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖B k a b‖ ≤ C * (1 / 4 : ℝ) ^ k := by
  set r : ℕ → ℂ := fun k =>
    (2 * (k : ℂ) + 3 / 2) * (2 * (k : ℂ) + 5 / 2) * ((k : ℂ) + 1 + 3 * a) *
      ((k : ℂ) + 1 + 3 * b) /
    (9 * (2 * (k : ℂ) + 2 + 3 * (a + b)) * (2 * (k : ℂ) + 3 + 3 * (a + b)) *
      ((k : ℂ) + 3 / 2 + a) * ((k : ℂ) + 3 / 2 + b))
  have hB_rec : ∀ k : ℕ, B (k + 1) a b = r k * B k a b := fun k => B_succ_eq k a b
  have hr_tendsto : Tendsto r atTop (𝓝 (1 / 9 : ℂ)) := by
    have hinv_r : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun k : ℕ => ((k : ℂ))⁻¹) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp hinv_r
      simpa [Function.comp_def] using this
    have hlin : ∀ (c d : ℂ), Tendsto (fun k : ℕ => c + d * ((k : ℂ))⁻¹) atTop (𝓝 c) := by
      intro c d
      simpa using (tendsto_const_nhds (x := c)).add (tendsto_const_nhds (x := d) |>.mul hinv)
    have hnum : Tendsto (fun k : ℕ =>
        (2 + (3 / 2) * ((k : ℂ))⁻¹) * (2 + (5 / 2) * ((k : ℂ))⁻¹) *
        (1 + (1 + 3 * a) * ((k : ℂ))⁻¹) * (1 + (1 + 3 * b) * ((k : ℂ))⁻¹)) atTop (𝓝 4) := by
      have := (((hlin 2 (3 / 2)).mul (hlin 2 (5 / 2))).mul (hlin 1 (1 + 3 * a))).mul (hlin 1 (1 + 3 * b))
      convert this using 1; norm_num
    have hden : Tendsto (fun k : ℕ =>
        9 * (2 + (2 + 3 * (a + b)) * ((k : ℂ))⁻¹) * (2 + (3 + 3 * (a + b)) * ((k : ℂ))⁻¹) *
        (1 + (3 / 2 + a) * ((k : ℂ))⁻¹) * (1 + (3 / 2 + b) * ((k : ℂ))⁻¹)) atTop (𝓝 36) := by
      have := ((((tendsto_const_nhds (x := (9 : ℂ))).mul (hlin 2 (2 + 3 * (a + b)))).mul
        (hlin 2 (3 + 3 * (a + b)))).mul (hlin 1 (3 / 2 + a))).mul (hlin 1 (3 / 2 + b))
      convert this using 1; norm_num
    have hdiv : Tendsto (fun k : ℕ =>
        ((2 + (3 / 2) * ((k : ℂ))⁻¹) * (2 + (5 / 2) * ((k : ℂ))⁻¹) *
          (1 + (1 + 3 * a) * ((k : ℂ))⁻¹) * (1 + (1 + 3 * b) * ((k : ℂ))⁻¹)) /
        (9 * (2 + (2 + 3 * (a + b)) * ((k : ℂ))⁻¹) * (2 + (3 + 3 * (a + b)) * ((k : ℂ))⁻¹) *
          (1 + (3 / 2 + a) * ((k : ℂ))⁻¹) * (1 + (3 / 2 + b) * ((k : ℂ))⁻¹)))
        atTop (𝓝 (4 / 36 : ℂ)) :=
      hnum.div hden (by norm_num)
    have h436 : (4 / 36 : ℂ) = 1 / 9 := by norm_num
    rw [h436] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    simp only [r]
    have hmul : ∀ u v : ℂ, u + v * (k : ℂ)⁻¹ = (u * (k : ℂ) + v) / (k : ℂ) := by
      intro u v; field_simp [hk0]
    simp_rw [hmul]
    have hk4 : (k : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 hk0
    field_simp [hk0, hk4]
    ring
  have hr_ev : ∀ᶠ k in atTop, ‖r k‖ ≤ (1 / 4 : ℝ) := by
    have hnorm := hr_tendsto.norm
    have hlt : ‖(1 / 9 : ℂ)‖ < (1 / 4 : ℝ) := by norm_num
    exact (hnorm.eventually (ge_mem_nhds hlt)).mono fun k hk => hk
  rw [Filter.eventually_atTop] at hr_ev
  obtain ⟨N, hN⟩ := hr_ev
  let f : ℕ → ℝ := fun k => ‖B k a b‖ * 4 ^ k
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  let C : ℝ := (Finset.range (N + 1)).sup' hne f
  have hC0 : 0 ≤ C := by
    have hmem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ N)
    exact le_trans (by positivity : (0 : ℝ) ≤ f 0) (Finset.le_sup' f hmem)
  refine ⟨C, hC0, fun k => ?_⟩
  by_cases hk : k ≤ N
  · have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hle : f k ≤ C := Finset.le_sup' f hmem
    have h4 : (0 : ℝ) < 4 ^ k := by positivity
    calc ‖B k a b‖ = f k / 4 ^ k := by simp [f, mul_div_cancel_right₀ _ h4.ne']
      _ ≤ C / 4 ^ k := div_le_div_of_nonneg_right hle h4.le
      _ = C * (1 / 4 : ℝ) ^ k := by rw [one_div, inv_pow, div_eq_mul_inv]
  · push Not at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = N + m := ⟨k - N, by omega⟩
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
        have hleN : ‖B N a b‖ ≤ C * (1 / 4 : ℝ) ^ N := by
          have hle : f N ≤ C := Finset.le_sup' f hmem
          have h4 : (0 : ℝ) < 4 ^ N := by positivity
          calc ‖B N a b‖ = f N / 4 ^ N := by simp [f, mul_div_cancel_right₀ _ h4.ne']
            _ ≤ C / 4 ^ N := div_le_div_of_nonneg_right hle h4.le
            _ = C * (1 / 4 : ℝ) ^ N := by rw [one_div, inv_pow, div_eq_mul_inv]
        rw [Nat.add_zero] at *
        rw [hB_rec N, norm_mul]
        calc ‖r N‖ * ‖B N a b‖ ≤ (1 / 4) * (C * (1 / 4) ^ N) :=
              mul_le_mul (hN N le_rfl) hleN (norm_nonneg _) (by positivity)
          _ = C * (1 / 4) ^ (N + 1) := by rw [pow_succ]; ring
      · have ih' := ih (by omega)
        rw [show N + (m + 1) = (N + m) + 1 by omega, hB_rec (N + m), norm_mul]
        calc ‖r (N + m)‖ * ‖B (N + m) a b‖ ≤ (1 / 4) * (C * (1 / 4) ^ (N + m)) :=
              mul_le_mul (hN (N + m) (by omega)) ih' (norm_nonneg _) (by positivity)
          _ = C * (1 / 4) ^ (N + m + 1) := by rw [pow_succ]; ring

lemma summable_T (a b : ℂ) : Summable (fun k => T k a b) := by
  obtain ⟨C, hC0, hB⟩ := B_norm_geometric a b
  have hbound : ∀ k : ℕ, ‖T k a b‖ ≤ (8 + 5 + 6 * ‖a + b‖) * C * ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k := by
    intro k
    unfold T
    rw [norm_mul, norm_neg]
    have hlin : ‖8 * (k : ℂ) + 5 + 6 * (a + b)‖ ≤ (8 + 5 + 6 * ‖a + b‖) * ((k : ℝ) + 1) := by
      have h1 : ‖8 * (k : ℂ) + 5 + 6 * (a + b)‖ ≤ 8 * (k : ℝ) + 5 + 6 * ‖a + b‖ := by
        calc ‖8 * (k : ℂ) + 5 + 6 * (a + b)‖
            ≤ ‖8 * (k : ℂ) + 5‖ + ‖6 * (a + b)‖ := norm_add_le _ _
          _ ≤ ‖8 * (k : ℂ)‖ + ‖(5 : ℂ)‖ + ‖6 * (a + b)‖ := by gcongr; exact norm_add_le _ _
          _ = 8 * (k : ℝ) + 5 + 6 * ‖a + b‖ := by simp
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hab : 0 ≤ ‖a + b‖ := norm_nonneg _
      nlinarith
    calc ‖8 * (k : ℂ) + 5 + 6 * (a + b)‖ * ‖B k a b‖
        ≤ ((8 + 5 + 6 * ‖a + b‖) * ((k : ℝ) + 1)) * (C * (1 / 4 : ℝ) ^ k) :=
          mul_le_mul hlin (hB k) (norm_nonneg _) (by positivity)
      _ = (8 + 5 + 6 * ‖a + b‖) * C * ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k := by ring
  have hsum : Summable (fun k : ℕ => ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k) := by
    have h1 : Summable (fun k : ℕ => (k : ℝ) * (1 / 4 : ℝ) ^ k) := by
      simpa [pow_one] using
        (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 4 : ℝ)) (by norm_num))
    have h2 : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [add_mul] using h1.add h2
  have hsum' : Summable (fun k : ℕ => (8 + 5 + 6 * ‖a + b‖) * C * ((k : ℝ) + 1) * (1 / 4 : ℝ) ^ k) := by
    simpa [mul_assoc] using hsum.mul_left ((8 + 5 + 6 * ‖a + b‖) * C)
  exact Summable.of_norm_bounded hsum' hbound

lemma tendsto_W_zero (a b : ℂ) : Tendsto (fun k => W k a b) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hB⟩ := B_norm_geometric a b
  have hpow : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
    have h2 : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ k) := by
      have ha' : Summable (fun k : ℕ => ((k : ℝ) ^ 2) * (1 / 4 : ℝ) ^ k) :=
        summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 4 : ℝ)) (by norm_num)
      have hb' : Summable (fun k : ℕ => (k : ℝ) * (1 / 4 : ℝ) ^ k) := by
        simpa [pow_one] using
          (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 4 : ℝ)) (by norm_num))
      have hc' : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have htot := (ha'.add (hb'.mul_left 2)).add hc'
      exact htot.congr fun k => by ring
    exact h2.tendsto_atTop_zero
  set M : ℝ := 18 * ‖R a b‖ * (1 + ‖1 / 2 + b‖) * (1 + ‖1 + 2 * a + b‖) * C
  have hlim : Tendsto (fun k : ℕ => M * (((k : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ k)) atTop (𝓝 0) := by
    simpa using hpow.const_mul M
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (Nat.ceil (‖2 + 3 * (a + b)‖) + 1)] with k hk
  have hk_ge : ‖2 + 3 * (a + b)‖ + 1 ≤ (k : ℝ) := by
    have := Nat.le_ceil (‖2 + 3 * (a + b)‖)
    have hk' : (Nat.ceil (‖2 + 3 * (a + b)‖) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hden : (1 : ℝ) ≤ ‖2 * (k : ℂ) + 2 + 3 * (a + b)‖ := by
    have htri : ‖2 * (k : ℂ)‖ ≤ ‖2 * (k : ℂ) + (2 + 3 * (a + b))‖ + ‖2 + 3 * (a + b)‖ := by
      have := norm_sub_le (2 * (k : ℂ) + (2 + 3 * (a + b))) (2 + 3 * (a + b))
      simpa only [add_sub_cancel_right] using this
    have h2k : ‖2 * (k : ℂ)‖ = 2 * (k : ℝ) := by simp
    rw [show 2 * (k : ℂ) + 2 + 3 * (a + b) = 2 * (k : ℂ) + (2 + 3 * (a + b)) by ring]
    linarith
  have hnum1 : ‖(k : ℂ) + 1 / 2 + b‖ ≤ (1 + ‖1 / 2 + b‖) * ((k : ℝ) + 1) := by
    have h1 : ‖(k : ℂ) + (1 / 2 + b)‖ ≤ (k : ℝ) + ‖1 / 2 + b‖ := by
      simpa using norm_add_le (k : ℂ) (1 / 2 + b)
    rw [show (k : ℂ) + 1 / 2 + b = (k : ℂ) + (1 / 2 + b) by ring]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hb0 : 0 ≤ ‖1 / 2 + b‖ := norm_nonneg _
    nlinarith
  have hnum2 : ‖(k : ℂ) + 1 + 2 * a + b‖ ≤ (1 + ‖1 + 2 * a + b‖) * ((k : ℝ) + 1) := by
    have h1 : ‖(k : ℂ) + (1 + 2 * a + b)‖ ≤ (k : ℝ) + ‖1 + 2 * a + b‖ := by
      simpa using norm_add_le (k : ℂ) (1 + 2 * a + b)
    rw [show (k : ℂ) + 1 + 2 * a + b = (k : ℂ) + (1 + 2 * a + b) by ring]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hab0 : 0 ≤ ‖1 + 2 * a + b‖ := norm_nonneg _
    nlinarith
  unfold W
  rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_neg]
  have h18 : ‖(18 : ℂ)‖ = 18 := by norm_num
  rw [h18]
  have hdiv : 18 * ‖R a b‖ * ‖(k : ℂ) + 1 / 2 + b‖ * ‖(k : ℂ) + 1 + 2 * a + b‖ /
      ‖2 * (k : ℂ) + 2 + 3 * (a + b)‖ ≤
      18 * ‖R a b‖ * ((1 + ‖1 / 2 + b‖) * ((k : ℝ) + 1)) * ((1 + ‖1 + 2 * a + b‖) * ((k : ℝ) + 1)) := by
    calc _ ≤ 18 * ‖R a b‖ * ‖(k : ℂ) + 1 / 2 + b‖ * ‖(k : ℂ) + 1 + 2 * a + b‖ / 1 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = 18 * ‖R a b‖ * ‖(k : ℂ) + 1 / 2 + b‖ * ‖(k : ℂ) + 1 + 2 * a + b‖ := div_one _
      _ ≤ 18 * ‖R a b‖ * ((1 + ‖1 / 2 + b‖) * ((k : ℝ) + 1)) * ((1 + ‖1 + 2 * a + b‖) * ((k : ℝ) + 1)) := by
          gcongr
  calc _ ≤ (18 * ‖R a b‖ * ((1 + ‖1 / 2 + b‖) * ((k : ℝ) + 1)) * ((1 + ‖1 + 2 * a + b‖) * ((k : ℝ) + 1))) *
        (C * (1 / 4 : ℝ) ^ k) :=
        mul_le_mul hdiv (hB k) (norm_nonneg _) (by positivity)
    _ = M * (((k : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ k) := by simp only [M]; ring

theorem S_shift (a b : ℂ)
    (hs : ∀ n : ℕ, (n : ℂ) + 1 + 3 * (a + b) ≠ 0)
    (ha : ∀ n : ℕ, (n : ℂ) + 1 / 2 + a ≠ 0)
    (hb : ∀ n : ℕ, (n : ℂ) + 1 / 2 + b ≠ 0)
    (ha1 : 1 + 3 * a ≠ 0) (ha2 : 2 + 3 * a ≠ 0) (ha3 : 3 + 3 * a ≠ 0)
    (hs_half : 1 / 2 + (a + b) ≠ 0) :
    S (a + 1) b - R a b * S a b = Q a b := by
  have hsum1 : Summable (fun k => T k (a + 1) b) := summable_T (a + 1) b
  have hsum2 : Summable (fun k => T k a b) := summable_T a b
  have hdiff : HasSum (fun k => T k (a + 1) b - R a b * T k a b) (S (a + 1) b - R a b * S a b) := by
    simpa only [S] using hsum1.hasSum.sub (hsum2.hasSum.mul_left (R a b))
  have htel : HasSum (fun k => T k (a + 1) b - R a b * T k a b) (Q a b) := by
    have hstep : ∀ k, T k (a + 1) b - R a b * T k a b = W (k + 1) a b - W k a b := by
      intro k
      refine WZ_step k a b ha1 ha2 ha3 ?_ ?_ ?_ ?_ hs_half ?_ ?_ ?_ ?_ ?_
      · convert hs 0 using 1; simp
      · convert hs 1 using 1; norm_num
      · convert hs 2 using 1; norm_num
      · convert ha 0 using 1; simp
      · convert hs (2 * k + 1) using 1; push_cast; ring
      · convert hs (2 * k + 2) using 1; push_cast; ring
      · convert hs (2 * k + 3) using 1; push_cast; ring
      · convert ha (k + 1) using 1; push_cast; ring
      · convert hb (k + 1) using 1; push_cast; ring
    have hQ : -W 0 a b = Q a b := by
      refine neg_W_zero a b ?_ ?_ ?_ ?_
      · convert hs 0 using 1; simp
      · convert hs 1 using 1; norm_num
      · convert ha 0 using 1; simp
      · convert hb 0 using 1; simp
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, (T k (a + 1) b - R a b * T k a b) = W N a b - W 0 a b := by
        intro N
        simp_rw [hstep]
        exact Finset.sum_range_sub (fun k => W k a b) N
      simp_rw [hpart]
      have hw := tendsto_W_zero a b
      have hsub := hw.sub (tendsto_const_nhds (x := W 0 a b))
      simpa [zero_sub, hQ] using hsub
    · exact (hsum1.norm.add ((hsum2.mul_left (R a b)).norm)).of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => norm_sub_le _ _)
  exact hdiff.unique htel

/-! ### Section 3: Relating `B k 0 0` and `T k 0 0` to `d (k + 1)` -/

lemma choose_two_mul_succ (n : ℕ) :
    (n + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
  have hsub1 : 2 * n - n = n := by omega
  have hsub2 : 2 * (n + 1) - (n + 1) = n + 1 := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hfac : (2 * (n + 1)).factorial = (2 * n + 2) * (2 * n + 1) * (2 * n).factorial := by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfac2 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  have hpos : 0 < (n + 1) * n.factorial * n.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (n + 1) * (2 * (n + 1)).choose (n + 1) * ((n + 1) * n.factorial * n.factorial)
      = (2 * (n + 1)).choose (n + 1) * (n + 1).factorial * (n + 1).factorial := by
        rw [hfac2]; ring
    _ = (2 * (n + 1)).factorial := h2
    _ = (2 * n + 2) * (2 * n + 1) * ((2 * n).choose n * n.factorial * n.factorial) := by
        rw [hfac, h1]
    _ = 2 * (2 * n + 1) * (2 * n).choose n * ((n + 1) * n.factorial * n.factorial) := by ring

lemma B_zero_zero (k : ℕ) : -B k 0 0 = (d (k + 1) : ℂ) := by
  induction k with
  | zero =>
    unfold B d
    have hp2 : poch (-1 / 2) 2 = -(1 / 4 : ℂ) := by
      simp [poch, Finset.prod_range_succ]; ring
    simp only [Nat.zero_add, mul_zero, add_zero, poch_zero, poch_one, hp2, pow_one]
    norm_num [Nat.choose]
  | succ k ih =>
    have hB := B_succ_eq k 0 0
    have hneg : -B (k + 1) 0 0 =
        (2 * (k : ℂ) + 3 / 2) * (2 * (k : ℂ) + 5 / 2) * ((k : ℂ) + 1) * ((k : ℂ) + 1) /
        (9 * (2 * (k : ℂ) + 2) * (2 * (k : ℂ) + 3) * ((k : ℂ) + 3 / 2) * ((k : ℂ) + 3 / 2)) *
        (-B k 0 0) := by
      rw [hB]; ring
    rw [hneg, ih]
    suffices hreal :
        ((2 * (k : ℝ) + 3 / 2) * (2 * (k : ℝ) + 5 / 2) * ((k : ℝ) + 1) * ((k : ℝ) + 1) /
        (9 * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3) * ((k : ℝ) + 3 / 2) * ((k : ℝ) + 3 / 2))) *
        d (k + 1) = d (k + 2) by
      have hc := congrArg ((↑) : ℝ → ℂ) hreal
      push_cast at hc
      exact hc
    unfold d
    have hc1 : (((k + 2 : ℕ) : ℝ) * ((2 * (k + 2)).choose (k + 2) : ℝ)) =
        2 * (2 * ((k + 1 : ℕ) : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) := by
      exact_mod_cast choose_two_mul_succ (k + 1)
    have hc2a : (((2 * k + 3 : ℕ) : ℝ) * ((2 * (2 * k + 3)).choose (2 * k + 3) : ℝ)) =
        2 * (2 * ((2 * k + 2 : ℕ) : ℝ) + 1) * ((2 * (2 * k + 2)).choose (2 * k + 2) : ℝ) := by
      exact_mod_cast choose_two_mul_succ (2 * k + 2)
    have hc2b : (((2 * k + 4 : ℕ) : ℝ) * ((2 * (2 * k + 4)).choose (2 * k + 4) : ℝ)) =
        2 * (2 * ((2 * k + 3 : ℕ) : ℝ) + 1) * ((2 * (2 * k + 3)).choose (2 * k + 3) : ℝ) := by
      exact_mod_cast choose_two_mul_succ (2 * k + 3)
    have hch1_pos : (0 : ℝ) < ((2 * (k + 1)).choose (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h4_eq1 : 4 * (k + 1) = 2 * (2 * k + 2) := by omega
    have h4_eq2 : 4 * (k + 2) = 2 * (2 * k + 4) := by omega
    have h2_eq1 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h2_eq2 : 2 * (k + 2) = 2 * k + 4 := by omega
    have hch4_eq : ((4 * (k + 2)).choose (2 * (k + 2)) : ℝ) * ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 4 : ℕ) : ℝ) =
        4 * (2 * ((2 * k + 3 : ℕ) : ℝ) + 1) * (2 * ((2 * k + 2 : ℕ) : ℝ) + 1) *
        ((4 * (k + 1)).choose (2 * (k + 1)) : ℝ) := by
      rw [h4_eq2, h2_eq2, h4_eq1, h2_eq1]
      linear_combination ((2 * k + 3 : ℕ) : ℝ) * hc2b + (2 * (2 * ((2 * k + 3 : ℕ) : ℝ) + 1)) * hc2a
    have hch2_eq : ((2 * (k + 2)).choose (k + 2) : ℝ) =
        2 * (2 * ((k + 1 : ℕ) : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
      rw [eq_div_iff (by positivity)]
      linarith
    have hch4_eq' : ((4 * (k + 2)).choose (2 * (k + 2)) : ℝ) =
        4 * (2 * ((2 * k + 3 : ℕ) : ℝ) + 1) * (2 * ((2 * k + 2 : ℕ) : ℝ) + 1) *
        ((4 * (k + 1)).choose (2 * (k + 1)) : ℝ) / (((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 4 : ℕ) : ℝ)) := by
      rw [eq_div_iff (by positivity)]
      linarith
    rw [hch2_eq, hch4_eq', pow_succ]
    push_cast
    generalize ((4 * (k + 1)).choose (2 * (k + 1)) : ℝ) = C4
    generalize ((2 * (k + 1)).choose (k + 1) : ℝ) = C2 at hch1_pos ⊢
    have h41 : 4 * ((k : ℝ) + 1) - 1 = 4 * (k : ℝ) + 3 := by ring
    have h42 : 4 * ((k : ℝ) + 2) - 1 = 4 * (k : ℝ) + 7 := by ring
    rw [h41, h42]
    have hpos : ∀ x : ℝ, 0 < x → x ≠ 0 := fun _ h => h.ne'
    field_simp [hpos _ (by positivity : (0 : ℝ) < (k : ℝ) + 1),
      hpos _ (by positivity : (0 : ℝ) < (k : ℝ) + 2),
      hpos _ (by positivity : (0 : ℝ) < 4 * (k : ℝ) + 3),
      hpos _ (by positivity : (0 : ℝ) < 4 * (k : ℝ) + 7),
      hpos _ (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 3),
      hpos _ (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 4),
      hpos _ (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 2),
      hpos _ (by positivity : (0 : ℝ) < (k : ℝ) + 3 / 2),
      hpos _ (by positivity : (0 : ℝ) < (9 : ℝ) ^ (k + 1)),
      hpos _ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1) + 1),
      hch1_pos.ne']
    ring

lemma T_zero_zero (k : ℕ) :
    T k 0 0 = (((8 * ((k + 1 : ℕ) : ℝ) - 3) * d (k + 1)) : ℂ) := by
  unfold T
  have h1 : -(8 * (k : ℂ) + 5 + 6 * (0 + 0)) * B k 0 0 =
      (8 * (k : ℂ) + 5) * (-B k 0 0) := by ring
  rw [h1, B_zero_zero]
  push_cast
  ring

lemma d_nonneg (k : ℕ) : 0 ≤ d (k + 1) := by
  unfold d
  have h4 : (0 : ℝ) < 4 * ((k + 1 : ℕ) : ℝ) - 1 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  positivity

lemma d_le_pow_inv_nine (k : ℕ) : d (k + 1) ≤ (1 / 9 : ℝ) ^ (k + 1) := by
  induction k with
  | zero =>
    have hd1 : d 1 = 1 / 18 := by unfold d; norm_num [Nat.choose]
    rw [hd1]; norm_num
  | succ k ih =>
    have hrec : d (k + 2) =
        ((2 * (k : ℝ) + 3 / 2) * (2 * (k : ℝ) + 5 / 2) * ((k : ℝ) + 1) * ((k : ℝ) + 1) /
        (9 * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3) * ((k : ℝ) + 3 / 2) * ((k : ℝ) + 3 / 2))) *
        d (k + 1) := by
      have hB' := B_succ_eq k 0 0
      have hneg : -B (k + 1) 0 0 =
          (2 * (k : ℂ) + 3 / 2) * (2 * (k : ℂ) + 5 / 2) * ((k : ℂ) + 1) * ((k : ℂ) + 1) /
          (9 * (2 * (k : ℂ) + 2) * (2 * (k : ℂ) + 3) * ((k : ℂ) + 3 / 2) * ((k : ℂ) + 3 / 2)) *
          (-B k 0 0) := by rw [hB']; ring
      rw [B_zero_zero, B_zero_zero] at hneg
      exact Complex.ofReal_injective (by push_cast; exact hneg)
    have hfac : ((2 * (k : ℝ) + 3 / 2) * (2 * (k : ℝ) + 5 / 2) * ((k : ℝ) + 1) * ((k : ℝ) + 1) /
        (9 * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3) * ((k : ℝ) + 3 / 2) * ((k : ℝ) + 3 / 2))) ≤ 1 / 9 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [sq_nonneg ((k : ℝ)), sq_nonneg ((k : ℝ) ^ 2)]
    rw [hrec, pow_succ]
    calc _ ≤ (1 / 9 : ℝ) * (1 / 9 : ℝ) ^ (k + 1) :=
          mul_le_mul hfac ih (d_nonneg k) (by norm_num)
      _ = (1 / 9 : ℝ) ^ (k + 1) * (1 / 9 : ℝ) := by ring

lemma norm_B_zero_zero_le (k : ℕ) : ‖B k 0 0‖ ≤ (1 / 9 : ℝ) ^ (k + 1) := by
  rw [← norm_neg, B_zero_zero, Complex.norm_real, Real.norm_of_nonneg (d_nonneg k)]
  exact d_le_pow_inv_nine k

/-! ### Section 4: Identity (2) via `S a 0` -/

lemma B_zero_right_eq (k : ℕ) (a : ℂ) (ha : ∀ j < k, 1 + 3 * a + (j : ℂ) ≠ 0) :
    B k a 0 = B k 0 0 *
      (∏ j ∈ Finset.range (k + 1), (((k : ℂ) + 1 + (j : ℂ)) / ((k : ℂ) + 1 + (j : ℂ) + 3 * a))) *
      (∏ j ∈ Finset.range (k + 1), (((j : ℂ) + 1 / 2) / ((j : ℂ) + 1 / 2 + a))) := by
  have h1 : poch (1 + 3 * a) (2 * k + 1) = poch (1 + 3 * a) k * poch ((k : ℂ) + 1 + 3 * a) (k + 1) := by
    have := poch_add (1 + 3 * a) k (k + 1)
    rw [show k + (k + 1) = 2 * k + 1 by omega] at this
    rw [this]
    congr 2; ring
  have h2 : poch 1 (2 * k + 1) = poch 1 k * poch ((k : ℂ) + 1) (k + 1) := by
    have := poch_add 1 k (k + 1)
    rw [show k + (k + 1) = 2 * k + 1 by omega] at this
    rw [this]
    congr 2; ring
  have hpa : poch (1 + 3 * a) k ≠ 0 := poch_ne_zero ha
  have hp1 : poch (1 : ℂ) k ≠ 0 := poch_ne_zero fun j _ => by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + j).ne'
  have hpk : poch ((k : ℂ) + 1) (k + 1) ≠ 0 := poch_ne_zero fun j _ => by
    exact_mod_cast (by positivity : (0 : ℝ) < k + 1 + j).ne'
  have hp12 : poch (1 / 2 : ℂ) (k + 1) ≠ 0 := poch_ne_zero fun j _ => by
    have : (1 / 2 : ℂ) + (j : ℂ) = (((1 / 2 : ℝ) + (j : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hprod1 : ∏ j ∈ Finset.range (k + 1), (((k : ℂ) + 1 + (j : ℂ)) / ((k : ℂ) + 1 + (j : ℂ) + 3 * a)) =
      poch ((k : ℂ) + 1) (k + 1) / poch ((k : ℂ) + 1 + 3 * a) (k + 1) := by
    rw [Finset.prod_div_distrib]
    simp only [poch]
    congr 1
    refine Finset.prod_congr rfl fun j _ => by ring
  have hprod2 : ∏ j ∈ Finset.range (k + 1), (((j : ℂ) + 1 / 2) / ((j : ℂ) + 1 / 2 + a)) =
      poch (1 / 2) (k + 1) / poch (1 / 2 + a) (k + 1) := by
    rw [Finset.prod_div_distrib]
    simp only [poch]
    congr 1 <;> refine Finset.prod_congr rfl fun j _ => by ring
  rw [hprod1, hprod2]
  unfold B
  simp only [add_zero, mul_zero]
  rw [h1, h2]
  set P0 := poch (-1 / 2) (2 * k + 2)
  set P1 := poch (1 : ℂ) k
  set Pa := poch (1 + 3 * a) k
  set Qk := poch ((k : ℂ) + 1) (k + 1)
  set Qka := poch ((k : ℂ) + 1 + 3 * a) (k + 1)
  set H0 := poch (1 / 2 : ℂ) (k + 1)
  set Ha := poch (1 / 2 + a) (k + 1)
  set N9 := (9 : ℂ) ^ (k + 1)
  -- Cancel Pa on LHS and (P1, Qk, H0) on RHS
  have hL : P0 * Pa * P1 / (2 * (Pa * Qka) * Ha * H0 * N9) =
      (P0 * P1) / (2 * Qka * Ha * H0 * N9) := by
    have hnum : P0 * Pa * P1 = (P0 * P1) * Pa := by ring
    have hden : 2 * (Pa * Qka) * Ha * H0 * N9 = (2 * Qka * Ha * H0 * N9) * Pa := by ring
    rw [hnum, hden, mul_div_mul_right _ _ hpa]
  have hR : P0 * P1 * P1 / (2 * (P1 * Qk) * H0 * H0 * N9) * (Qk / Qka) * (H0 / Ha) =
      (P0 * P1) / (2 * Qka * Ha * H0 * N9) := by
    rw [div_mul_div_comm, div_mul_div_comm]
    have hnum : P0 * P1 * P1 * Qk * H0 = (P0 * P1) * (P1 * Qk * H0) := by ring
    have hden : 2 * (P1 * Qk) * H0 * H0 * N9 * Qka * Ha = (2 * Qka * Ha * H0 * N9) * (P1 * Qk * H0) := by ring
    rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero (mul_ne_zero hp1 hpk) hp12)]
  rw [hL, hR]

/-- Helper for derivative of a normalized product `∏ j ∈ s, c j / (c j + r * z)` at `z = 0`. -/
lemma hasDerivAt_prod_div_linear {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℂ) (r : ℂ)
    (hc : ∀ j ∈ s, c j ≠ 0) :
    HasDerivAt (fun z : ℂ => ∏ j ∈ s, (c j / (c j + r * z)))
      (-(∑ j ∈ s, r / c j)) 0 := by
  have hterm : ∀ j ∈ s, HasDerivAt (fun z : ℂ => c j / (c j + r * z)) (-r / c j) 0 := by
    intro j hj
    have hcj : c j ≠ 0 := hc j hj
    have hden : HasDerivAt (fun z : ℂ => c j + r * z) r 0 := by
      have h1 := (hasDerivAt_const (0 : ℂ) (c j)).fun_add ((hasDerivAt_id (0 : ℂ)).const_mul r)
      simpa using h1
    have hq := (hasDerivAt_const (0 : ℂ) (c j)).fun_div hden (by simpa using hcj)
    refine hq.congr_deriv ?_
    simp only [mul_zero, add_zero, zero_mul, zero_sub]
    have hnum : -(c j * r) = (-r) * c j := by ring
    have hden' : c j ^ 2 = c j * c j := sq (c j)
    rw [hnum, hden', mul_div_mul_right _ _ hcj]
  have hprod0 := HasDerivAt.finsetProd hterm
  have hfun : (fun z : ℂ => ∏ j ∈ s, (c j / (c j + r * z))) =
      (∏ j ∈ s, fun z : ℂ => c j / (c j + r * z)) := by
    ext z; simp [Finset.prod_apply]
  rw [hfun]
  refine hprod0.congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : ∀ i ∈ s.erase j, c i / (c i + r * 0) = 1 := by
    intro i hi
    simp [div_self (hc i (Finset.mem_of_mem_erase hi))]
  rw [Finset.prod_eq_one h1, one_smul, neg_div]

lemma S_zero_step (a : ℂ) (ha_re : -(1 / 6 : ℝ) < a.re) :
    S a 0 - S (a + 1) 0 = (1 / 2 : ℂ) * (1 / (3 * a + 1) - 1 / (3 * a + 2)) := by
  have hre_pos : ∀ c : ℝ, (1 / 2 : ℝ) ≤ c → (c : ℂ) + a ≠ 0 := by
    intro c hc h0
    have h := congrArg Complex.re h0
    simp at h
    linarith
  have hre3_pos : ∀ c : ℝ, (1 : ℝ) ≤ c → (c : ℂ) + 3 * a ≠ 0 := by
    intro c hc h0
    have h := congrArg Complex.re h0
    simp at h
    linarith
  have hshift := S_shift a 0
    (fun n => by convert hre3_pos ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) using 1; push_cast; ring)
    (fun n => by convert hre_pos ((n : ℝ) + 1 / 2) (by linarith [Nat.cast_nonneg (α := ℝ) n]) using 1; push_cast; ring)
    (fun n => by
      have : (n : ℂ) + 1 / 2 + 0 = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity))
    (by convert hre3_pos 1 le_rfl using 1; norm_num)
    (by convert hre3_pos 2 (by norm_num) using 1; norm_num)
    (by convert hre3_pos 3 (by norm_num) using 1; norm_num)
    (by convert hre_pos (1 / 2) le_rfl using 1; norm_num)
  have hR : R a 0 = 1 := by
    unfold R
    simp only [add_zero]
    have hne : (1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a) * (1 / 2 + a) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by convert hre3_pos 1 le_rfl using 1; norm_num)
        (by convert hre3_pos 2 (by norm_num) using 1; norm_num))
        (by convert hre3_pos 3 (by norm_num) using 1; norm_num))
        (by convert hre_pos (1 / 2) le_rfl using 1; norm_num)
    exact div_self hne
  have hQ : -Q a 0 = (1 / 2 : ℂ) * (1 / (3 * a + 1) - 1 / (3 * a + 2)) := by
    unfold Q
    simp only [add_zero]
    have h1 : 1 + 3 * a ≠ 0 := by convert hre3_pos 1 le_rfl using 1; norm_num
    have h2 : 2 + 3 * a ≠ 0 := by convert hre3_pos 2 (by norm_num) using 1; norm_num
    have h3 : 3 + 3 * a ≠ 0 := by convert hre3_pos 3 (by norm_num) using 1; norm_num
    have h12 : 1 / 2 + a ≠ 0 := by convert hre_pos (1 / 2) le_rfl using 1; norm_num
    have h1' : 3 * a + 1 ≠ 0 := by convert h1 using 1; ring
    have h2' : 3 * a + 2 ≠ 0 := by convert h2 using 1; ring
    have hfac : (3 + 3 * a) * (1 / 2 + a) ≠ 0 := mul_ne_zero h3 h12
    have hL : -(-(1 / 4) * (3 + 3 * a) * (1 + 2 * a) / ((1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a) * (1 / 2 + a))) =
        (1 / 2 : ℂ) / ((3 * a + 1) * (3 * a + 2)) := by
      have hnum : -(-(1 / 4) * (3 + 3 * a) * (1 + 2 * a)) = (1 / 2 : ℂ) * ((3 + 3 * a) * (1 / 2 + a)) := by ring
      have hden : (1 + 3 * a) * (2 + 3 * a) * (3 + 3 * a) * (1 / 2 + a) =
          ((3 * a + 1) * (3 * a + 2)) * ((3 + 3 * a) * (1 / 2 + a)) := by ring
      rw [← neg_div, hnum, hden, mul_div_mul_right _ _ hfac]
    rw [hL]
    have hR' : 1 / (3 * a + 1) - 1 / (3 * a + 2) = 1 / ((3 * a + 1) * (3 * a + 2)) := by
      rw [div_sub_div _ _ h1' h2']
      congr 1; ring
    rw [hR']
    ring
  rw [hR, one_mul] at hshift
  linear_combination -hshift + hQ

lemma tendsto_S_add_nat_zero (a : ℂ) (ha_re : -(1 / 6 : ℝ) < a.re) :
    Tendsto (fun N : ℕ => S (a + (N : ℂ)) 0) atTop (𝓝 0) := by
  -- For N ≥ 2, bound ‖T k (a + N) 0‖ ≤ (1/N) * M_k where M_k is summable
  let M : ℕ → ℝ := fun k => (8 * (k : ℝ) + 12 + 6 * ‖a‖) * ((k : ℝ) + 1) * (1 / 9 : ℝ) ^ (k + 1)
  have hM_sum : Summable M := by
    have h2 : Summable (fun k : ℕ => ((k : ℝ) ^ 2) * (1 / 9 : ℝ) ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 9 : ℝ)) (by norm_num)
    have h1 : Summable (fun k : ℕ => (k : ℝ) * (1 / 9 : ℝ) ^ k) := by
      simpa [pow_one] using
        (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 9 : ℝ)) (by norm_num))
    have h0 : Summable (fun k : ℕ => (1 / 9 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hcomb := ((h2.mul_left (8 / 9)).add (h1.mul_left ((20 + 6 * ‖a‖) / 9))).add
      (h0.mul_left ((12 + 6 * ‖a‖) / 9))
    exact hcomb.congr fun k => by simp only [M, pow_succ]; ring
  have hlim : Tendsto (fun N : ℕ => (∑' k, M k) / (N : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (∑' k, M k)
    simpa [div_eq_mul_inv] using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hw_re : (N : ℝ) / 2 ≤ (a + (N : ℂ)).re := by
    simp only [add_re, natCast_re]; linarith
  have hterm : ∀ k : ℕ, ‖T k (a + (N : ℂ)) 0‖ ≤ M k / (N : ℝ) := by
    intro k
    have ha_ne : ∀ j < k, 1 + 3 * (a + (N : ℂ)) + (j : ℂ) ≠ 0 := by
      intro j _ h0
      have hr := congrArg Complex.re h0
      simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re,
        zero_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) j]
    unfold T
    rw [B_zero_right_eq k (a + (N : ℂ)) ha_ne]
    simp only [add_zero, norm_mul, norm_neg, norm_prod]
    -- Bound first product by (k + 1) / N (using j = 0 factor ≤ (k+1)/N and j ≥ 1 factors ≤ 1)
    have hp1 : ∏ j ∈ Finset.range (k + 1),
        ‖((k : ℂ) + 1 + (j : ℂ)) / ((k : ℂ) + 1 + (j : ℂ) + 3 * (a + (N : ℂ)))‖ ≤ ((k : ℝ) + 1) / (N : ℝ) := by
      rw [Finset.prod_range_succ']
      have h0 : ‖((k : ℂ) + 1 + (0 : ℕ)) / ((k : ℂ) + 1 + (0 : ℕ) + 3 * (a + (N : ℂ)))‖ ≤
          ((k : ℝ) + 1) / (N : ℝ) := by
        rw [norm_div]
        have hnum : ‖(k : ℂ) + 1 + (0 : ℕ)‖ = (k : ℝ) + 1 := by
          have : (k : ℂ) + 1 + (0 : ℕ) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hden : (N : ℝ) ≤ ‖(k : ℂ) + 1 + (0 : ℕ) + 3 * (a + (N : ℂ))‖ := by
          calc (N : ℝ) ≤ ((k : ℂ) + 1 + (0 : ℕ) + 3 * (a + (N : ℂ))).re := by
                simp only [add_re, natCast_re, one_re, Nat.cast_zero, zero_re, mul_re, re_ofNat, im_ofNat,
                  zero_mul, sub_zero]
                linarith [Nat.cast_nonneg (α := ℝ) k]
            _ ≤ ‖(k : ℂ) + 1 + (0 : ℕ) + 3 * (a + (N : ℂ))‖ := Complex.re_le_norm _
        rw [hnum]
        exact div_le_div_of_nonneg_left (by positivity) hN_pos hden
      have hrest : ∏ j ∈ Finset.range k,
          ‖((k : ℂ) + 1 + ((j + 1 : ℕ) : ℂ)) / ((k : ℂ) + 1 + ((j + 1 : ℕ) : ℂ) + 3 * (a + (N : ℂ)))‖ ≤ 1 := by
        refine Finset.prod_le_one (fun j _ => norm_nonneg _) fun j _ => ?_
        rw [norm_div, div_le_one]
        · have hnum : ‖(k : ℂ) + 1 + ((j + 1 : ℕ) : ℂ)‖ = (k : ℝ) + 1 + ((j + 1 : ℕ) : ℝ) := by
            have : (k : ℂ) + 1 + ((j + 1 : ℕ) : ℂ) = (((k : ℝ) + 1 + ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
              push_cast; ring
            rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [hnum]
          calc (k : ℝ) + 1 + ((j + 1 : ℕ) : ℝ)
              ≤ ((k : ℂ) + 1 + ((j + 1 : ℕ) : ℂ) + 3 * (a + (N : ℂ))).re := by
                simp only [add_re, natCast_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
                linarith
            _ ≤ ‖(k : ℂ) + 1 + ((j + 1 : ℕ) : ℂ) + 3 * (a + (N : ℂ))‖ := Complex.re_le_norm _
        · calc (0 : ℝ) < ((k : ℂ) + 1 + ((j + 1 : ℕ) : ℂ) + 3 * (a + (N : ℂ))).re := by
                simp only [add_re, natCast_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
                linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) j]
            _ ≤ ‖(k : ℂ) + 1 + ((j + 1 : ℕ) : ℂ) + 3 * (a + (N : ℂ))‖ := Complex.re_le_norm _
      calc _ ≤ 1 * (((k : ℝ) + 1) / (N : ℝ)) :=
            mul_le_mul hrest h0 (norm_nonneg _) (by positivity)
        _ = ((k : ℝ) + 1) / (N : ℝ) := one_mul _
    -- Bound second product by 1 / N (using j = 0 factor ≤ 1/N and j ≥ 1 factors ≤ 1)
    have hp2 : ∏ j ∈ Finset.range (k + 1),
        ‖((j : ℂ) + 1 / 2) / ((j : ℂ) + 1 / 2 + (a + (N : ℂ)))‖ ≤ 1 / (N : ℝ) := by
      rw [Finset.prod_range_succ']
      have h0 : ‖((0 : ℕ) + (1 / 2 : ℂ)) / ((0 : ℕ) + (1 / 2 : ℂ) + (a + (N : ℂ)))‖ ≤ 1 / (N : ℝ) := by
        rw [norm_div]
        have hnum : ‖((0 : ℕ) : ℂ) + 1 / 2‖ = 1 / 2 := by norm_num
        have hden : (N : ℝ) / 2 ≤ ‖((0 : ℕ) : ℂ) + 1 / 2 + (a + (N : ℂ))‖ := by
          calc (N : ℝ) / 2 ≤ (((0 : ℕ) : ℂ) + 1 / 2 + (a + (N : ℂ))).re := by
                simp only [Nat.cast_zero, zero_add, add_re, div_ofNat_re, one_re, natCast_re]
                linarith
            _ ≤ ‖((0 : ℕ) : ℂ) + 1 / 2 + (a + (N : ℂ))‖ := Complex.re_le_norm _
        rw [hnum]
        calc (1 / 2 : ℝ) / ‖((0 : ℕ) : ℂ) + 1 / 2 + (a + (N : ℂ))‖
            ≤ (1 / 2 : ℝ) / ((N : ℝ) / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
          _ = 1 / (N : ℝ) := by field_simp [hN_pos.ne']
      have hrest : ∏ j ∈ Finset.range k,
          ‖(((j + 1 : ℕ) : ℂ) + 1 / 2) / (((j + 1 : ℕ) : ℂ) + 1 / 2 + (a + (N : ℂ)))‖ ≤ 1 := by
        refine Finset.prod_le_one (fun j _ => norm_nonneg _) fun j _ => ?_
        rw [norm_div, div_le_one]
        · have hnum : ‖((j + 1 : ℕ) : ℂ) + 1 / 2‖ = ((j + 1 : ℕ) : ℝ) + 1 / 2 := by
            have : ((j + 1 : ℕ) : ℂ) + 1 / 2 = ((((j + 1 : ℕ) : ℝ) + 1 / 2 : ℝ) : ℂ) := by
              push_cast; ring
            rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [hnum]
          calc ((j + 1 : ℕ) : ℝ) + 1 / 2
              ≤ (((j + 1 : ℕ) : ℂ) + 1 / 2 + (a + (N : ℂ))).re := by
                simp only [add_re, natCast_re, div_ofNat_re, one_re]
                linarith
            _ ≤ ‖((j + 1 : ℕ) : ℂ) + 1 / 2 + (a + (N : ℂ))‖ := Complex.re_le_norm _
        · calc (0 : ℝ) < (((j + 1 : ℕ) : ℂ) + 1 / 2 + (a + (N : ℂ))).re := by
                simp only [add_re, natCast_re, div_ofNat_re, one_re]
                linarith [Nat.cast_nonneg (α := ℝ) j]
            _ ≤ ‖((j + 1 : ℕ) : ℂ) + 1 / 2 + (a + (N : ℂ))‖ := Complex.re_le_norm _
      calc _ ≤ 1 * (1 / (N : ℝ)) := mul_le_mul hrest h0 (norm_nonneg _) (by positivity)
        _ = 1 / (N : ℝ) := one_mul _
    -- Bound linear factor by (8k + 12 + 6‖a‖) * N
    have hlin : ‖8 * (k : ℂ) + 5 + 6 * (a + (N : ℂ))‖ ≤ (8 * (k : ℝ) + 12 + 6 * ‖a‖) * (N : ℝ) := by
      have h1 : ‖8 * (k : ℂ) + 5 + 6 * (a + (N : ℂ))‖ ≤ 8 * (k : ℝ) + 5 + 6 * ‖a‖ + 6 * (N : ℝ) := by
        calc ‖8 * (k : ℂ) + 5 + 6 * (a + (N : ℂ))‖
            ≤ ‖8 * (k : ℂ) + 5‖ + ‖6 * (a + (N : ℂ))‖ := norm_add_le _ _
          _ ≤ ‖8 * (k : ℂ)‖ + ‖(5 : ℂ)‖ + 6 * (‖a‖ + ‖(N : ℂ)‖) := by
              gcongr
              · exact norm_add_le _ _
              · rw [norm_mul]; simp only [Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
          _ = 8 * (k : ℝ) + 5 + 6 * ‖a‖ + 6 * (N : ℝ) := by simp; ring
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
      nlinarith
    have hB0 : ‖B k 0 0‖ ≤ (1 / 9 : ℝ) ^ (k + 1) := norm_B_zero_zero_le k
    rw [← mul_assoc, ← mul_assoc]
    calc _ ≤ ((8 * (k : ℝ) + 12 + 6 * ‖a‖) * (N : ℝ)) * (1 / 9 : ℝ) ^ (k + 1) *
          (((k : ℝ) + 1) / (N : ℝ)) * (1 / (N : ℝ)) := by
          gcongr
      _ = M k / (N : ℝ) := by
          simp only [M]
          field_simp [hN_pos.ne']
  calc ‖S (a + (N : ℂ)) 0‖ = ‖∑' k, T k (a + (N : ℂ)) 0‖ := rfl
    _ ≤ ∑' k, ‖T k (a + (N : ℂ)) 0‖ := norm_tsum_le_tsum_norm (summable_T (a + (N : ℂ)) 0).norm
    _ ≤ ∑' k, (M k / (N : ℝ)) :=
        Summable.tsum_le_tsum hterm (summable_T (a + (N : ℂ)) 0).norm (hM_sum.div_const _)
    _ = (∑' k, M k) / (N : ℝ) := tsum_div_const

noncomputable def gTerm (n : ℕ) (a : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (1 / (3 * (n : ℂ) + 1 + 3 * a) - 1 / (3 * (n : ℂ) + 2 + 3 * a))

lemma gTerm_norm_le (n : ℕ) (a : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) (1 / 6)) :
    ‖gTerm n a‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [Metric.mem_ball, dist_zero_right] at ha
  have ha_re : -(1 / 6 : ℝ) < a.re := by linarith [neg_abs_le a.re, abs_re_le_norm a]
  have h1 : ((n : ℝ) + 1) / 2 ≤ ‖3 * (n : ℂ) + 1 + 3 * a‖ := by
    calc ((n : ℝ) + 1) / 2 ≤ (3 * (n : ℂ) + 1 + 3 * a).re := by
          simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re, one_re]
          linarith [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ ‖3 * (n : ℂ) + 1 + 3 * a‖ := Complex.re_le_norm _
  have h2 : (n : ℝ) + 1 ≤ ‖3 * (n : ℂ) + 2 + 3 * a‖ := by
    calc (n : ℝ) + 1 ≤ (3 * (n : ℂ) + 2 + 3 * a).re := by
          simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re, re_ofNat]
          linarith [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ ‖3 * (n : ℂ) + 2 + 3 * a‖ := Complex.re_le_norm _
  have hne1 : 3 * (n : ℂ) + 1 + 3 * a ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne2 : 3 * (n : ℂ) + 2 + 3 * a ≠ 0 := by
    intro h; rw [h, norm_zero] at h2; linarith [Nat.cast_nonneg (α := ℝ) n]
  have heq : gTerm n a = (1 / 2 : ℂ) / ((3 * (n : ℂ) + 1 + 3 * a) * (3 * (n : ℂ) + 2 + 3 * a)) := by
    unfold gTerm
    rw [div_sub_div _ _ hne1 hne2]
    have : 1 * (3 * (n : ℂ) + 2 + 3 * a) - (3 * (n : ℂ) + 1 + 3 * a) * 1 = 1 := by ring
    rw [this]; ring
  rw [heq, norm_div, norm_mul]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h12]
  calc (1 / 2 : ℝ) / (‖3 * (n : ℂ) + 1 + 3 * a‖ * ‖3 * (n : ℂ) + 2 + 3 * a‖)
      ≤ (1 / 2 : ℝ) / ((((n : ℝ) + 1) / 2) * ((n : ℝ) + 1)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
    _ = 1 / ((n : ℝ) + 1) ^ 2 := by
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [this]

lemma S_zero_eq_tsum (a : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) (1 / 6)) :
    S a 0 = ∑' n : ℕ, gTerm n a := by
  have ha_norm : ‖a‖ < 1 / 6 := by simpa [Metric.mem_ball, dist_zero_right] using ha
  have ha_re : -(1 / 6 : ℝ) < a.re := by linarith [neg_abs_le a.re, abs_re_le_norm a]
  have hsum_g : Summable (fun n : ℕ => gTerm n a) := by
    have hinv2 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
      simpa [one_div] using (summable_nat_add_iff 1).mpr h
    exact Summable.of_norm_bounded hinv2 (fun n => gTerm_norm_le n a ha)
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, gTerm n a = S a 0 - S (a + (N : ℂ)) 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep := S_zero_step (a + (N : ℂ)) (by simp; linarith [Nat.cast_nonneg (α := ℝ) N])
      have h1 : a + ((N + 1 : ℕ) : ℂ) = a + (N : ℂ) + 1 := by push_cast; ring
      have h2 : gTerm N a = (1 / 2 : ℂ) * (1 / (3 * (a + (N : ℂ)) + 1) - 1 / (3 * (a + (N : ℂ)) + 2)) := by
        unfold gTerm; congr 2 <;> ring
      rw [h1, h2]
      linear_combination -hstep
  have hhas : HasSum (fun n : ℕ => gTerm n a) (S a 0) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_g.norm]
    simp_rw [hpart]
    have hlim := tendsto_S_add_nat_zero a ha_re
    simpa [sub_zero] using (tendsto_const_nhds (x := S a 0)).sub hlim
  exact hhas.tsum_eq.symm

lemma T_zero_right_norm_le (k : ℕ) (a : ℂ) (ha : a ∈ Metric.ball (0 : ℂ) (1 / 6)) :
    ‖T k a 0‖ ≤ (8 * (k : ℝ) + 6) * (1 / 3 : ℝ) ^ (k + 1) := by
  rw [Metric.mem_ball, dist_zero_right] at ha
  have ha_ne : ∀ j < k, 1 + 3 * a + (j : ℂ) ≠ 0 := by
    intro j _ h0
    have hr := congrArg Complex.re h0
    have ha_re : -(1 / 6 : ℝ) < a.re := by linarith [neg_abs_le a.re, abs_re_le_norm a]
    simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re, zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) j]
  unfold T
  rw [B_zero_right_eq k a ha_ne]
  simp only [add_zero, norm_mul, norm_neg, norm_prod]
  have hp1 : ∏ j ∈ Finset.range (k + 1),
      ‖((k : ℂ) + 1 + (j : ℂ)) / ((k : ℂ) + 1 + (j : ℂ) + 3 * a)‖ ≤ (2 : ℝ) ^ (k + 1) := by
    calc _ ≤ ∏ _j ∈ Finset.range (k + 1), (2 : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
          rw [norm_div]
          have hnum : ‖(k : ℂ) + 1 + (j : ℂ)‖ = (k : ℝ) + 1 + (j : ℝ) := by
            have : (k : ℂ) + 1 + (j : ℂ) = (((k : ℝ) + 1 + (j : ℝ) : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hden : ((k : ℝ) + 1 + (j : ℝ)) / 2 ≤ ‖(k : ℂ) + 1 + (j : ℂ) + 3 * a‖ := by
            have ha_re : -(1 / 6 : ℝ) < a.re := by linarith [neg_abs_le a.re, abs_re_le_norm a]
            calc ((k : ℝ) + 1 + (j : ℝ)) / 2 ≤ ((k : ℂ) + 1 + (j : ℂ) + 3 * a).re := by
                  simp only [add_re, natCast_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
                  linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) j]
              _ ≤ ‖(k : ℂ) + 1 + (j : ℂ) + 3 * a‖ := Complex.re_le_norm _
          rw [hnum]
          calc ((k : ℝ) + 1 + (j : ℝ)) / ‖(k : ℂ) + 1 + (j : ℂ) + 3 * a‖
              ≤ ((k : ℝ) + 1 + (j : ℝ)) / (((k : ℝ) + 1 + (j : ℝ)) / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ = 2 := by field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 1 + (j : ℝ)).ne']
      _ = (2 : ℝ) ^ (k + 1) := by simp
  have hp2 : ∏ j ∈ Finset.range (k + 1),
      ‖((j : ℂ) + 1 / 2) / ((j : ℂ) + 1 / 2 + a)‖ ≤ (3 / 2 : ℝ) ^ (k + 1) := by
    calc _ ≤ ∏ _j ∈ Finset.range (k + 1), (3 / 2 : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
          rw [norm_div]
          have hnum : ‖(j : ℂ) + 1 / 2‖ = (j : ℝ) + 1 / 2 := by
            have : (j : ℂ) + 1 / 2 = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hden : (2 / 3 : ℝ) * ((j : ℝ) + 1 / 2) ≤ ‖(j : ℂ) + 1 / 2 + a‖ := by
            have ha_re : -(1 / 6 : ℝ) < a.re := by linarith [neg_abs_le a.re, abs_re_le_norm a]
            calc (2 / 3 : ℝ) * ((j : ℝ) + 1 / 2) ≤ ((j : ℂ) + 1 / 2 + a).re := by
                  simp only [add_re, natCast_re, div_ofNat_re, one_re]
                  linarith [Nat.cast_nonneg (α := ℝ) j]
              _ ≤ ‖(j : ℂ) + 1 / 2 + a‖ := Complex.re_le_norm _
          rw [hnum]
          calc ((j : ℝ) + 1 / 2) / ‖(j : ℂ) + 1 / 2 + a‖
              ≤ ((j : ℝ) + 1 / 2) / ((2 / 3 : ℝ) * ((j : ℝ) + 1 / 2)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ = 3 / 2 := by field_simp [(by positivity : (0 : ℝ) < (j : ℝ) + 1 / 2).ne']
      _ = (3 / 2 : ℝ) ^ (k + 1) := by rw [Finset.prod_const, Finset.card_range]
  have hlin : ‖8 * (k : ℂ) + 5 + 6 * a‖ ≤ 8 * (k : ℝ) + 6 := by
    calc ‖8 * (k : ℂ) + 5 + 6 * a‖
        ≤ ‖8 * (k : ℂ) + 5‖ + ‖6 * a‖ := norm_add_le _ _
      _ ≤ ‖8 * (k : ℂ)‖ + ‖(5 : ℂ)‖ + 6 * ‖a‖ := by
          gcongr
          · exact norm_add_le _ _
          · rw [norm_mul]; simp
      _ = 8 * (k : ℝ) + 5 + 6 * ‖a‖ := by simp
      _ ≤ 8 * (k : ℝ) + 6 := by linarith
  have hB0 := norm_B_zero_zero_le k
  rw [← mul_assoc, ← mul_assoc]
  calc _ ≤ (8 * (k : ℝ) + 6) * (1 / 9 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * (3 / 2 : ℝ) ^ (k + 1) := by
        gcongr
    _ = (8 * (k : ℝ) + 6) * (1 / 3 : ℝ) ^ (k + 1) := by
        rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
        norm_num

/-- Harmonic number identity: `∑_{j=0}^k 1/(k+1+j) = H 1 (2k+1) - H 1 k`. -/
lemma sum_shift_eq_H1_sub (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / ((k : ℝ) + 1 + (j : ℝ))) = H 1 (2 * k + 1) - H 1 k := by
  unfold H
  simp only [pow_one]
  have hsplit : Finset.Icc 1 (2 * k + 1) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (2 * k + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (2 * k + 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  refine Finset.sum_bij (fun j _ => k + 1 + j) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
  · intro j1 _ j2 _ h; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb
    exact ⟨b - (k + 1), Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _; push_cast; rfl

/-- Harmonic number identity: `∑_{j=0}^k 1/(j + 1/2) = 2 * H 1 (2k+1) - H 1 k`. -/
lemma sum_half_eq_H1 (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / ((j : ℝ) + 1 / 2)) = 2 * H 1 (2 * k + 1) - H 1 k := by
  induction k with
  | zero =>
    unfold H
    simp [Finset.Icc_self]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hH1 : H 1 (k + 1) = H 1 k + 1 / ((k : ℝ) + 1) := by
      unfold H
      have : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]
      push_cast; simp only [pow_one]; ring
    have hH2 : H 1 (2 * (k + 1) + 1) = H 1 (2 * k + 1) + 1 / (2 * (k : ℝ) + 2) + 1 / (2 * (k : ℝ) + 3) := by
      unfold H
      have h1 : Finset.Icc 1 (2 * (k + 1) + 1) = insert (2 * k + 3) (Finset.Icc 1 (2 * k + 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 (2 * k + 2) = insert (2 * k + 2) (Finset.Icc 1 (2 * k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
      push_cast; simp only [pow_one]; ring
    rw [hH1, hH2]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 1 + 1 / 2 ≠ 0 := by positivity
    have h4 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4]
    ring

lemma differentiableAt_poch (c r : ℂ) (n : ℕ) (a : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => poch (c + r * z) n) a := by
  induction n with
  | zero => simp [poch_zero, differentiableAt_const]
  | succ n ih =>
    simp_rw [poch_succ]
    exact ih.fun_mul (((differentiableAt_const _).fun_add ((differentiableAt_id).const_mul _)).fun_add
      (differentiableAt_const _))

/-- Identity (2) proved! -/
theorem identity_two :
    HasSum (fun k : ℕ => d (k + 1) *
        ((8 * ((k + 1 : ℕ) : ℝ) - 3) * (5 * H 1 (2 * k + 1) - 4 * H 1 k) - 6))
      (3 / 2 * ∑' n : ℕ, (1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2)) := by
  have hU_open : IsOpen (Metric.ball (0 : ℂ) (1 / 6)) := Metric.isOpen_ball
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 6) := Metric.mem_ball_self (by norm_num)
  -- LHS termwise derivative at 0 via Complex.hasSum_deriv_of_summable_norm
  have huT : Summable (fun k : ℕ => (8 * (k : ℝ) + 6) * (1 / 3 : ℝ) ^ (k + 1)) := by
    have h1 : Summable (fun k : ℕ => (k : ℝ) * (1 / 3 : ℝ) ^ k) := by
      simpa [pow_one] using
        (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 3 : ℝ)) (by norm_num))
    have h0 : Summable (fun k : ℕ => (1 / 3 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact ((h1.mul_left (8 / 3)).add (h0.mul_left 2)).congr fun k => by rw [pow_succ]; ring
  have hT_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun a => T k a 0) (Metric.ball (0 : ℂ) (1 / 6)) := by
    intro k a ha
    have ha_norm : ‖a‖ < 1 / 6 := by simpa [Metric.mem_ball, dist_zero_right] using ha
    have ha_re : -(1 / 6 : ℝ) < a.re := by linarith [neg_abs_le a.re, abs_re_le_norm a]
    have hden1 : poch (1 + 3 * (a + 0)) (2 * k + 1) ≠ 0 := poch_ne_zero fun j _ h0 => by
      have hr := congrArg Complex.re h0
      simp only [add_zero, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re, zero_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hden2 : poch (1 / 2 + a) (k + 1) ≠ 0 := poch_ne_zero fun j _ h0 => by
      have hr := congrArg Complex.re h0
      simp only [add_re, div_ofNat_re, one_re, natCast_re, zero_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hden3 : poch (1 / 2 + (0 : ℂ)) (k + 1) ≠ 0 := poch_ne_zero fun j _ => by
      have : (1 / 2 : ℂ) + 0 + (j : ℂ) = (((1 / 2 : ℝ) + (j : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hB_diff : DifferentiableAt ℂ (fun z : ℂ => B k z 0) a := by
      unfold B
      refine DifferentiableAt.fun_div ?_ ?_ ?_
      · exact ((differentiableAt_const _).fun_mul (differentiableAt_poch 1 3 k a)).fun_mul (differentiableAt_const _)
      · have h1 := differentiableAt_poch 1 3 (2 * k + 1) a
        have h1' : DifferentiableAt ℂ (fun z : ℂ => poch (1 + 3 * (z + 0)) (2 * k + 1)) a := by
          convert h1 using 1; ext z; simp
        have h2 := differentiableAt_poch (1 / 2) 1 (k + 1) a
        have h2' : DifferentiableAt ℂ (fun z : ℂ => poch (1 / 2 + z) (k + 1)) a := by
          convert h2 using 1; ext z; ring_nf
        exact ((((differentiableAt_const _).fun_mul h1').fun_mul h2').fun_mul (differentiableAt_const _)).fun_mul
          (differentiableAt_const _)
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hden1) hden2) hden3)
          (pow_ne_zero _ (by norm_num))
    have hT_diffAt : DifferentiableAt ℂ (fun z : ℂ => T k z 0) a := by
      unfold T
      exact (((differentiableAt_const _).fun_add ((differentiableAt_id.fun_add (differentiableAt_const _)).const_mul _)).fun_neg).fun_mul hB_diff
    exact hT_diffAt.differentiableWithinAt
  have hLHS := Complex.hasSum_deriv_of_summable_norm huT hT_diff hU_open
    (fun k a ha => T_zero_right_norm_le k a ha) h0_mem
  -- RHS termwise derivative at 0 via Complex.hasSum_deriv_of_summable_norm
  have huG : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    simpa [one_div] using (summable_nat_add_iff 1).mpr h
  have hG_diff : ∀ n : ℕ, DifferentiableOn ℂ (gTerm n) (Metric.ball (0 : ℂ) (1 / 6)) := by
    intro n a ha
    have ha_norm : ‖a‖ < 1 / 6 := by simpa [Metric.mem_ball, dist_zero_right] using ha
    have ha_re : -(1 / 6 : ℝ) < a.re := by linarith [neg_abs_le a.re, abs_re_le_norm a]
    have h1 : 3 * (n : ℂ) + 1 + 3 * a ≠ 0 := fun h0 => by
      have hr := congrArg Complex.re h0
      simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re, one_re, zero_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : 3 * (n : ℂ) + 2 + 3 * a ≠ 0 := fun h0 => by
      have hr := congrArg Complex.re h0
      simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re, re_ofNat, zero_re] at hr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd1 : DifferentiableAt ℂ (fun z => (1 : ℂ) / (3 * (n : ℂ) + 1 + 3 * z)) a :=
      (differentiableAt_const _).div
        ((differentiableAt_const _).add (differentiableAt_id.const_mul _)) h1
    have hd2 : DifferentiableAt ℂ (fun z => (1 : ℂ) / (3 * (n : ℂ) + 2 + 3 * z)) a :=
      (differentiableAt_const _).div
        ((differentiableAt_const _).add (differentiableAt_id.const_mul _)) h2
    exact ((differentiableAt_const _).mul (hd1.sub hd2)).differentiableWithinAt
  have hRHS := Complex.hasSum_deriv_of_summable_norm huG hG_diff hU_open
    (fun n a ha => gTerm_norm_le n a ha) h0_mem
  -- The two sums agree on ball 0 (1/6), so their derivatives at 0 are equal!
  have hderiv_eq : deriv (fun w : ℂ => ∑' k : ℕ, T k w 0) 0 = deriv (fun w : ℂ => ∑' n : ℕ, gTerm n w) 0 := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hU_open.mem_nhds h0_mem] with w hw
    exact S_zero_eq_tsum w hw
  -- Compute deriv (fun a => T k a 0) 0 explicitly!
  have hderiv_T : ∀ k : ℕ, deriv (fun a : ℂ => T k a 0) 0 =
      -((d (k + 1) * ((8 * ((k + 1 : ℕ) : ℝ) - 3) * (5 * H 1 (2 * k + 1) - 4 * H 1 k) - 6) : ℝ) : ℂ) := by
    intro k
    have hev : (fun a : ℂ => T k a 0) =ᶠ[𝓝 (0 : ℂ)]
        (fun a : ℂ => (8 * (k : ℂ) + 5 + 6 * a) * (d (k + 1) : ℂ) *
          (∏ j ∈ Finset.range (k + 1), (((k : ℂ) + 1 + (j : ℂ)) / ((k : ℂ) + 1 + (j : ℂ) + 3 * a))) *
          (∏ j ∈ Finset.range (k + 1), (((j : ℂ) + 1 / 2) / ((j : ℂ) + 1 / 2 + a)))) := by
      filter_upwards [hU_open.mem_nhds h0_mem] with a ha
      have ha_norm : ‖a‖ < 1 / 6 := by simpa [Metric.mem_ball, dist_zero_right] using ha
      have ha_re : -(1 / 6 : ℝ) < a.re := by linarith [neg_abs_le a.re, abs_re_le_norm a]
      have ha_ne : ∀ j < k, 1 + 3 * a + (j : ℂ) ≠ 0 := fun j _ h0 => by
        have hr := congrArg Complex.re h0
        simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, natCast_re, zero_re] at hr
        linarith [Nat.cast_nonneg (α := ℝ) j]
      unfold T
      rw [B_zero_right_eq k a ha_ne]
      have hB0 := B_zero_zero k
      have hB0' : B k 0 0 = -(d (k + 1) : ℂ) := by linear_combination -hB0
      rw [hB0']
      ring
    rw [hev.deriv_eq]
    have hd_lin : HasDerivAt (fun a : ℂ => (8 * (k : ℂ) + 5 + 6 * a) * (d (k + 1) : ℂ))
        (6 * (d (k + 1) : ℂ)) 0 := by
      have h1 : HasDerivAt (fun a : ℂ => 8 * (k : ℂ) + 5 + 6 * a) 6 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (8 * (k : ℂ) + 5)).fun_add ((hasDerivAt_id (0 : ℂ)).const_mul 6)
      exact h1.mul_const _
    have hd_p1 : HasDerivAt
        (fun a : ℂ => ∏ j ∈ Finset.range (k + 1), (((k : ℂ) + 1 + (j : ℂ)) / ((k : ℂ) + 1 + (j : ℂ) + 3 * a)))
        (-(∑ j ∈ Finset.range (k + 1), (3 : ℂ) / ((k : ℂ) + 1 + (j : ℂ)))) 0 :=
      hasDerivAt_prod_div_linear (Finset.range (k + 1)) (fun j => (k : ℂ) + 1 + (j : ℂ)) 3
        (fun j _ => by
          have : (k : ℂ) + 1 + (j : ℂ) = (((k : ℝ) + 1 + (j : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity))
    have hd_p2 : HasDerivAt
        (fun a : ℂ => ∏ j ∈ Finset.range (k + 1), (((j : ℂ) + 1 / 2) / ((j : ℂ) + 1 / 2 + a)))
        (-(∑ j ∈ Finset.range (k + 1), (1 : ℂ) / ((j : ℂ) + 1 / 2))) 0 := by
      have h := hasDerivAt_prod_div_linear (Finset.range (k + 1)) (fun j => (j : ℂ) + 1 / 2) 1
        (fun j _ => by
          have : (j : ℂ) + 1 / 2 = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity))
      simpa [one_mul] using h
    have hp1_0 : (∏ j ∈ Finset.range (k + 1), (((k : ℂ) + 1 + (j : ℂ)) / ((k : ℂ) + 1 + (j : ℂ) + 3 * 0))) = 1 :=
      Finset.prod_eq_one fun j _ => by
        have hne : (k : ℂ) + 1 + (j : ℂ) ≠ 0 := by
          have : (k : ℂ) + 1 + (j : ℂ) = (((k : ℝ) + 1 + (j : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
        simp [div_self hne]
    have hp2_0 : (∏ j ∈ Finset.range (k + 1), (((j : ℂ) + 1 / 2) / ((j : ℂ) + 1 / 2 + 0))) = 1 :=
      Finset.prod_eq_one fun j _ => by
        have hne : (j : ℂ) + 1 / 2 ≠ 0 := by
          have : (j : ℂ) + 1 / 2 = (((j : ℝ) + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
        rw [add_zero, div_self hne]
    have hd_all := (hd_lin.fun_mul hd_p1).fun_mul hd_p2
    rw [hd_all.deriv, hp1_0, hp2_0]
    have hs1 : (∑ j ∈ Finset.range (k + 1), (3 : ℂ) / ((k : ℂ) + 1 + (j : ℂ))) =
        3 * ((H 1 (2 * k + 1) - H 1 k : ℝ) : ℂ) := by
      have hr := congrArg (fun x : ℝ => (3 : ℂ) * (x : ℂ)) (sum_shift_eq_H1_sub k)
      rw [← hr, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    have hs2 : (∑ j ∈ Finset.range (k + 1), (1 : ℂ) / ((j : ℂ) + 1 / 2)) =
        ((2 * H 1 (2 * k + 1) - H 1 k : ℝ) : ℂ) := by
      have hr := congrArg ((↑) : ℝ → ℂ) (sum_half_eq_H1 k)
      rw [← hr, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hs1, hs2]
    push_cast
    ring
  -- Compute deriv (gTerm n) 0 explicitly!
  have hderiv_G : ∀ n : ℕ, deriv (gTerm n) 0 =
      -(((3 / 2 : ℝ) * (1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2) : ℝ) : ℂ) := by
    intro n
    have h1 : 3 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 3 * n + 1).ne'
    have h2 : 3 * (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 3 * n + 2).ne'
    have hd1 : HasDerivAt (fun a : ℂ => (1 : ℂ) / (3 * (n : ℂ) + 1 + 3 * a)) (-3 / (3 * (n : ℂ) + 1) ^ 2) 0 := by
      have hden : HasDerivAt (fun a : ℂ => 3 * (n : ℂ) + 1 + 3 * a) 3 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (3 * (n : ℂ) + 1)).fun_add ((hasDerivAt_id (0 : ℂ)).const_mul 3)
      have hq := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_div hden (by simpa using h1)
      refine hq.congr_deriv ?_
      simp only [mul_zero, add_zero, zero_mul, zero_sub, one_mul]
    have hd2 : HasDerivAt (fun a : ℂ => (1 : ℂ) / (3 * (n : ℂ) + 2 + 3 * a)) (-3 / (3 * (n : ℂ) + 2) ^ 2) 0 := by
      have hden : HasDerivAt (fun a : ℂ => 3 * (n : ℂ) + 2 + 3 * a) 3 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (3 * (n : ℂ) + 2)).fun_add ((hasDerivAt_id (0 : ℂ)).const_mul 3)
      have hq := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_div hden (by simpa using h2)
      refine hq.congr_deriv ?_
      simp only [mul_zero, add_zero, zero_mul, zero_sub, one_mul]
    have hd := (hd1.fun_sub hd2).const_mul (1 / 2 : ℂ)
    change deriv (fun a : ℂ => (1 / 2 : ℂ) * (1 / (3 * (n : ℂ) + 1 + 3 * a) - 1 / (3 * (n : ℂ) + 2 + 3 * a))) 0 = _
    rw [hd.deriv]
    push_cast
    ring
  -- Combine hLHS, hRHS, hderiv_eq and project to ℝ via Complex.reCLM!
  simp_rw [hderiv_T] at hLHS
  simp_rw [hderiv_G] at hRHS
  rw [hderiv_eq] at hLHS
  have hLHS_r := (Complex.reCLM.hasSum hLHS.neg)
  have hRHS_r := (Complex.reCLM.hasSum hRHS.neg)
  simp only [Complex.reCLM_apply, neg_neg, Complex.ofReal_re] at hLHS_r hRHS_r
  have hRHS_tsum : (-deriv (fun w : ℂ => ∑' n : ℕ, gTerm n w) 0).re =
      3 / 2 * ∑' n : ℕ, (1 / (3 * (n : ℝ) + 1) ^ 2 - 1 / (3 * (n : ℝ) + 2) ^ 2) := by
    rw [← hRHS_r.tsum_eq, tsum_mul_left]
  rw [hRHS_tsum] at hLHS_r
  exact hLHS_r

/-! ### Section 5: `z * S z (-z) = (√3 / 18) * tan (π * z)` via Liouville's Theorem -/

/-- Domain avoiding all half-integers `ℤ + 1/2`. -/
def D : Set ℂ := {z : ℂ | ∀ n : ℤ, z ≠ (n : ℂ) + 1 / 2}

lemma exists_ball_dist_half_int {z : ℂ} (hz : z ∈ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Metric.ball z δ, ∀ n : ℤ, δ ≤ ‖w - ((n : ℂ) + 1 / 2)‖ := by
  set m : ℤ := ⌊z.re⌋
  have hne1 : z - (((m - 1 : ℤ) : ℂ) + 1 / 2) ≠ 0 := sub_ne_zero.mpr (hz (m - 1))
  have hne2 : z - ((m : ℂ) + 1 / 2) ≠ 0 := sub_ne_zero.mpr (hz m)
  have hne3 : z - (((m + 1 : ℤ) : ℂ) + 1 / 2) ≠ 0 := sub_ne_zero.mpr (hz (m + 1))
  set d1 := ‖z - (((m - 1 : ℤ) : ℂ) + 1 / 2)‖
  set d2 := ‖z - ((m : ℂ) + 1 / 2)‖
  set d3 := ‖z - (((m + 1 : ℤ) : ℂ) + 1 / 2)‖
  have hd1 : 0 < d1 := norm_pos_iff.mpr hne1
  have hd2 : 0 < d2 := norm_pos_iff.mpr hne2
  have hd3 : 0 < d3 := norm_pos_iff.mpr hne3
  set δ : ℝ := min (1 / 4) (min d1 (min d2 d3)) / 2
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun w hw n => ?_⟩
  have hzw : ‖w - z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hδ14 : δ ≤ 1 / 8 := by
    have : min (1 / 4 : ℝ) (min d1 (min d2 d3)) ≤ 1 / 4 := min_le_left _ _
    simp only [δ]; linarith
  have htri : ∀ c : ℂ, ‖z - c‖ - ‖w - z‖ ≤ ‖w - c‖ := by
    intro c
    have := norm_sub_le (w - c) (w - z)
    have heq : (w - c) - (w - z) = z - c := by ring
    rw [heq] at this
    linarith
  by_cases hn1 : n = m - 1
  · subst hn1
    have hle : 2 * δ ≤ d1 := by
      have h1 : min (1 / 4 : ℝ) (min d1 (min d2 d3)) ≤ min d1 (min d2 d3) := min_le_right _ _
      have h2 : min d1 (min d2 d3) ≤ d1 := min_le_left _ _
      simp only [δ]; linarith
    have := htri (((m - 1 : ℤ) : ℂ) + 1 / 2)
    linarith
  · by_cases hn2 : n = m
    · subst hn2
      have hle : 2 * δ ≤ d2 := by
        have h1 : min (1 / 4 : ℝ) (min d1 (min d2 d3)) ≤ min d1 (min d2 d3) := min_le_right _ _
        have h2 : min d1 (min d2 d3) ≤ min d2 d3 := min_le_right _ _
        have h3 : min d2 d3 ≤ d2 := min_le_left _ _
        simp only [δ]; linarith
      have := htri ((m : ℂ) + 1 / 2)
      linarith
    · by_cases hn3 : n = m + 1
      · subst hn3
        have hle : 2 * δ ≤ d3 := by
          have h1 : min (1 / 4 : ℝ) (min d1 (min d2 d3)) ≤ min d1 (min d2 d3) := min_le_right _ _
          have h2 : min d1 (min d2 d3) ≤ min d2 d3 := min_le_right _ _
          have h3 : min d2 d3 ≤ d3 := min_le_right _ _
          simp only [δ]; linarith
        have := htri (((m + 1 : ℤ) : ℂ) + 1 / 2)
        linarith
      · -- Otherwise n ≤ m - 2 or n ≥ m + 2, so |z.re - (n + 1/2)| ≥ 1/2
        have hm_le : (m : ℝ) ≤ z.re := Int.floor_le z.re
        have hm_lt : z.re < (m : ℝ) + 1 := Int.lt_floor_add_one z.re
        have hre_dist : (1 / 2 : ℝ) ≤ |z.re - ((n : ℝ) + 1 / 2)| := by
          by_cases hlt : n ≤ m - 2
          · have hlt' : (n : ℝ) ≤ (m : ℝ) - 2 := by exact_mod_cast hlt
            rw [abs_of_nonneg (by linarith)]
            linarith
          · have hge : m + 2 ≤ n := by omega
            have hge' : (m : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hge
            rw [abs_of_nonpos (by linarith)]
            linarith
        have hnorm_z : (1 / 2 : ℝ) ≤ ‖z - ((n : ℂ) + 1 / 2)‖ := by
          have hre_eq : (z - ((n : ℂ) + 1 / 2)).re = z.re - ((n : ℝ) + 1 / 2) := by simp
          calc (1 / 2 : ℝ) ≤ |z.re - ((n : ℝ) + 1 / 2)| := hre_dist
            _ = |(z - ((n : ℂ) + 1 / 2)).re| := by rw [hre_eq]
            _ ≤ ‖z - ((n : ℂ) + 1 / 2)‖ := Complex.abs_re_le_norm _
        have := htri ((n : ℂ) + 1 / 2)
        linarith

lemma isOpen_D : IsOpen D := by
  rw [Metric.isOpen_iff]
  intro z hz
  obtain ⟨δ, hδ, hdist⟩ := exists_ball_dist_half_int hz
  refine ⟨δ, hδ, fun w hw n hwn => ?_⟩
  have := hdist w hw n
  rw [hwn, sub_self, norm_zero] at this
  linarith

lemma mem_D_add_int {z : ℂ} (hz : z ∈ D) (n : ℤ) : z + (n : ℂ) ∈ D := by
  intro m hm
  apply hz (m - n)
  push_cast
  linear_combination hm

lemma mem_D_neg {z : ℂ} (hz : z ∈ D) : -z ∈ D := by
  intro m hm
  apply hz (-m - 1)
  push_cast
  linear_combination -hm

lemma base_coeff_norm_le (k : ℕ) :
    ‖poch (-1 / 2) (2 * k + 2) / poch 1 (2 * k + 1)‖ ≤ 1 / 4 := by
  induction k with
  | zero =>
    have hp2 : poch (-1 / 2) 2 = -(1 / 4 : ℂ) := by
      simp [poch, Finset.prod_range_succ]; ring
    simp only [Nat.mul_zero, Nat.zero_add, poch_one, hp2, div_one, norm_neg]
    norm_num
  | succ k ih =>
    have hnum : poch (-1 / 2) (2 * (k + 1) + 2) =
        poch (-1 / 2) (2 * k + 2) * (2 * (k : ℂ) + 3 / 2) * (2 * (k : ℂ) + 5 / 2) := by
      have : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
      rw [this, poch_succ, poch_succ]; push_cast; ring
    have hden : poch 1 (2 * (k + 1) + 1) =
        poch 1 (2 * k + 1) * (2 * (k : ℂ) + 2) * (2 * (k : ℂ) + 3) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this, poch_succ, poch_succ]; push_cast; ring
    have hsplit : poch (-1 / 2) (2 * (k + 1) + 2) / poch 1 (2 * (k + 1) + 1) =
        (poch (-1 / 2) (2 * k + 2) / poch 1 (2 * k + 1)) *
        (((2 * (k : ℂ) + 3 / 2) * (2 * (k : ℂ) + 5 / 2)) / ((2 * (k : ℂ) + 2) * (2 * (k : ℂ) + 3))) := by
      rw [hnum, hden, div_mul_div_comm]; congr 1 <;> ring
    rw [hsplit, norm_mul]
    have hrat : ‖((2 * (k : ℂ) + 3 / 2) * (2 * (k : ℂ) + 5 / 2)) /
        ((2 * (k : ℂ) + 2) * (2 * (k : ℂ) + 3))‖ ≤ 1 := by
      have hreal : ((2 * (k : ℂ) + 3 / 2) * (2 * (k : ℂ) + 5 / 2)) /
          ((2 * (k : ℂ) + 2) * (2 * (k : ℂ) + 3)) =
          ((((2 * (k : ℝ) + 3 / 2) * (2 * (k : ℝ) + 5 / 2)) /
            ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    calc _ ≤ (1 / 4 : ℝ) * 1 := mul_le_mul ih hrat (norm_nonneg _) (by norm_num)
      _ = 1 / 4 := mul_one _

noncomputable def ratioFactor (j : ℕ) (w : ℂ) : ℂ :=
  ((j : ℂ) + 1 + 3 * w) * ((j : ℂ) + 1 - 3 * w) /
    (9 * ((j : ℂ) + 3 / 2 + w) * ((j : ℂ) + 3 / 2 - w))

lemma T_neg_eq (k : ℕ) (w : ℂ) :
    T k w (-w) =
      -((8 * (k : ℂ) + 5) / 2) * (poch (-1 / 2) (2 * k + 2) / poch 1 (2 * k + 1)) *
      (1 / (9 * (1 / 2 + w) * (1 / 2 - w))) *
      (∏ j ∈ Finset.range k, ratioFactor j w) := by
  have hprod : ∏ j ∈ Finset.range k, ratioFactor j w =
      poch (1 + 3 * w) k * poch (1 - 3 * w) k /
        (9 ^ k * poch (3 / 2 + w) k * poch (3 / 2 - w) k) := by
    unfold ratioFactor poch
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    · congr 1 <;> refine Finset.prod_congr rfl fun j _ => by ring
    · congr 1
      · congr 1; refine Finset.prod_congr rfl fun j _ => by ring
      · refine Finset.prod_congr rfl fun j _ => by ring
  have hpa : poch (1 / 2 + w) (k + 1) = (1 / 2 + w) * poch (3 / 2 + w) k := by
    rw [poch_succ_left]; congr 2; ring
  have hpb : poch (1 / 2 + -w) (k + 1) = (1 / 2 - w) * poch (3 / 2 - w) k := by
    rw [poch_succ_left, show (1 / 2 : ℂ) + -w = 1 / 2 - w by ring,
      show (1 / 2 : ℂ) - w + 1 = 3 / 2 - w by ring]
  have h1b : 1 + 3 * -w = 1 - 3 * w := by ring
  have h9 : (9 : ℂ) ^ (k + 1) = 9 * 9 ^ k := by rw [pow_succ']
  rw [hprod]
  unfold T B
  simp only [add_neg_cancel, mul_zero, add_zero, h1b, hpa, hpb, h9]
  rw [← neg_div, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, mul_div_assoc', neg_div]
  congr 1 <;> ring

/-- Uniform geometric bound on `∏ j ∈ range k, ratioFactor j w` on any set with bounded `‖w‖`
    and uniform lower bound `δ` on `‖j + 3/2 ± w‖`. -/
lemma prod_ratioFactor_norm_le {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖w‖ ≤ K →
      (∀ j : ℕ, δ ≤ ‖(j : ℂ) + 3 / 2 + w‖ ∧ δ ≤ ‖(j : ℂ) + 3 / 2 - w‖) →
      ∀ k : ℕ, ‖∏ j ∈ Finset.range k, ratioFactor j w‖ ≤ C * (2 / 3 : ℝ) ^ k := by
  set J0 : ℕ := Nat.ceil (4 * K) + 1
  set M0 : ℝ := max 1 (((J0 : ℝ) + 1 + 3 * K) ^ 2 / (9 * δ ^ 2))
  have hM0_ge1 : 1 ≤ M0 := le_max_left _ _
  have hM0_pos : 0 < M0 := by linarith
  refine ⟨(M0 * (3 / 2 : ℝ)) ^ J0, by positivity, fun w hw hdist k => ?_⟩
  rw [norm_prod]
  -- Bound each factor: ≤ 2/3 for j ≥ J0, ≤ M0 for j < J0
  have hsmall : ∀ j < J0, ‖ratioFactor j w‖ ≤ M0 := by
    intro j hj
    unfold ratioFactor
    rw [norm_div, norm_mul, norm_mul, norm_mul]
    have h9 : ‖(9 : ℂ)‖ = 9 := by norm_num
    rw [h9]
    have hjR : (j : ℝ) ≤ (J0 : ℝ) := by exact_mod_cast hj.le
    have hnum1 : ‖(j : ℂ) + 1 + 3 * w‖ ≤ (J0 : ℝ) + 1 + 3 * K := by
      calc ‖(j : ℂ) + 1 + 3 * w‖ ≤ ‖(j : ℂ) + 1‖ + ‖3 * w‖ := norm_add_le _ _
        _ ≤ (j : ℝ) + 1 + 3 * ‖w‖ := by
            gcongr
            · simpa using norm_add_le (j : ℂ) 1
            · simp
        _ ≤ (J0 : ℝ) + 1 + 3 * K := by linarith
    have hnum2 : ‖(j : ℂ) + 1 - 3 * w‖ ≤ (J0 : ℝ) + 1 + 3 * K := by
      calc ‖(j : ℂ) + 1 - 3 * w‖ ≤ ‖(j : ℂ) + 1‖ + ‖3 * w‖ := norm_sub_le _ _
        _ ≤ (j : ℝ) + 1 + 3 * ‖w‖ := by
            gcongr
            · simpa using norm_add_le (j : ℂ) 1
            · simp
        _ ≤ (J0 : ℝ) + 1 + 3 * K := by linarith
    have hden : 9 * δ ^ 2 ≤ 9 * ‖(j : ℂ) + 3 / 2 + w‖ * ‖(j : ℂ) + 3 / 2 - w‖ := by
      have := hdist j
      nlinarith [this.1, this.2]
    calc ‖(j : ℂ) + 1 + 3 * w‖ * ‖(j : ℂ) + 1 - 3 * w‖ /
          (9 * ‖(j : ℂ) + 3 / 2 + w‖ * ‖(j : ℂ) + 3 / 2 - w‖)
        ≤ (((J0 : ℝ) + 1 + 3 * K) * ((J0 : ℝ) + 1 + 3 * K)) / (9 * δ ^ 2) := by
          apply div_le_div₀ (by positivity) (mul_le_mul hnum1 hnum2 (norm_nonneg _) (by positivity))
            (by positivity) hden
      _ = ((J0 : ℝ) + 1 + 3 * K) ^ 2 / (9 * δ ^ 2) := by ring
      _ ≤ M0 := le_max_right _ _
  have hlarge : ∀ j ≥ J0, ‖ratioFactor j w‖ ≤ 2 / 3 := by
    intro j hj
    unfold ratioFactor
    rw [norm_div, norm_mul, norm_mul, norm_mul]
    have h9 : ‖(9 : ℂ)‖ = 9 := by norm_num
    rw [h9]
    have hK4 : 4 * K ≤ (j : ℝ) + 1 := by
      have h1 : 4 * K ≤ (Nat.ceil (4 * K) : ℝ) := Nat.le_ceil _
      have h2 : (J0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      simp only [J0, Nat.cast_add, Nat.cast_one] at h2
      linarith
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hnum1 : ‖(j : ℂ) + 1 + 3 * w‖ ≤ (7 / 4 : ℝ) * ((j : ℝ) + 1) := by
      calc ‖(j : ℂ) + 1 + 3 * w‖ ≤ ‖(j : ℂ) + 1‖ + ‖3 * w‖ := norm_add_le _ _
        _ ≤ (j : ℝ) + 1 + 3 * ‖w‖ := by
            gcongr
            · simpa using norm_add_le (j : ℂ) 1
            · simp
        _ ≤ (7 / 4 : ℝ) * ((j : ℝ) + 1) := by linarith
    have hnum2 : ‖(j : ℂ) + 1 - 3 * w‖ ≤ (7 / 4 : ℝ) * ((j : ℝ) + 1) := by
      calc ‖(j : ℂ) + 1 - 3 * w‖ ≤ ‖(j : ℂ) + 1‖ + ‖3 * w‖ := norm_sub_le _ _
        _ ≤ (j : ℝ) + 1 + 3 * ‖w‖ := by
            gcongr
            · simpa using norm_add_le (j : ℂ) 1
            · simp
        _ ≤ (7 / 4 : ℝ) * ((j : ℝ) + 1) := by linarith
    have hden1 : (3 / 4 : ℝ) * ((j : ℝ) + 1) ≤ ‖(j : ℂ) + 3 / 2 + w‖ := by
      have hre : (3 / 4 : ℝ) * ((j : ℝ) + 1) ≤ ((j : ℂ) + 3 / 2 + w).re := by
        have hwre : -K ≤ w.re := by linarith [neg_abs_le w.re, abs_re_le_norm w]
        simp only [add_re, natCast_re, div_ofNat_re, re_ofNat]
        linarith
      exact hre.trans (Complex.re_le_norm _)
    have hden2 : (3 / 4 : ℝ) * ((j : ℝ) + 1) ≤ ‖(j : ℂ) + 3 / 2 - w‖ := by
      have hre : (3 / 4 : ℝ) * ((j : ℝ) + 1) ≤ ((j : ℂ) + 3 / 2 - w).re := by
        have hwre : w.re ≤ K := (le_abs_self w.re).trans ((abs_re_le_norm w).trans hw)
        simp only [sub_re, add_re, natCast_re, div_ofNat_re, re_ofNat]
        linarith
      exact hre.trans (Complex.re_le_norm _)
    have hden : 9 * ((3 / 4 : ℝ) * ((j : ℝ) + 1)) * ((3 / 4 : ℝ) * ((j : ℝ) + 1)) ≤
        9 * ‖(j : ℂ) + 3 / 2 + w‖ * ‖(j : ℂ) + 3 / 2 - w‖ := by
      nlinarith [hden1, hden2]
    calc ‖(j : ℂ) + 1 + 3 * w‖ * ‖(j : ℂ) + 1 - 3 * w‖ /
          (9 * ‖(j : ℂ) + 3 / 2 + w‖ * ‖(j : ℂ) + 3 / 2 - w‖)
        ≤ (((7 / 4 : ℝ) * ((j : ℝ) + 1)) * ((7 / 4 : ℝ) * ((j : ℝ) + 1))) /
          (9 * ((3 / 4 : ℝ) * ((j : ℝ) + 1)) * ((3 / 4 : ℝ) * ((j : ℝ) + 1))) := by
          apply div_le_div₀ (by positivity) (mul_le_mul hnum1 hnum2 (norm_nonneg _) (by positivity))
            (by positivity) hden
      _ = 49 / 81 := by field_simp [hj1.ne']; ring
      _ ≤ 2 / 3 := by norm_num
  -- Bound product over range k
  by_cases hk : k ≤ J0
  · calc ∏ j ∈ Finset.range k, ‖ratioFactor j w‖
        ≤ ∏ _j ∈ Finset.range k, M0 :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => hsmall j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)
      _ = M0 ^ k := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ M0 ^ J0 := pow_le_pow_right₀ hM0_ge1 hk
      _ = M0 ^ J0 * ((3 / 2 : ℝ) ^ J0 * (2 / 3 : ℝ) ^ J0) := by
          rw [← mul_pow]; norm_num
      _ ≤ M0 ^ J0 * ((3 / 2 : ℝ) ^ J0 * (2 / 3 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) (by positivity))
            (by positivity)
      _ = (M0 * (3 / 2 : ℝ)) ^ J0 * (2 / 3 : ℝ) ^ k := by rw [mul_pow]; ring
  · push Not at hk
    have hsplit : Finset.range k = Finset.range J0 ∪ Finset.Ico J0 k := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range J0) (Finset.Ico J0 k) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have h1 : ∏ j ∈ Finset.range J0, ‖ratioFactor j w‖ ≤ M0 ^ J0 := by
      calc _ ≤ ∏ _j ∈ Finset.range J0, M0 :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => hsmall j (Finset.mem_range.mp hj)
        _ = M0 ^ J0 := by rw [Finset.prod_const, Finset.card_range]
    have h2 : ∏ j ∈ Finset.Ico J0 k, ‖ratioFactor j w‖ ≤ (2 / 3 : ℝ) ^ (k - J0) := by
      calc _ ≤ ∏ _j ∈ Finset.Ico J0 k, (2 / 3 : ℝ) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => hlarge j (Finset.mem_Ico.mp hj).1
        _ = (2 / 3 : ℝ) ^ (k - J0) := by rw [Finset.prod_const, Nat.card_Ico]
    calc _ ≤ M0 ^ J0 * (2 / 3 : ℝ) ^ (k - J0) :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = (M0 * (3 / 2 : ℝ)) ^ J0 * (2 / 3 : ℝ) ^ k := by
          have hkJ : (2 / 3 : ℝ) ^ k = (2 / 3 : ℝ) ^ J0 * (2 / 3 : ℝ) ^ (k - J0) := by
            rw [← pow_add, Nat.add_sub_cancel' hk.le]
          rw [hkJ, mul_pow]
          have h1' : (3 / 2 : ℝ) ^ J0 * (2 / 3 : ℝ) ^ J0 = 1 := by rw [← mul_pow]; norm_num
          calc M0 ^ J0 * (2 / 3 : ℝ) ^ (k - J0)
              = M0 ^ J0 * ((3 / 2 : ℝ) ^ J0 * (2 / 3 : ℝ) ^ J0) * (2 / 3 : ℝ) ^ (k - J0) := by rw [h1', mul_one]
            _ = M0 ^ J0 * (3 / 2 : ℝ) ^ J0 * ((2 / 3 : ℝ) ^ J0 * (2 / 3 : ℝ) ^ (k - J0)) := by ring

lemma S_diag_differentiableOn_D : DifferentiableOn ℂ (fun w : ℂ => S w (-w)) D := by
  intro z₀ hz₀
  obtain ⟨δ, hδ, hdist⟩ := exists_ball_dist_half_int hz₀
  have hdiff_ball : DifferentiableOn ℂ (fun w : ℂ => S w (-w)) (Metric.ball z₀ δ) := by
    obtain ⟨C, hC0, hprod⟩ := prod_ratioFactor_norm_le (K := ‖z₀‖ + δ) (δ := δ) (by positivity) hδ
    have hu : Summable (fun k : ℕ => ((8 * (k : ℝ) + 5) / 8) * (1 / (9 * δ ^ 2)) * (C * (2 / 3 : ℝ) ^ k)) := by
      have h1 : Summable (fun k : ℕ => (k : ℝ) * (2 / 3 : ℝ) ^ k) := by
        simpa [pow_one] using
          (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2 / 3 : ℝ)) (by norm_num))
      have h0 : Summable (fun k : ℕ => (2 / 3 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact ((h1.mul_left (C / (9 * δ ^ 2))).add (h0.mul_left (5 * C / (72 * δ ^ 2)))).congr
        fun k => by ring
    have hT_diff : ∀ k : ℕ, DifferentiableOn ℂ (fun w : ℂ => T k w (-w)) (Metric.ball z₀ δ) := by
      intro k w hw
      have hden1 : poch (1 + 3 * (w + -w)) (2 * k + 1) ≠ 0 := by
        simp only [add_neg_cancel, mul_zero, add_zero]
        exact poch_ne_zero fun j _ => by exact_mod_cast (by positivity : (0 : ℝ) < 1 + j).ne'
      have hden2 : poch (1 / 2 + w) (k + 1) ≠ 0 := poch_ne_zero fun j _ h0 => by
        have hd := hdist w hw (-(j : ℤ) - 1)
        have heq : w - (((-(j : ℤ) - 1 : ℤ) : ℂ) + 1 / 2) = 1 / 2 + w + (j : ℂ) := by push_cast; ring
        rw [heq, h0, norm_zero] at hd; linarith
      have hden3 : poch (1 / 2 + -w) (k + 1) ≠ 0 := poch_ne_zero fun j _ h0 => by
        have hd := hdist w hw (j : ℤ)
        have heq : -(w - (((j : ℤ) : ℂ) + 1 / 2)) = 1 / 2 + -w + (j : ℂ) := by push_cast; ring
        rw [← norm_neg, heq, h0, norm_zero] at hd; linarith
      have hB_diff : DifferentiableAt ℂ (fun z : ℂ => B k z (-z)) w := by
        unfold B
        refine DifferentiableAt.fun_div ?_ ?_ ?_
        · have h1 := differentiableAt_poch 1 3 k w
          have h2 : DifferentiableAt ℂ (fun z : ℂ => poch (1 + 3 * -z) k) w := by
            convert differentiableAt_poch 1 (-3) k w using 1; ext z; ring_nf
          exact ((differentiableAt_const _).fun_mul h1).fun_mul h2
        · have h1 : DifferentiableAt ℂ (fun z : ℂ => poch (1 + 3 * (z + -z)) (2 * k + 1)) w := by
            simp only [add_neg_cancel, mul_zero, add_zero]; exact differentiableAt_const _
          have h2 : DifferentiableAt ℂ (fun z : ℂ => poch (1 / 2 + z) (k + 1)) w := by
            convert differentiableAt_poch (1 / 2) 1 (k + 1) w using 1; ext z; ring_nf
          have h3 : DifferentiableAt ℂ (fun z : ℂ => poch (1 / 2 + -z) (k + 1)) w := by
            convert differentiableAt_poch (1 / 2) (-1) (k + 1) w using 1; ext z; ring_nf
          exact ((((differentiableAt_const _).fun_mul h1).fun_mul h2).fun_mul h3).fun_mul
            (differentiableAt_const _)
        · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hden1) hden2) hden3)
            (pow_ne_zero _ (by norm_num))
      have hT_diffAt : DifferentiableAt ℂ (fun z : ℂ => T k z (-z)) w := by
        unfold T
        simp only [add_neg_cancel, mul_zero, add_zero]
        exact (differentiableAt_const _).fun_mul hB_diff
      exact hT_diffAt.differentiableWithinAt
    have hbound : ∀ k w, w ∈ Metric.ball z₀ δ →
        ‖T k w (-w)‖ ≤ ((8 * (k : ℝ) + 5) / 8) * (1 / (9 * δ ^ 2)) * (C * (2 / 3 : ℝ) ^ k) := by
      intro k w hw
      rw [T_neg_eq, norm_mul, norm_mul, norm_mul, norm_neg]
      have hw_norm : ‖w‖ ≤ ‖z₀‖ + δ := by
        have h1 : ‖w - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have := norm_add_le (w - z₀) z₀
        simp only [sub_add_cancel] at this
        linarith
      have hdist_j : ∀ j : ℕ, δ ≤ ‖(j : ℂ) + 3 / 2 + w‖ ∧ δ ≤ ‖(j : ℂ) + 3 / 2 - w‖ := by
        intro j
        constructor
        · have hd := hdist w hw (-(j : ℤ) - 2)
          have heq : w - (((-(j : ℤ) - 2 : ℤ) : ℂ) + 1 / 2) = (j : ℂ) + 3 / 2 + w := by push_cast; ring
          rwa [heq] at hd
        · have hd := hdist w hw ((j : ℤ) + 1)
          have heq : -(w - (((j : ℤ) + 1 : ℤ) + 1 / 2)) = (j : ℂ) + 3 / 2 - w := by push_cast; ring
          rw [← norm_neg, heq] at hd; exact hd
      have hlin : ‖(8 * (k : ℂ) + 5) / 2‖ = (8 * (k : ℝ) + 5) / 2 := by
        have : (8 * (k : ℂ) + 5) / 2 = ((((8 * (k : ℝ) + 5) / 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hbase := base_coeff_norm_le k
      have h0 : ‖(1 : ℂ) / (9 * (1 / 2 + w) * (1 / 2 - w))‖ ≤ 1 / (9 * δ ^ 2) := by
        rw [norm_div, norm_one, norm_mul, norm_mul]
        have h9 : ‖(9 : ℂ)‖ = 9 := by norm_num
        rw [h9]
        have h1 : δ ≤ ‖1 / 2 + w‖ := by
          have hd := hdist w hw (-1)
          have heq : w - (((-1 : ℤ) : ℂ) + 1 / 2) = 1 / 2 + w := by push_cast; ring
          rwa [heq] at hd
        have h2 : δ ≤ ‖1 / 2 - w‖ := by
          have hd := hdist w hw 0
          have heq : -(w - (((0 : ℤ) : ℂ) + 1 / 2)) = 1 / 2 - w := by push_cast; ring
          rw [← norm_neg, heq] at hd; exact hd
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have hp := hprod w hw_norm hdist_j k
      rw [hlin]
      calc ((8 * (k : ℝ) + 5) / 2) * ‖poch (-1 / 2) (2 * k + 2) / poch 1 (2 * k + 1)‖ *
            ‖(1 : ℂ) / (9 * (1 / 2 + w) * (1 / 2 - w))‖ * ‖∏ j ∈ Finset.range k, ratioFactor j w‖
          ≤ ((8 * (k : ℝ) + 5) / 2) * (1 / 4) * (1 / (9 * δ ^ 2)) * (C * (2 / 3 : ℝ) ^ k) := by
            gcongr
        _ = ((8 * (k : ℝ) + 5) / 8) * (1 / (9 * δ ^ 2)) * (C * (2 / 3 : ℝ) ^ k) := by ring
    exact Complex.differentiableOn_tsum_of_summable_norm hu hT_diff Metric.isOpen_ball hbound
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).differentiableWithinAt

noncomputable def fDiag (z : ℂ) : ℂ := z * S z (-z)

lemma fDiag_differentiableOn_D : DifferentiableOn ℂ fDiag D :=
  differentiableOn_id.mul S_diag_differentiableOn_D

lemma fDiag_add_one {z : ℂ} (hz : z ∈ D) : fDiag (z + 1) = fDiag z := by
  -- First prove away from the 4 exceptional points {0, -1, -1/3, -2/3}
  have hgen : ∀ w ∈ D, w ≠ 0 → w ≠ -1 → 1 + 3 * w ≠ 0 → 2 + 3 * w ≠ 0 → fDiag (w + 1) = fDiag w := by
    intro w hw hw0 hw1 hw13 hw23
    have hw33 : 3 + 3 * w ≠ 0 := fun h => hw1 (by linear_combination h / 3)
    have hha : ∀ n : ℕ, (n : ℂ) + 1 / 2 + w ≠ 0 := fun n h0 => hw (-(n : ℤ) - 1) (by push_cast; linear_combination h0)
    have hhb : ∀ n : ℕ, (n : ℂ) + 1 / 2 + -w ≠ 0 := fun n h0 => hw (n : ℤ) (by linear_combination -h0)
    have hhs : ∀ n : ℕ, (n : ℂ) + 1 + 3 * (w + -w) ≠ 0 := fun n => by
      simp only [add_neg_cancel, mul_zero, add_zero]
      exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
    have h1 := S_shift w (-w) hhs hha hhb hw13 hw23 hw33 (by simp)
    have hha' : ∀ n : ℕ, (n : ℂ) + 1 / 2 + (-w - 1) ≠ 0 := fun n h0 =>
      hw ((n : ℤ) - 1) (by push_cast; linear_combination -h0)
    have hhb' : ∀ n : ℕ, (n : ℂ) + 1 / 2 + (w + 1) ≠ 0 := fun n h0 =>
      hw (-(n : ℤ) - 2) (by push_cast; linear_combination h0)
    have hhs' : ∀ n : ℕ, (n : ℂ) + 1 + 3 * ((-w - 1) + (w + 1)) ≠ 0 := fun n => by
      have : (-w - 1) + (w + 1) = 0 := by ring
      rw [this, mul_zero, add_zero]
      exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
    have hw1' : 1 + 3 * (-w - 1) ≠ 0 := fun h => hw23 (by linear_combination -h)
    have hw2' : 2 + 3 * (-w - 1) ≠ 0 := fun h => hw13 (by linear_combination -h)
    have hw3' : 3 + 3 * (-w - 1) ≠ 0 := fun h => hw0 (by linear_combination -h / 3)
    have h2 := S_shift (-w - 1) (w + 1) hhs' hha' hhb' hw1' hw2' hw3' (by ring_nf; norm_num)
    have hsym1 : S (-w - 1 + 1) (w + 1) = S (w + 1) (-w) := by
      have : -w - 1 + 1 = -w := by ring
      rw [this, S_symm]
    have hsym2 : S (-w - 1) (w + 1) = S (w + 1) (-(w + 1)) := by
      rw [S_symm]; congr 1; ring
    rw [hsym1, hsym2] at h2
    -- Check Q w (-w) = Q (-w - 1) (w + 1) and R w (-w) / R (-w - 1) (w + 1) = w / (w + 1)
    have hQ : Q w (-w) = Q (-w - 1) (w + 1) := by
      unfold Q
      have hs0 : w + -w = 0 := by ring
      have hs1 : (-w - 1) + (w + 1) = 0 := by ring
      rw [hs0, hs1]
      have h12 : (1 / 2 : ℂ) + 0 ≠ 0 := by norm_num
      have hd1 : (1 + 3 * w) * (2 + 3 * w) * (3 + 3 * w) * (1 / 2 + (0 : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hw13 hw23) hw33) h12
      have hd2 : (1 + 3 * (-w - 1)) * (2 + 3 * (-w - 1)) * (3 + 3 * (-w - 1)) * (1 / 2 + (0 : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hw1' hw2') hw3') h12
      rw [div_eq_div_iff hd1 hd2]
      ring
    have hR : (w + 1) * R w (-w) = w * R (-w - 1) (w + 1) := by
      unfold R
      have hs0 : w + -w = 0 := by ring
      have hs1 : (-w - 1) + (w + 1) = 0 := by ring
      rw [hs0, hs1, mul_div_assoc', mul_div_assoc']
      have h12 : (1 / 2 : ℂ) + 0 ≠ 0 := by norm_num
      have hd1 : (1 + 3 * w) * (2 + 3 * w) * (3 + 3 * w) * (1 / 2 + (0 : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hw13 hw23) hw33) h12
      have hd2 : (1 + 3 * (-w - 1)) * (2 + 3 * (-w - 1)) * (3 + 3 * (-w - 1)) * (1 / 2 + (0 : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hw1' hw2') hw3') h12
      rw [div_eq_div_iff hd1 hd2]
      ring
    have hR_ne : R (-w - 1) (w + 1) ≠ 0 := by
      unfold R
      have hs1 : (-w - 1) + (w + 1) = 0 := by ring
      rw [hs1]
      have hnum : (1 + 3 * (0 : ℂ)) * (2 + 3 * 0) * (3 + 3 * 0) * (1 / 2 + (-w - 1)) ≠ 0 := by
        have h12w : 1 / 2 + (-w - 1) ≠ 0 := fun h => hw (-1) (by push_cast; linear_combination -h)
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num)) (by norm_num)) h12w
      have hden : (1 + 3 * (-w - 1)) * (2 + 3 * (-w - 1)) * (3 + 3 * (-w - 1)) * (1 / 2 + (0 : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hw1' hw2') hw3') (by norm_num)
      exact div_ne_zero hnum hden
    have heq : R (-w - 1) (w + 1) * S (w + 1) (-(w + 1)) = R w (-w) * S w (-w) := by
      linear_combination h1 - h2 + hQ
    have hmul : R (-w - 1) (w + 1) * ((w + 1) * S (w + 1) (-(w + 1))) =
        R (-w - 1) (w + 1) * (w * S w (-w)) := by
      calc R (-w - 1) (w + 1) * ((w + 1) * S (w + 1) (-(w + 1)))
          = (w + 1) * (R (-w - 1) (w + 1) * S (w + 1) (-(w + 1))) := by ring
        _ = (w + 1) * (R w (-w) * S w (-w)) := by rw [heq]
        _ = ((w + 1) * R w (-w)) * S w (-w) := by ring
        _ = (w * R (-w - 1) (w + 1)) * S w (-w) := by rw [hR]
        _ = R (-w - 1) (w + 1) * (w * S w (-w)) := by ring
    exact mul_left_cancel₀ hR_ne hmul
  -- Extend to all z ∈ D by continuity on the punctured neighborhood 𝓝[≠] z
  have hc1 : ContinuousAt (fun w => fDiag (w + 1)) z := by
    have hadd : ContinuousAt (fun w : ℂ => w + 1) z := continuousAt_id.add continuousAt_const
    have hz1 : z + 1 ∈ D := by simpa using mem_D_add_int hz 1
    have hf : ContinuousAt fDiag (z + 1) :=
      fDiag_differentiableOn_D.continuousOn.continuousAt (isOpen_D.mem_nhds hz1)
    exact ContinuousAt.comp (g := fDiag) (f := fun w : ℂ => w + 1) hf hadd
  have hc2 : ContinuousAt fDiag z :=
    fDiag_differentiableOn_D.continuousOn.continuousAt (isOpen_D.mem_nhds hz)
  have hev : (fun w => fDiag (w + 1)) =ᶠ[𝓝[≠] z] fDiag := by
    have hD_nhds : D ∈ 𝓝[≠] z := nhdsWithin_le_nhds (isOpen_D.mem_nhds hz)
    have hne : ({0, -1, -(1 / 3 : ℂ), -(2 / 3 : ℂ)} : Set ℂ)ᶜ ∈ 𝓝[≠] z := by
      have hopen : IsOpen ({0, -1, -(1 / 3 : ℂ), -(2 / 3 : ℂ)} : Set ℂ)ᶜ :=
        (Set.toFinite _).isClosed.isOpen_compl
      rw [mem_nhdsWithin]
      refine ⟨({0, -1, -(1 / 3 : ℂ), -(2 / 3 : ℂ)} : Set ℂ)ᶜ ∪ {z}, ?_, Set.mem_union_right _ rfl, ?_⟩
      · have : ({0, -1, -(1 / 3 : ℂ), -(2 / 3 : ℂ)} : Set ℂ)ᶜ ∪ {z} =
            (({0, -1, -(1 / 3 : ℂ), -(2 / 3 : ℂ)} : Set ℂ) \ {z})ᶜ := by
          ext x; simp [or_iff_not_imp_right]
        rw [this]
        exact ((Set.toFinite _).subset Set.sdiff_subset).isClosed.isOpen_compl
      · intro x hx
        rcases hx.1 with h | rfl
        · exact h
        · exact absurd rfl hx.2
    filter_upwards [hD_nhds, hne] with w hwD hwne
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwne
    exact hgen w hwD hwne.1 hwne.2.1
      (fun h => hwne.2.2.1 (by linear_combination h / 3))
      (fun h => hwne.2.2.2 (by linear_combination h / 3))
  have ht1 : Tendsto (fun w => fDiag (w + 1)) (𝓝[≠] z) (𝓝 (fDiag (z + 1))) :=
    hc1.tendsto.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto fDiag (𝓝[≠] z) (𝓝 (fDiag z)) :=
    hc2.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)

lemma fDiag_add_int {z : ℂ} (hz : z ∈ D) (n : ℤ) : fDiag (z + (n : ℂ)) = fDiag z := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have hmem : z + (n : ℂ) ∈ D := by simpa using mem_D_add_int hz (n : ℤ)
    rw [← add_assoc, fDiag_add_one hmem, ih]
  | pred n ih =>
    have hmem : z + (((-(n : ℤ) - 1 : ℤ) : ℂ)) ∈ D := mem_D_add_int hz (-(n : ℤ) - 1)
    have hstep := fDiag_add_one hmem
    have h1 : z + (((-(n : ℤ) - 1 : ℤ) : ℂ)) + 1 = z + ((-(n : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [h1] at hstep
    exact hstep.symm.trans ih

/-- Regularized terms `(z - 1/2) * z * T k z (-z)` with `1/2 - z` cancelled. -/
noncomputable def T_reg (k : ℕ) (z : ℂ) : ℂ :=
  ((8 * (k : ℂ) + 5) / 2) * (poch (-1 / 2) (2 * k + 2) / poch 1 (2 * k + 1)) *
    (z / (9 * (1 / 2 + z))) * (∏ j ∈ Finset.range k, ratioFactor j z)

noncomputable def F_reg (z : ℂ) : ℂ := ∑' k : ℕ, T_reg k z

lemma T_reg_eq_mul_T (k : ℕ) {z : ℂ} (hz : z ≠ 1 / 2) :
    T_reg k z = (z - 1 / 2) * (z * T k z (-z)) := by
  rw [T_neg_eq]
  unfold T_reg
  have hne : 1 / 2 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hfrac : z / (9 * (1 / 2 + z)) = (z - 1 / 2) * (z * -(1 / (9 * (1 / 2 + z) * (1 / 2 - z)))) := by
    have h1 : (z - 1 / 2) * (z * -(1 / (9 * (1 / 2 + z) * (1 / 2 - z)))) =
        (z * (1 / 2 - z)) / ((9 * (1 / 2 + z)) * (1 / 2 - z)) := by ring
    rw [h1, mul_div_mul_right _ _ hne]
  rw [hfrac]
  ring

lemma F_reg_differentiableOn : DifferentiableOn ℂ F_reg (Metric.ball (1 / 2 : ℂ) (1 / 4)) := by
  obtain ⟨C, hC0, hprod⟩ := prod_ratioFactor_norm_le (K := 1) (δ := 1 / 4) (by norm_num) (by norm_num)
  have hu : Summable (fun k : ℕ => ((8 * (k : ℝ) + 5) / 8) * (1 / 2) * (C * (2 / 3 : ℝ) ^ k)) := by
    have h1 : Summable (fun k : ℕ => (k : ℝ) * (2 / 3 : ℝ) ^ k) := by
      simpa [pow_one] using
        (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2 / 3 : ℝ)) (by norm_num))
    have h0 : Summable (fun k : ℕ => (2 / 3 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact ((h1.mul_left (C / 2)).add (h0.mul_left (5 * C / 16))).congr fun k => by ring
  have hdist_ball : ∀ w ∈ Metric.ball (1 / 2 : ℂ) (1 / 4),
      ‖w‖ ≤ 1 ∧ (1 / 2 : ℝ) ≤ ‖1 / 2 + w‖ ∧
      ∀ j : ℕ, (1 / 4 : ℝ) ≤ ‖(j : ℂ) + 3 / 2 + w‖ ∧ (1 / 4 : ℝ) ≤ ‖(j : ℂ) + 3 / 2 - w‖ := by
    intro w hw
    have hw' : ‖w - 1 / 2‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hwre1 : (1 / 4 : ℝ) < w.re := by
      have := (neg_le_abs (w - 1 / 2).re).trans (abs_re_le_norm (w - 1 / 2))
      simp only [sub_re, div_ofNat_re, one_re] at this; linarith
    have hwre2 : w.re < 3 / 4 := by
      have := (le_abs_self (w - 1 / 2).re).trans (abs_re_le_norm (w - 1 / 2))
      simp only [sub_re, div_ofNat_re, one_re] at this; linarith
    refine ⟨?_, ?_, fun j => ⟨?_, ?_⟩⟩
    · have := norm_add_le (w - 1 / 2) (1 / 2)
      simp only [sub_add_cancel] at this
      have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith
    · calc (1 / 2 : ℝ) ≤ (1 / 2 + w).re := by simp only [add_re, div_ofNat_re, one_re]; linarith
        _ ≤ ‖1 / 2 + w‖ := Complex.re_le_norm _
    · calc (1 / 4 : ℝ) ≤ ((j : ℂ) + 3 / 2 + w).re := by
            simp only [add_re, natCast_re, div_ofNat_re, re_ofNat]
            linarith [Nat.cast_nonneg (α := ℝ) j]
        _ ≤ ‖(j : ℂ) + 3 / 2 + w‖ := Complex.re_le_norm _
    · calc (1 / 4 : ℝ) ≤ ((j : ℂ) + 3 / 2 - w).re := by
            simp only [sub_re, add_re, natCast_re, div_ofNat_re, re_ofNat]
            linarith [Nat.cast_nonneg (α := ℝ) j]
        _ ≤ ‖(j : ℂ) + 3 / 2 - w‖ := Complex.re_le_norm _
  have hdiff : ∀ k : ℕ, DifferentiableOn ℂ (T_reg k) (Metric.ball (1 / 2 : ℂ) (1 / 4)) := by
    intro k w hw
    have hb := hdist_ball w hw
    have hprod_diff : DifferentiableAt ℂ (fun z : ℂ => ∏ j ∈ Finset.range k, ratioFactor j z) w := by
      induction k with
      | zero => simp [differentiableAt_const]
      | succ k ih =>
        simp_rw [Finset.prod_range_succ]
        refine ih.fun_mul ?_
        unfold ratioFactor
        have hd1 : (k : ℂ) + 3 / 2 + w ≠ 0 := by
          intro h; have := (hb.2.2 k).1; rw [h, norm_zero] at this; linarith
        have hd2 : (k : ℂ) + 3 / 2 - w ≠ 0 := by
          intro h; have := (hb.2.2 k).2; rw [h, norm_zero] at this; linarith
        refine DifferentiableAt.fun_div ?_ ?_ (mul_ne_zero (mul_ne_zero (by norm_num) hd1) hd2)
        · exact ((differentiableAt_const _).fun_add (differentiableAt_id.const_mul _)).fun_mul
            ((differentiableAt_const _).fun_sub (differentiableAt_id.const_mul _))
        · exact ((differentiableAt_const _).fun_mul ((differentiableAt_const _).fun_add differentiableAt_id)).fun_mul
            ((differentiableAt_const _).fun_sub differentiableAt_id)
    have h12w : 1 / 2 + w ≠ 0 := by intro h; have := hb.2.1; rw [h, norm_zero] at this; linarith
    have hfac : DifferentiableAt ℂ (fun z : ℂ => z / (9 * (1 / 2 + z))) w :=
      differentiableAt_id.fun_div
        ((differentiableAt_const _).fun_mul ((differentiableAt_const _).fun_add differentiableAt_id))
        (mul_ne_zero (by norm_num) h12w)
    exact (((differentiableAt_const _).fun_mul hfac).fun_mul hprod_diff).differentiableWithinAt
  have hbound : ∀ k w, w ∈ Metric.ball (1 / 2 : ℂ) (1 / 4) →
      ‖T_reg k w‖ ≤ ((8 * (k : ℝ) + 5) / 8) * (1 / 2) * (C * (2 / 3 : ℝ) ^ k) := by
    intro k w hw
    have hb := hdist_ball w hw
    unfold T_reg
    rw [norm_mul, norm_mul, norm_mul]
    have hlin : ‖(8 * (k : ℂ) + 5) / 2‖ = (8 * (k : ℝ) + 5) / 2 := by
      have : (8 * (k : ℂ) + 5) / 2 = ((((8 * (k : ℝ) + 5) / 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hfac : ‖w / (9 * (1 / 2 + w))‖ ≤ 1 / 2 := by
      rw [norm_div, norm_mul]
      have h9 : ‖(9 : ℂ)‖ = 9 := by norm_num
      rw [h9]
      calc ‖w‖ / (9 * ‖1 / 2 + w‖) ≤ 1 / (9 * (1 / 2)) :=
            div_le_div₀ (by norm_num) hb.1 (by norm_num) (by linarith [hb.2.1])
        _ ≤ 1 / 2 := by norm_num
    have hbase := base_coeff_norm_le k
    have hp := hprod w hb.1 hb.2.2 k
    rw [hlin]
    calc ((8 * (k : ℝ) + 5) / 2) * ‖poch (-1 / 2) (2 * k + 2) / poch 1 (2 * k + 1)‖ *
          ‖w / (9 * (1 / 2 + w))‖ * ‖∏ j ∈ Finset.range k, ratioFactor j w‖
        ≤ ((8 * (k : ℝ) + 5) / 2) * (1 / 4) * (1 / 2) * (C * (2 / 3 : ℝ) ^ k) := by gcongr
      _ = ((8 * (k : ℝ) + 5) / 8) * (1 / 2) * (C * (2 / 3 : ℝ) ^ k) := by ring
  exact Complex.differentiableOn_tsum_of_summable_norm hu hdiff Metric.isOpen_ball hbound

lemma F_reg_eq_mul_fDiag {z : ℂ} (hz : z ≠ 1 / 2) :
    F_reg z = (z - 1 / 2) * fDiag z := by
  unfold F_reg fDiag S
  simp_rw [T_reg_eq_mul_T _ hz, ← mul_assoc]
  rw [tsum_mul_left, mul_assoc]

lemma cos_pi_mul_ne_zero_of_mem_D {z : ℂ} (hz : z ∈ D) :
    Complex.cos ((Real.pi : ℂ) * z) ≠ 0 := by
  intro h
  rw [Complex.cos_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply hz k
  apply mul_left_cancel₀ hpi
  linear_combination hk

lemma cos_pi_mul_add_int_tan (z : ℂ) (n : ℤ) :
    Complex.tan ((Real.pi : ℂ) * (z + (n : ℂ))) = Complex.tan ((Real.pi : ℂ) * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (Real.pi : ℂ) * (z + (((n : ℤ) + 1 : ℤ) : ℂ)) =
        (Real.pi : ℂ) * (z + ((n : ℤ) : ℂ)) + (Real.pi : ℂ) := by
      push_cast; ring
    rw [h1, Complex.tan_add_pi, ih]
  | pred n ih =>
    have h1 : (Real.pi : ℂ) * (z + ((-(n : ℤ) : ℤ) : ℂ)) =
        (Real.pi : ℂ) * (z + (((-(n : ℤ) - 1 : ℤ) : ℂ))) + (Real.pi : ℂ) := by
      push_cast; ring
    rw [← ih, h1, Complex.tan_add_pi]

lemma ratioFactor_strip_le_one {z : ℂ} (hre : |z.re| ≤ 1 / 2) (him : 2 ≤ |z.im|) (j : ℕ) :
    ‖ratioFactor j z‖ ≤ 1 := by
  unfold ratioFactor
  rw [norm_div, norm_mul, norm_mul, norm_mul]
  have h9 : ‖(9 : ℂ)‖ = 9 := by norm_num
  rw [h9]
  have hre1 : -(1 / 2 : ℝ) ≤ z.re := (abs_le.mp hre).1
  have hre2 : z.re ≤ 1 / 2 := (abs_le.mp hre).2
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : ‖(j : ℂ) + 1 + 3 * z‖ ^ 2 ≤ 9 * ‖(j : ℂ) + 3 / 2 + z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, add_im, natCast_re, natCast_im, one_re, one_im, mul_re, mul_im,
      re_ofNat, im_ofNat, div_ofNat_re, div_ofNat_im, zero_mul, sub_zero, add_zero, zero_add]
    nlinarith
  have h2 : ‖(j : ℂ) + 1 - 3 * z‖ ^ 2 ≤ 9 * ‖(j : ℂ) + 3 / 2 - z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, natCast_re, natCast_im, one_re, one_im, mul_re, mul_im,
      re_ofNat, im_ofNat, div_ofNat_re, div_ofNat_im, zero_mul, sub_zero, add_zero, zero_add]
    nlinarith
  have h1' : ‖(j : ℂ) + 1 + 3 * z‖ ≤ 3 * ‖(j : ℂ) + 3 / 2 + z‖ := by
    nlinarith [norm_nonneg ((j : ℂ) + 1 + 3 * z), norm_nonneg ((j : ℂ) + 3 / 2 + z)]
  have h2' : ‖(j : ℂ) + 1 - 3 * z‖ ≤ 3 * ‖(j : ℂ) + 3 / 2 - z‖ := by
    nlinarith [norm_nonneg ((j : ℂ) + 1 - 3 * z), norm_nonneg ((j : ℂ) + 3 / 2 - z)]
  have hden_pos : 0 < 9 * ‖(j : ℂ) + 3 / 2 + z‖ * ‖(j : ℂ) + 3 / 2 - z‖ := by
    have ha : 0 < ‖(j : ℂ) + 3 / 2 + z‖ := lt_of_lt_of_le (by linarith : (0 : ℝ) < |z.im|)
      (by simpa [Complex.add_im] using Complex.abs_im_le_norm ((j : ℂ) + 3 / 2 + z))
    have hb : 0 < ‖(j : ℂ) + 3 / 2 - z‖ := lt_of_lt_of_le (by linarith : (0 : ℝ) < |z.im|)
      (by simpa [Complex.sub_im, Complex.add_im, abs_neg] using Complex.abs_im_le_norm ((j : ℂ) + 3 / 2 - z))
    positivity
  rw [div_le_one hden_pos]
  nlinarith [norm_nonneg ((j : ℂ) + 1 + 3 * z), norm_nonneg ((j : ℂ) + 1 - 3 * z)]

lemma ratioFactor_strip_le_two_thirds {z : ℂ} (hre : |z.re| ≤ 1 / 2) (him : 2 ≤ |z.im|)
    {j : ℕ} (hj : 2 * |z.im| + 2 ≤ (j : ℝ)) :
    ‖ratioFactor j z‖ ≤ 2 / 3 := by
  unfold ratioFactor
  rw [norm_div, norm_mul, norm_mul, norm_mul]
  have h9 : ‖(9 : ℂ)‖ = 9 := by norm_num
  rw [h9]
  have hre1 : -(1 / 2 : ℝ) ≤ z.re := (abs_le.mp hre).1
  have hre2 : z.re ≤ 1 / 2 := (abs_le.mp hre).2
  have hsq_im : z.im ^ 2 ≤ ((j : ℝ) + 1) ^ 2 / 4 := by
    have h1 : |z.im| ≤ ((j : ℝ) + 1) / 2 := by linarith
    have h2 : |z.im| ^ 2 ≤ (((j : ℝ) + 1) / 2) ^ 2 := by nlinarith [abs_nonneg z.im]
    rw [sq_abs] at h2; linarith
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := by linarith [abs_nonneg z.im]
  have h1 : ‖(j : ℂ) + 1 + 3 * z‖ ^ 2 ≤ 6 * ‖(j : ℂ) + 3 / 2 + z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, add_im, natCast_re, natCast_im, one_re, one_im, mul_re, mul_im,
      re_ofNat, im_ofNat, div_ofNat_re, div_ofNat_im, zero_mul, sub_zero, add_zero, zero_add]
    nlinarith
  have h2 : ‖(j : ℂ) + 1 - 3 * z‖ ^ 2 ≤ 6 * ‖(j : ℂ) + 3 / 2 - z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, natCast_re, natCast_im, one_re, one_im, mul_re, mul_im,
      re_ofNat, im_ofNat, div_ofNat_re, div_ofNat_im, zero_mul, sub_zero, add_zero, zero_add]
    nlinarith
  have hprod_sq : (‖(j : ℂ) + 1 + 3 * z‖ * ‖(j : ℂ) + 1 - 3 * z‖) ^ 2 ≤
      (6 * ‖(j : ℂ) + 3 / 2 + z‖ * ‖(j : ℂ) + 3 / 2 - z‖) ^ 2 := by
    calc (‖(j : ℂ) + 1 + 3 * z‖ * ‖(j : ℂ) + 1 - 3 * z‖) ^ 2
        = ‖(j : ℂ) + 1 + 3 * z‖ ^ 2 * ‖(j : ℂ) + 1 - 3 * z‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (6 * ‖(j : ℂ) + 3 / 2 + z‖ ^ 2) * (6 * ‖(j : ℂ) + 3 / 2 - z‖ ^ 2) :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ = (6 * ‖(j : ℂ) + 3 / 2 + z‖ * ‖(j : ℂ) + 3 / 2 - z‖) ^ 2 := by ring
  have hprod_le : ‖(j : ℂ) + 1 + 3 * z‖ * ‖(j : ℂ) + 1 - 3 * z‖ ≤
      6 * ‖(j : ℂ) + 3 / 2 + z‖ * ‖(j : ℂ) + 3 / 2 - z‖ :=
    le_of_sq_le_sq hprod_sq (by positivity)
  have hden_pos : 0 < 9 * ‖(j : ℂ) + 3 / 2 + z‖ * ‖(j : ℂ) + 3 / 2 - z‖ := by
    have ha : 0 < ‖(j : ℂ) + 3 / 2 + z‖ := lt_of_lt_of_le (by linarith : (0 : ℝ) < |z.im|)
      (by simpa [Complex.add_im] using Complex.abs_im_le_norm ((j : ℂ) + 3 / 2 + z))
    have hb : 0 < ‖(j : ℂ) + 3 / 2 - z‖ := lt_of_lt_of_le (by linarith : (0 : ℝ) < |z.im|)
      (by simpa [Complex.sub_im, Complex.add_im, abs_neg] using Complex.abs_im_le_norm ((j : ℂ) + 3 / 2 - z))
    positivity
  rw [div_le_iff₀ hden_pos]
  linarith

/-- Vertical strip bound for `‖fDiag z‖` when `|z.re| ≤ 1/2` and `|z.im| ≥ 2`. -/
lemma fDiag_strip_bound {z : ℂ} (hre : |z.re| ≤ 1 / 2) (him : 2 ≤ |z.im|) :
    ‖fDiag z‖ ≤ ((Nat.ceil (2 * |z.im|) + 2 : ℕ) : ℝ) ^ 2 +
      3 * ((Nat.ceil (2 * |z.im|) + 2 : ℕ) : ℝ) + 9 := by
  set M : ℕ := Nat.ceil (2 * |z.im|) + 2
  have hM_ge : 2 * |z.im| + 2 ≤ (M : ℝ) := by
    have := Nat.le_ceil (2 * |z.im|)
    simp only [M, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hfac_le1 : ∀ j : ℕ, ‖ratioFactor j z‖ ≤ 1 := ratioFactor_strip_le_one hre him
  have hfac_le23 : ∀ j ≥ M, ‖ratioFactor j z‖ ≤ 2 / 3 := fun j hj =>
    ratioFactor_strip_le_two_thirds hre him (le_trans hM_ge (by exact_mod_cast hj))
  -- Bound the prefactor ‖z / (9 * (1/2 + z) * (1/2 - z))‖ ≤ 1
  have hpref : ‖z‖ * ‖(1 : ℂ) / (9 * (1 / 2 + z) * (1 / 2 - z))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, norm_mul]
    have h9 : ‖(9 : ℂ)‖ = 9 := by norm_num
    rw [h9]
    have hz_le : ‖z‖ ≤ 2 * |z.im| := by
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      linarith
    have hd1 : |z.im| ≤ ‖1 / 2 + z‖ := by
      simpa [Complex.add_im] using Complex.abs_im_le_norm (1 / 2 + z)
    have hd2 : |z.im| ≤ ‖1 / 2 - z‖ := by
      simpa [Complex.sub_im, abs_neg] using Complex.abs_im_le_norm (1 / 2 - z)
    have hden_pos : 0 < 9 * ‖1 / 2 + z‖ * ‖1 / 2 - z‖ := by
      have : 0 < |z.im| := by linarith
      nlinarith
    rw [mul_one_div, div_le_one hden_pos]
    nlinarith
  -- Bound each term ‖z * T k z (-z)‖
  have hterm_all : ∀ k : ℕ, ‖z * T k z (-z)‖ ≤ ((k : ℝ) + 1) * (∏ j ∈ Finset.range k, ‖ratioFactor j z‖) := by
    intro k
    rw [T_neg_eq, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_prod]
    have hlin : ‖(8 * (k : ℂ) + 5) / 2‖ = (8 * (k : ℝ) + 5) / 2 := by
      have : (8 * (k : ℂ) + 5) / 2 = ((((8 * (k : ℝ) + 5) / 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbase := base_coeff_norm_le k
    rw [hlin]
    have h1 : ((8 * (k : ℝ) + 5) / 2) * ‖poch (-1 / 2) (2 * k + 2) / poch 1 (2 * k + 1)‖ ≤ (k : ℝ) + 1 := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hp_nn : 0 ≤ ∏ j ∈ Finset.range k, ‖ratioFactor j z‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    calc ‖z‖ * (((8 * (k : ℝ) + 5) / 2) * ‖poch (-1 / 2) (2 * k + 2) / poch 1 (2 * k + 1)‖ *
          ‖(1 : ℂ) / (9 * (1 / 2 + z) * (1 / 2 - z))‖ * ∏ j ∈ Finset.range k, ‖ratioFactor j z‖)
        = (‖z‖ * ‖(1 : ℂ) / (9 * (1 / 2 + z) * (1 / 2 - z))‖) *
          (((8 * (k : ℝ) + 5) / 2) * ‖poch (-1 / 2) (2 * k + 2) / poch 1 (2 * k + 1)‖) *
          (∏ j ∈ Finset.range k, ‖ratioFactor j z‖) := by ring
      _ ≤ 1 * ((k : ℝ) + 1) * (∏ j ∈ Finset.range k, ‖ratioFactor j z‖) := by
          gcongr
      _ = ((k : ℝ) + 1) * (∏ j ∈ Finset.range k, ‖ratioFactor j z‖) := by rw [one_mul]
  -- Split tsum at M
  have hsum : Summable (fun k : ℕ => ‖z * T k z (-z)‖) := ((summable_T z (-z)).mul_left z).norm
  have hsplit := hsum.sum_add_tsum_nat_add M
  have hhead : ∑ k ∈ Finset.range M, ‖z * T k z (-z)‖ ≤ (M : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.range M, ‖z * T k z (-z)‖
        ≤ ∑ _k ∈ Finset.range M, (M : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : ((k : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
          have hp1 : ∏ j ∈ Finset.range k, ‖ratioFactor j z‖ ≤ 1 :=
            Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => hfac_le1 j
          calc ‖z * T k z (-z)‖ ≤ ((k : ℝ) + 1) * (∏ j ∈ Finset.range k, ‖ratioFactor j z‖) := hterm_all k
            _ ≤ (M : ℝ) * 1 := mul_le_mul hk' hp1 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
            _ = (M : ℝ) := mul_one _
      _ = (M : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  have htail_bound : ∀ r : ℕ, ‖z * T (r + M) z (-z)‖ ≤ ((M : ℝ) + (r : ℝ) + 1) * (2 / 3 : ℝ) ^ r := by
    intro r
    have hsplit_r : Finset.range (r + M) = Finset.range M ∪ Finset.Ico M (r + M) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj_r : Disjoint (Finset.range M) (Finset.Ico M (r + M)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hp : ∏ j ∈ Finset.range (r + M), ‖ratioFactor j z‖ ≤ (2 / 3 : ℝ) ^ r := by
      rw [hsplit_r, Finset.prod_union hdisj_r]
      have h1 : ∏ j ∈ Finset.range M, ‖ratioFactor j z‖ ≤ 1 :=
        Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => hfac_le1 j
      have h2 : ∏ j ∈ Finset.Ico M (r + M), ‖ratioFactor j z‖ ≤ (2 / 3 : ℝ) ^ r := by
        calc _ ≤ ∏ _j ∈ Finset.Ico M (r + M), (2 / 3 : ℝ) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => hfac_le23 j (Finset.mem_Ico.mp hj).1
          _ = (2 / 3 : ℝ) ^ r := by rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel]
      calc _ ≤ 1 * (2 / 3 : ℝ) ^ r := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        _ = (2 / 3 : ℝ) ^ r := one_mul _
    calc ‖z * T (r + M) z (-z)‖
        ≤ (((r + M : ℕ) : ℝ) + 1) * (∏ j ∈ Finset.range (r + M), ‖ratioFactor j z‖) := hterm_all (r + M)
      _ ≤ (((r + M : ℕ) : ℝ) + 1) * (2 / 3 : ℝ) ^ r := by gcongr
      _ = ((M : ℝ) + (r : ℝ) + 1) * (2 / 3 : ℝ) ^ r := by push_cast; ring
  have hsum_geom : HasSum (fun r : ℕ => (2 / 3 : ℝ) ^ r) 3 := by
    have := hasSum_geometric_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have hsum_rgeom : HasSum (fun r : ℕ => (r : ℝ) * (2 / 3 : ℝ) ^ r) 6 := by
    have hsum1 : Summable (fun r : ℕ => (r : ℝ) * (2 / 3 : ℝ) ^ r) := by
      simpa [pow_one] using
        (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2 / 3 : ℝ)) (by norm_num))
    -- Compute S1 = ∑ r * (2/3)^r via (1 - 2/3) * S1 = (2/3) * ∑ (2/3)^r = 2
    have hshift := hsum1.hasSum_iff_tendsto_nat.mp hsum1.hasSum
    have hts : ∑' r : ℕ, (r : ℝ) * (2 / 3 : ℝ) ^ r = 6 := by
      have h1 : ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (r + 1) = ∑' r : ℕ, (r : ℝ) * (2 / 3 : ℝ) ^ r := by
        have h0 := hsum1.tsum_eq_zero_add
        simp only [Nat.cast_zero, zero_mul, zero_add] at h0
        exact h0.symm
      have h2 : ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (r + 1) =
          (2 / 3 : ℝ) * (∑' r : ℕ, (r : ℝ) * (2 / 3 : ℝ) ^ r) + (2 / 3 : ℝ) * (∑' r : ℕ, (2 / 3 : ℝ) ^ r) := by
        have heq : (fun r : ℕ => ((r + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (r + 1)) =
            (fun r : ℕ => (2 / 3 : ℝ) * ((r : ℝ) * (2 / 3 : ℝ) ^ r) + (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ r) := by
          ext r; push_cast; rw [pow_succ]; ring
        rw [heq, Summable.tsum_add (hsum1.mul_left _) (hsum_geom.summable.mul_left _),
          tsum_mul_left, tsum_mul_left]
      rw [hsum_geom.tsum_eq] at h2
      linarith
    rw [← hts]; exact hsum1.hasSum
  have htail_hasSum : HasSum (fun r : ℕ => ((M : ℝ) + (r : ℝ) + 1) * (2 / 3 : ℝ) ^ r) (3 * (M : ℝ) + 9) := by
    have h1 := (hsum_geom.mul_left ((M : ℝ) + 1)).add hsum_rgeom
    have hfun : (fun r : ℕ => ((M : ℝ) + 1) * (2 / 3 : ℝ) ^ r + (r : ℝ) * (2 / 3 : ℝ) ^ r) =
        (fun r : ℕ => ((M : ℝ) + (r : ℝ) + 1) * (2 / 3 : ℝ) ^ r) := by
      ext r; ring
    have hval : ((M : ℝ) + 1) * 3 + 6 = 3 * (M : ℝ) + 9 := by ring
    rwa [hfun, hval] at h1
  have htail : ∑' r : ℕ, ‖z * T (r + M) z (-z)‖ ≤ 3 * (M : ℝ) + 9 := by
    rw [← htail_hasSum.tsum_eq]
    exact Summable.tsum_le_tsum htail_bound ((summable_nat_add_iff M).mpr hsum) htail_hasSum.summable
  calc ‖fDiag z‖ = ‖∑' k : ℕ, z * T k z (-z)‖ := by unfold fDiag S; rw [tsum_mul_left]
    _ ≤ ∑' k : ℕ, ‖z * T k z (-z)‖ := norm_tsum_le_tsum_norm hsum
    _ = (∑ k ∈ Finset.range M, ‖z * T k z (-z)‖) + ∑' r : ℕ, ‖z * T (r + M) z (-z)‖ := hsplit.symm
    _ ≤ (M : ℝ) ^ 2 + (3 * (M : ℝ) + 9) := add_le_add hhead htail
    _ = (M : ℝ) ^ 2 + 3 * (M : ℝ) + 9 := by ring

lemma norm_tan_pi_mul_le {z : ℂ} (him : 2 ≤ |z.im|) :
    ‖Complex.tan ((Real.pi : ℂ) * z)‖ ≤ 4 := by
  rw [Complex.tan_eq_sin_div_cos, Complex.sin, Complex.cos]
  set w : ℂ := (Real.pi : ℂ) * z
  have hwi : 2 * Real.pi ≤ |w.im| := by
    have : w.im = Real.pi * z.im := by simp [w]
    rw [this, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hne2 : (2 : ℂ) ≠ 0 := by norm_num
  have hneI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hfrac : ((Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I / 2) /
      ((Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2) =
      ((Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I) /
      (Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) := by
    rw [div_div_div_cancel_right₀ hne2]
  rw [hfrac, norm_div, norm_mul, Complex.norm_I, mul_one]
  have he1 : ‖Complex.exp (w * Complex.I)‖ = Real.exp (-w.im) := by
    rw [Complex.norm_exp]; simp
  have he2 : ‖Complex.exp (-w * Complex.I)‖ = Real.exp w.im := by
    rw [Complex.norm_exp]; simp
  have he_gt : (2 : ℝ) ≤ Real.exp |w.im| := by
    have h1 : (2 : ℝ) ≤ |w.im| + 1 := by linarith [Real.pi_gt_three]
    exact h1.trans (Real.add_one_le_exp |w.im|)
  have he_inv : Real.exp (-|w.im|) ≤ Real.exp |w.im| / 4 := by
    have hpos : 0 < Real.exp |w.im| := Real.exp_pos _
    rw [Real.exp_neg, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hmul : (Real.exp |w.im|)⁻¹ * 4 ≤ Real.exp |w.im| := by
      rw [inv_mul_le_iff₀ hpos]
      nlinarith
    exact hmul
  have hnum_le : ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ ≤ 2 * Real.exp |w.im| := by
    calc _ ≤ ‖Complex.exp (-w * Complex.I)‖ + ‖Complex.exp (w * Complex.I)‖ := norm_sub_le _ _
      _ = Real.exp w.im + Real.exp (-w.im) := by rw [he1, he2]
      _ ≤ Real.exp |w.im| + Real.exp |w.im| := by
          gcongr
          · exact le_abs_self w.im
          · exact neg_le_abs w.im
      _ = 2 * Real.exp |w.im| := by ring
  have hden_ge : Real.exp |w.im| / 2 ≤ ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ := by
    rcases le_total 0 w.im with h | h
    · have habs : |w.im| = w.im := abs_of_nonneg h
      have htri : ‖Complex.exp (-w * Complex.I)‖ - ‖Complex.exp (w * Complex.I)‖ ≤
          ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ := by
        have := norm_sub_le (Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
        simp only [add_sub_cancel_left] at this; linarith
      rw [he1, he2, ← habs] at htri
      linarith
    · have habs : |w.im| = -w.im := abs_of_nonpos h
      have htri : ‖Complex.exp (w * Complex.I)‖ - ‖Complex.exp (-w * Complex.I)‖ ≤
          ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ := by
        have := norm_sub_le (Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) (Complex.exp (-w * Complex.I))
        simp only [add_sub_cancel_right] at this; linarith
      rw [he1, he2] at htri
      have hw1 : w.im = -|w.im| := by linarith
      rw [hw1, neg_neg] at htri
      linarith
  have hpos : 0 < Real.exp |w.im| / 2 := by positivity
  calc ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ /
        ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖
      ≤ (2 * Real.exp |w.im|) / (Real.exp |w.im| / 2) :=
        div_le_div₀ (by positivity) hnum_le hpos hden_ge
    _ = 4 := by field_simp [(Real.exp_pos |w.im|).ne']; norm_num

/-- Entire periodic function with polynomial growth `O((1 + ‖z‖)^2)` is constant! -/
lemma entire_periodic_eq_const_of_quad_bound {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hper : ∀ z : ℂ, g (z + 1) = g z)
    (hbd : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖g z‖ ≤ C * (1 + ‖z‖) ^ 2) :
    ∀ z : ℂ, g z = g 0 := by
  obtain ⟨C, hC, hC_le⟩ := hbd
  set g1 : ℂ → ℂ := dslope g 0
  set g2 : ℂ → ℂ := dslope g1 0
  have hg1 : Differentiable ℂ g1 := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ 0))).mpr
      hg.differentiableOn
  have hg2 : Differentiable ℂ g2 := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ 0))).mpr
      hg1.differentiableOn
  -- Show g2 is bounded on ℂ
  have hg2_bdd : Bornology.IsBounded (Set.range g2) := by
    -- Bounded on closedBall 0 1 by compactness, and on ‖z‖ ≥ 1 by C_out
    obtain ⟨M_in, hM_in⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hg2.continuous.continuousOn
    set M : ℝ := max (max M_in 0) (4 * C + ‖g 0‖ + ‖g1 0‖)
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hz : ‖z‖ ≤ 1
    · have hmem : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact (hM_in z hmem).trans ((le_max_left M_in 0).trans (le_max_left _ _))
    · push Not at hz
      have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
      have h1 : g1 z = (g z - g 0) / z := by
        simp [g1, dslope_of_ne _ hz0, slope_def_field, div_eq_inv_mul]
      have h2 : g2 z = (g1 z - g1 0) / z := by
        simp [g2, dslope_of_ne _ hz0, slope_def_field, div_eq_inv_mul]
      rw [h2, norm_div]
      have h1_le : ‖g1 z‖ ≤ 4 * C * ‖z‖ + ‖g 0‖ := by
        rw [h1, norm_div]
        have hnum : ‖g z - g 0‖ ≤ C * (1 + ‖z‖) ^ 2 + ‖g 0‖ := by
          linarith [norm_sub_le (g z) (g 0), hC_le z]
        have hsq : (1 + ‖z‖) ^ 2 ≤ 4 * ‖z‖ ^ 2 := by nlinarith
        have hdiv1 : (C * (1 + ‖z‖) ^ 2 + ‖g 0‖) / ‖z‖ ≤ (4 * C * ‖z‖ ^ 2 + ‖g 0‖ * ‖z‖) / ‖z‖ := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          nlinarith [norm_nonneg (g 0)]
        calc ‖g z - g 0‖ / ‖z‖ ≤ (C * (1 + ‖z‖) ^ 2 + ‖g 0‖) / ‖z‖ :=
              div_le_div_of_nonneg_right hnum (by linarith)
          _ ≤ (4 * C * ‖z‖ ^ 2 + ‖g 0‖ * ‖z‖) / ‖z‖ := hdiv1
          _ = 4 * C * ‖z‖ + ‖g 0‖ := by field_simp [(by linarith : (0 : ℝ) < ‖z‖).ne']
      have h2_le : ‖g1 z - g1 0‖ / ‖z‖ ≤ 4 * C + ‖g 0‖ + ‖g1 0‖ := by
        have hnum : ‖g1 z - g1 0‖ ≤ (4 * C + ‖g 0‖ + ‖g1 0‖) * ‖z‖ := by
          have := norm_sub_le (g1 z) (g1 0)
          nlinarith [h1_le, norm_nonneg (g 0), norm_nonneg (g1 0)]
        calc ‖g1 z - g1 0‖ / ‖z‖ ≤ ((4 * C + ‖g 0‖ + ‖g1 0‖) * ‖z‖) / ‖z‖ :=
              div_le_div_of_nonneg_right hnum (by linarith)
          _ = 4 * C + ‖g 0‖ + ‖g1 0‖ := mul_div_cancel_right₀ _ (by linarith : ‖z‖ ≠ 0)
      exact h2_le.trans (le_max_right _ _)
  -- By Liouville, g2 is constant!
  have hg2_const : ∀ z : ℂ, g2 z = g2 0 := fun z => hg2.apply_eq_apply_of_bounded hg2_bdd z 0
  have hpoly : ∀ z : ℂ, g z = g 0 + g1 0 * z + g2 0 * z ^ 2 := by
    intro z
    have h1 : z * g1 z = g z - g 0 := by simpa using sub_smul_dslope g 0 z
    have h2 : z * g2 z = g1 z - g1 0 := by simpa using sub_smul_dslope g1 0 z
    rw [hg2_const z] at h2
    linear_combination -h1 - z * h2
  -- Use periodicity g(0) = g(1) = g(2) to kill g1 0 and g2 0!
  have hp1 : g 1 = g 0 := by simpa using hper 0
  have hp2 : g 2 = g 0 := by
    have : (2 : ℂ) = 1 + 1 := by norm_num
    rw [this, hper 1, hp1]
  have he1 : g1 0 + g2 0 = 0 := by
    have := hpoly 1; rw [hp1] at this; linear_combination -this
  have he2 : 2 * g1 0 + 4 * g2 0 = 0 := by
    have := hpoly 2; rw [hp2] at this; linear_combination -this
  have hc2 : g2 0 = 0 := by linear_combination (he2 - 2 * he1) / 2
  have hc1 : g1 0 = 0 := by linear_combination he1 - hc2
  intro z
  rw [hpoly z, hc1, hc2]
  ring

/-- The Master Identity: `z * S z (-z) = (√3 / 18) * tan (π * z)` for all `z ∈ D`! -/
theorem fDiag_eq_tan {z : ℂ} (hz : z ∈ D) :
    fDiag z = ((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.tan ((Real.pi : ℂ) * z) := by
  -- Construct the local regularization at 1/2 using dslope
  set r : ℂ := F_reg (1 / 2)
  set cosPi : ℂ → ℂ := fun w => Complex.cos ((Real.pi : ℂ) * w)
  have hcosPi_diff : Differentiable ℂ cosPi :=
    Complex.differentiable_cos.comp (differentiable_id.const_mul _)
  have hcosPi_half : cosPi (1 / 2) = 0 := by
    simp only [cosPi]
    have : (Real.pi : ℂ) * (1 / 2) = Real.pi / 2 := by ring
    rw [this, Complex.cos_pi_div_two]
  have hcosPi_deriv : HasDerivAt cosPi (-(Real.pi : ℂ)) (1 / 2) := by
    have h1 : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℂ)).const_mul (Real.pi : ℂ)
    have h2 := (Complex.hasDerivAt_cos ((Real.pi : ℂ) * (1 / 2))).comp (1 / 2) h1
    refine h2.congr_deriv ?_
    have : (Real.pi : ℂ) * (1 / 2) = Real.pi / 2 := by ring
    rw [this, Complex.sin_pi_div_two]; ring
  have hdslope_cos_diff : DifferentiableOn ℂ (dslope cosPi (1 / 2)) (Metric.ball (1 / 2 : ℂ) (1 / 4)) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))).mpr
      hcosPi_diff.differentiableOn
  have hdslope_cos_ne : ∀ w ∈ Metric.ball (1 / 2 : ℂ) (1 / 4), dslope cosPi (1 / 2) w ≠ 0 := by
    intro w hw
    by_cases hweq : w = 1 / 2
    · subst hweq
      rw [dslope_same, hcosPi_deriv.deriv]
      exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    · rw [dslope_of_ne _ hweq, slope_def_field, hcosPi_half, sub_zero]
      have hwD : w ∈ D := by
        intro n hn
        have hw' : ‖w - 1 / 2‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        rw [hn, add_sub_cancel_right] at hw'
        have hnorm : ‖(n : ℂ)‖ = |(n : ℝ)| := by
          rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm] at hw'
        have hn0 : n = 0 := by
          rcases lt_trichotomy n 0 with hlt | rfl | hgt
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            rw [abs_of_neg (by linarith)] at hw'; linarith
          · rfl
          · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)] at hw'; linarith
        subst hn0
        apply hweq
        simpa using hn
      exact div_ne_zero (cos_pi_mul_ne_zero_of_mem_D hwD) (sub_ne_zero.mpr hweq)
  set G_loc : ℂ → ℂ := fun w =>
    F_reg w + (Real.pi : ℂ) * r * Complex.sin ((Real.pi : ℂ) * w) / dslope cosPi (1 / 2) w
  have hG_diff : DifferentiableOn ℂ G_loc (Metric.ball (1 / 2 : ℂ) (1 / 4)) := by
    refine F_reg_differentiableOn.add (DifferentiableOn.div ?_ hdslope_cos_diff hdslope_cos_ne)
    exact (differentiableOn_const _).mul
      (Complex.differentiable_sin.comp (differentiable_id.const_mul _)).differentiableOn
  have hG_half : G_loc (1 / 2) = 0 := by
    simp only [G_loc, r, dslope_same, hcosPi_deriv.deriv]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin : Complex.sin ((Real.pi : ℂ) * (1 / 2)) = 1 := by
      have : (Real.pi : ℂ) * (1 / 2) = Real.pi / 2 := by ring
      rw [this, Complex.sin_pi_div_two]
    rw [hsin, mul_one, div_neg, mul_div_cancel_left₀ _ hpi, add_neg_cancel]
  have hdslope_G_diff : DifferentiableOn ℂ (dslope G_loc (1 / 2)) (Metric.ball (1 / 2 : ℂ) (1 / 4)) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))).mpr hG_diff
  have hdslope_G_eq : ∀ w ∈ Metric.ball (1 / 2 : ℂ) (1 / 4), w ≠ 1 / 2 →
      dslope G_loc (1 / 2) w = fDiag w + (Real.pi : ℂ) * r * Complex.tan ((Real.pi : ℂ) * w) := by
    intro w hw hne
    rw [dslope_of_ne _ hne, slope_def_field, hG_half, sub_zero]
    simp only [G_loc, F_reg_eq_mul_fDiag hne, dslope_of_ne _ hne, slope_def_field, hcosPi_half, sub_zero]
    have hsub : w - 1 / 2 ≠ 0 := sub_ne_zero.mpr hne
    have hdiv : ((w - 1 / 2) * fDiag w + (Real.pi : ℂ) * r * Complex.sin ((Real.pi : ℂ) * w) /
        (cosPi w / (w - 1 / 2))) / (w - 1 / 2) =
        fDiag w + (Real.pi : ℂ) * r * (Complex.sin ((Real.pi : ℂ) * w) / cosPi w) := by
      rw [div_div_eq_mul_div, add_div, mul_div_cancel_left₀ _ hsub]
      congr 1
      rw [div_div, mul_div_mul_right _ _ hsub, mul_div_assoc]
    rw [hdiv]
    simp only [cosPi, Complex.tan_eq_sin_div_cos]
  -- Define entire periodic function g
  classical
  set g : ℂ → ℂ := fun w =>
    if w ∈ D then fDiag w + (Real.pi : ℂ) * r * Complex.tan ((Real.pi : ℂ) * w) else deriv G_loc (1 / 2)
  have hg_per_int : ∀ (w : ℂ) (n : ℤ), g (w + (n : ℂ)) = g w := by
    intro w n
    by_cases hw : w ∈ D
    · have hwn : w + (n : ℂ) ∈ D := mem_D_add_int hw n
      simp only [g, if_pos hw, if_pos hwn, fDiag_add_int hw n, cos_pi_mul_add_int_tan w n]
    · have hwn : w + (n : ℂ) ∉ D := fun h => hw (by
        have := mem_D_add_int h (-n)
        simpa using this)
      simp only [g, if_neg hw, if_neg hwn]
  have hg_per : ∀ w : ℂ, g (w + 1) = g w := fun w => by simpa using hg_per_int w 1
  have hg_diff : Differentiable ℂ g := by
    intro w₀
    by_cases hw₀ : w₀ ∈ D
    · have hdiff_D : DifferentiableOn ℂ (fun w => fDiag w + (Real.pi : ℂ) * r * Complex.tan ((Real.pi : ℂ) * w)) D := by
        refine fDiag_differentiableOn_D.add ((differentiableOn_const _).mul ?_)
        intro w hw
        have ht : DifferentiableAt ℂ (fun u : ℂ => Complex.tan ((Real.pi : ℂ) * u)) w := by
          have h1 : HasDerivAt (fun u : ℂ => (Real.pi : ℂ) * u) (Real.pi : ℂ) w := by
            simpa using (hasDerivAt_id w).const_mul (Real.pi : ℂ)
          exact ((Complex.hasDerivAt_tan (cos_pi_mul_ne_zero_of_mem_D hw)).comp w h1).differentiableAt
        exact ht.differentiableWithinAt
      have hev : g =ᶠ[𝓝 w₀] fun w => fDiag w + (Real.pi : ℂ) * r * Complex.tan ((Real.pi : ℂ) * w) := by
        filter_upwards [isOpen_D.mem_nhds hw₀] with w hw
        simp only [g, if_pos hw]
      exact (hdiff_D.differentiableAt (isOpen_D.mem_nhds hw₀)).congr_of_eventuallyEq hev
    · have hw₀' : ∃ n : ℤ, w₀ = (n : ℂ) + 1 / 2 := by
        change ¬∀ n : ℤ, w₀ ≠ (n : ℂ) + 1 / 2 at hw₀
        push Not at hw₀
        exact hw₀
      obtain ⟨n, rfl⟩ := hw₀'
      have hev : g =ᶠ[𝓝 ((n : ℂ) + 1 / 2)] fun w => dslope G_loc (1 / 2) (w - (n : ℂ)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (n : ℂ) + 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4))] with w hw
        have hw_shift : w - (n : ℂ) ∈ Metric.ball (1 / 2 : ℂ) (1 / 4) := by
          rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
          have heq : (w - (n : ℂ)) - 1 / 2 = w - ((n : ℂ) + 1 / 2) := by ring
          rwa [heq]
        by_cases hweq : w = (n : ℂ) + 1 / 2
        · subst hweq
          have hnotD : (n : ℂ) + 1 / 2 ∉ D := fun h => h n rfl
          simp only [g, if_neg hnotD, add_sub_cancel_left, dslope_same]
        · have hne : w - (n : ℂ) ≠ 1 / 2 := fun h => hweq (by linear_combination h)
          have hD_shift : w - (n : ℂ) ∈ D := by
            intro m hm
            have hnorm : ‖(w - (n : ℂ)) - 1 / 2‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw_shift
            rw [hm, add_sub_cancel_right] at hnorm
            have hn_abs : ‖(m : ℂ)‖ = |(m : ℝ)| := by
              rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
            rw [hn_abs] at hnorm
            have hm0 : m = 0 := by
              rcases lt_trichotomy m 0 with hlt | rfl | hgt
              · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
                rw [abs_of_neg (by linarith)] at hnorm; linarith
              · rfl
              · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
                rw [abs_of_pos (by linarith)] at hnorm; linarith
            subst hm0; apply hne; simpa using hm
          have hper' : g w = g (w - (n : ℂ)) := by
            have := hg_per_int (w - (n : ℂ)) n
            simpa [sub_add_cancel] using this
          rw [hper', hdslope_G_eq (w - (n : ℂ)) hw_shift hne]
          simp only [g, if_pos hD_shift]
      have hd_shift : DifferentiableAt ℂ (fun w => dslope G_loc (1 / 2) (w - (n : ℂ))) ((n : ℂ) + 1 / 2) := by
        have h1 : DifferentiableAt ℂ (dslope G_loc (1 / 2)) (((n : ℂ) + 1 / 2) - (n : ℂ)) := by
          rw [add_sub_cancel_left]
          exact hdslope_G_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
        have h2 : DifferentiableAt ℂ (fun w : ℂ => w - (n : ℂ)) ((n : ℂ) + 1 / 2) :=
          differentiableAt_id.fun_sub (differentiableAt_const _)
        exact h1.comp ((n : ℂ) + 1 / 2) h2
      exact hd_shift.congr_of_eventuallyEq hev
  -- Prove quadratic bound ‖g w‖ ≤ C * (1 + ‖w‖)^2
  have hg_bd : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, ‖g w‖ ≤ C * (1 + ‖w‖) ^ 2 := by
    -- Compactness on closedBall 0 3 covers |w.re| ≤ 1/2 ∧ |w.im| ≤ 2
    obtain ⟨M_c, hM_c⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn
      hg_diff.continuous.continuousOn
    set C : ℝ := max (max M_c 1) (50 + 4 * ‖(Real.pi : ℂ) * r‖)
    refine ⟨C, by positivity, fun w => ?_⟩
    set n : ℤ := round w.re
    set u : ℂ := w - (n : ℂ)
    have hgu : g w = g u := by
      have := hg_per_int u n
      simpa [u, sub_add_cancel] using this
    rw [hgu]
    have hu_re : |u.re| ≤ 1 / 2 := by
      have : u.re = w.re - (n : ℝ) := by simp [u]
      rw [this]
      exact abs_sub_round w.re
    have hu_im : u.im = w.im := by simp [u]
    by_cases him : |u.im| ≤ 2
    · have hu_mem : u ∈ Metric.closedBall (0 : ℂ) 3 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have := Complex.norm_le_abs_re_add_abs_im u
        linarith
      have h1 : ‖g u‖ ≤ M_c := hM_c u hu_mem
      have h2 : M_c ≤ C := (le_max_left M_c 1).trans (le_max_left _ _)
      have h3 : (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
      nlinarith [show (0 : ℝ) < C by positivity]
    · push Not at him
      have huD : u ∈ D := by
        intro m hm
        have him0 := congrArg Complex.im hm
        simp only [add_im, intCast_im, div_ofNat_im, one_im, zero_div, add_zero] at him0
        rw [him0, abs_zero] at him; linarith
      simp only [g, if_pos huD]
      have hf := fDiag_strip_bound hu_re him.le
      have ht := norm_tan_pi_mul_le him.le
      have hM_le : ((Nat.ceil (2 * |u.im|) + 2 : ℕ) : ℝ) ≤ 2 * ‖w‖ + 3 := by
        have h1 : (Nat.ceil (2 * |u.im|) : ℝ) < 2 * |u.im| + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : |u.im| ≤ ‖w‖ := by rw [hu_im]; exact Complex.abs_im_le_norm w
        push_cast; linarith
      have hquad : ((Nat.ceil (2 * |u.im|) + 2 : ℕ) : ℝ) ^ 2 +
          3 * ((Nat.ceil (2 * |u.im|) + 2 : ℕ) : ℝ) + 9 ≤ 50 * (1 + ‖w‖) ^ 2 := by
        have hnn : (0 : ℝ) ≤ ((Nat.ceil (2 * |u.im|) + 2 : ℕ) : ℝ) := by positivity
        have hwn : 0 ≤ ‖w‖ := norm_nonneg w
        nlinarith
      calc ‖fDiag u + (Real.pi : ℂ) * r * Complex.tan ((Real.pi : ℂ) * u)‖
          ≤ ‖fDiag u‖ + ‖(Real.pi : ℂ) * r‖ * ‖Complex.tan ((Real.pi : ℂ) * u)‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ 50 * (1 + ‖w‖) ^ 2 + ‖(Real.pi : ℂ) * r‖ * 4 := by
            have := mul_le_mul_of_nonneg_left ht (norm_nonneg ((Real.pi : ℂ) * r))
            linarith
        _ ≤ (50 + 4 * ‖(Real.pi : ℂ) * r‖) * (1 + ‖w‖) ^ 2 := by
            have h1 : (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
            nlinarith [norm_nonneg ((Real.pi : ℂ) * r)]
        _ ≤ C * (1 + ‖w‖) ^ 2 := by
            have : 50 + 4 * ‖(Real.pi : ℂ) * r‖ ≤ C := le_max_right _ _
            gcongr
  -- Apply Liouville -> g is constant -> g z = g 0 = 0!
  have hg_const := entire_periodic_eq_const_of_quad_bound hg_diff hg_per hg_bd
  have h0D : (0 : ℂ) ∈ D := by
    intro n hn
    have hr := congrArg Complex.re hn
    simp only [zero_re, add_re, intCast_re, div_ofNat_re, one_re] at hr
    have h2n : 2 * n = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * (n : ℝ) = -1)
    have hmod := congrArg (· % 2) h2n
    norm_num at hmod
  have hg0 : g 0 = 0 := by
    simp only [g, if_pos h0D, fDiag, zero_mul, mul_zero, Complex.tan_zero, add_zero]
  have hg_zero : ∀ w : ℂ, g w = 0 := fun w => (hg_const w).trans hg0
  -- Evaluate at w = 1/3 to find -π * r = √3 / 18!
  have h13D : (1 / 3 : ℂ) ∈ D := by
    intro n hn
    have hr := congrArg Complex.re hn
    simp only [div_ofNat_re, one_re, add_re, intCast_re] at hr
    have h6n : 6 * n = -1 := by exact_mod_cast (by linarith : (6 : ℝ) * (n : ℝ) = -1)
    have hmod := congrArg (· % 6) h6n
    norm_num at hmod
  have hT13 : ∀ k : ℕ, k ≠ 0 → T k (1 / 3) (-(1 / 3)) = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    unfold T B
    have hp0 : poch (1 + 3 * -(1 / 3 : ℂ)) (m + 1) = 0 := by
      have : 1 + 3 * -(1 / 3 : ℂ) = 0 := by ring
      rw [this, poch_succ_left, zero_mul]
    rw [hp0, mul_zero, zero_div, mul_zero]
  have hS13 : S (1 / 3) (-(1 / 3)) = 1 / 2 := by
    unfold S
    rw [tsum_eq_single 0 hT13]
    unfold T B
    have hp2 : poch (-1 / 2) 2 = -(1 / 4 : ℂ) := by
      simp [poch, Finset.prod_range_succ]; ring
    simp only [Nat.cast_zero, mul_zero, zero_add, add_neg_cancel, poch_zero, poch_one, hp2, pow_one]
    norm_num
  have hf13 : fDiag (1 / 3) = 1 / 6 := by
    unfold fDiag; rw [hS13]; norm_num
  have htan13 : Complex.tan ((Real.pi : ℂ) * (1 / 3)) = ((Real.sqrt 3 : ℝ) : ℂ) := by
    have h1 : (Real.pi : ℂ) * (1 / 3) = ((Real.pi / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_tan, Real.tan_pi_div_three]
  have hg13 : fDiag (1 / 3) + (Real.pi : ℂ) * r * Complex.tan ((Real.pi : ℂ) * (1 / 3)) = 0 := by
    have := hg_zero (1 / 3)
    simpa only [g, if_pos h13D] using this
  rw [hf13, htan13] at hg13
  have hrt3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hpir : -((Real.pi : ℂ) * r) = ((Real.sqrt 3 / 18 : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    apply mul_right_cancel₀ hrt3
    calc -((Real.pi : ℂ) * r) * ((Real.sqrt 3 : ℝ) : ℂ)
        = 1 / 6 := by linear_combination -hg13
      _ = ((Real.sqrt 3 / 18 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) := by
          push_cast; linear_combination -hsq / 18
  have hgz := hg_zero z
  simp only [g, if_pos hz] at hgz
  linear_combination hgz + Complex.tan ((Real.pi : ℂ) * z) * hpir

/-! ### Section 6: Identities (1) and (3) -/

/-- Identity (1) proved! -/
theorem identity_one :
    HasSum (fun k : ℕ => (8 * ((k + 1 : ℕ) : ℝ) - 3) * d (k + 1)) (Real.sqrt 3 * Real.pi / 18) := by
  have h0D : (0 : ℂ) ∈ D := by
    intro n hn
    have hr := congrArg Complex.re hn
    simp only [zero_re, add_re, intCast_re, div_ofNat_re, one_re] at hr
    have h2n : 2 * n = -1 := by exact_mod_cast (by linarith : (2 : ℝ) * (n : ℝ) = -1)
    have hmod := congrArg (· % 2) h2n
    norm_num at hmod
  have hc : ContinuousAt (fun z : ℂ => S z (-z)) 0 :=
    S_diag_differentiableOn_D.continuousOn.continuousAt (isOpen_D.mem_nhds h0D)
  have ht1 : Tendsto (fun z : ℂ => S z (-z)) (𝓝[≠] (0 : ℂ)) (𝓝 (S 0 0)) := by
    simpa [neg_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have htan_deriv : HasDerivAt (fun z : ℂ => Complex.tan ((Real.pi : ℂ) * z)) (Real.pi : ℂ) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ)
    have h2 := (Complex.hasDerivAt_tan (by simp : Complex.cos ((Real.pi : ℂ) * 0) ≠ 0)).comp 0 h1
    simpa [Function.comp_def] using h2
  have hslope : Tendsto (fun z : ℂ => Complex.tan ((Real.pi : ℂ) * z) / z) (𝓝[≠] (0 : ℂ)) (𝓝 (Real.pi : ℂ)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero).mp htan_deriv
    simpa [smul_eq_mul, div_eq_inv_mul, Complex.tan_zero] using h
  have ht2 : Tendsto (fun z : ℂ => S z (-z)) (𝓝[≠] (0 : ℂ))
      (𝓝 (((Real.sqrt 3 / 18 : ℝ) : ℂ) * (Real.pi : ℂ))) := by
    refine (hslope.const_mul ((Real.sqrt 3 / 18 : ℝ) : ℂ)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_D.mem_nhds h0D), self_mem_nhdsWithin] with z hzD hz0
    have heq := fDiag_eq_tan hzD
    unfold fDiag at heq
    rw [← mul_div_assoc, ← heq, mul_div_cancel_left₀ _ hz0]
  have hS00 : S 0 0 = ((Real.sqrt 3 * Real.pi / 18 : ℝ) : ℂ) := by
    have := tendsto_nhds_unique ht1 ht2
    rw [this]; push_cast; ring
  have hhas : HasSum (fun k : ℕ => T k 0 0) ((Real.sqrt 3 * Real.pi / 18 : ℝ) : ℂ) := by
    rw [← hS00]; exact (summable_T 0 0).hasSum
  have hhas_r := Complex.reCLM.hasSum hhas
  have hre : ∀ k : ℕ, (T k 0 0).re = (8 * ((k + 1 : ℕ) : ℝ) - 3) * d (k + 1) := by
    intro k; rw [T_zero_zero]; simp
  simpa only [Complex.reCLM_apply, hre, Complex.ofReal_re] using hhas_r

/-- Normalized term as a function of `u = y^2`. -/
noncomputable def T_u (k : ℕ) (u : ℂ) : ℂ :=
  ((8 * (k : ℂ) + 5) * (d (k + 1) : ℂ)) *
    (∏ j ∈ Finset.range k, (1 - 9 * u / ((j : ℂ) + 1) ^ 2)) *
    (∏ j ∈ Finset.range (k + 1), (((j : ℂ) + 1 / 2) ^ 2 / (((j : ℂ) + 1 / 2) ^ 2 - u)))

lemma T_u_sq_eq (k : ℕ) (y : ℂ) : T_u k (y ^ 2) = T k y (-y) := by
  have hp1 : (∏ j ∈ Finset.range k, (1 - 9 * y ^ 2 / ((j : ℂ) + 1) ^ 2)) =
      poch (1 + 3 * y) k * poch (1 - 3 * y) k / (poch 1 k * poch 1 k) := by
    have hfac : ∀ j ∈ Finset.range k,
        1 - 9 * y ^ 2 / ((j : ℂ) + 1) ^ 2 =
        ((1 + 3 * y + (j : ℂ)) * (1 - 3 * y + (j : ℂ))) / ((1 + (j : ℂ)) * (1 + (j : ℂ))) := by
      intro j _
      have hne : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (j : ℝ) + 1).ne'
      rw [one_sub_div (pow_ne_zero 2 hne)]
      congr 1 <;> ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]
    rfl
  have hp2 : (∏ j ∈ Finset.range (k + 1), (((j : ℂ) + 1 / 2) ^ 2 / (((j : ℂ) + 1 / 2) ^ 2 - y ^ 2))) =
      poch (1 / 2) (k + 1) * poch (1 / 2) (k + 1) /
        (poch (1 / 2 + y) (k + 1) * poch (1 / 2 + -y) (k + 1)) := by
    have hfac : ∀ j ∈ Finset.range (k + 1),
        ((j : ℂ) + 1 / 2) ^ 2 / (((j : ℂ) + 1 / 2) ^ 2 - y ^ 2) =
        ((1 / 2 + (j : ℂ)) * (1 / 2 + (j : ℂ))) / ((1 / 2 + y + (j : ℂ)) * (1 / 2 + -y + (j : ℂ))) := by
      intro j _
      congr 1 <;> ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]
    rfl
  unfold T_u
  rw [hp1, hp2]
  have hd : (d (k + 1) : ℂ) = -B k 0 0 := (B_zero_zero k).symm
  rw [hd]
  unfold T B
  simp only [add_neg_cancel, mul_zero, add_zero]
  have h1y : 1 + 3 * -y = 1 - 3 * y := by ring
  rw [h1y]
  have hne1 : poch (1 : ℂ) k ≠ 0 := poch_ne_zero fun j _ => by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + (j : ℝ)).ne'
  have hne2 : poch (1 / 2 : ℂ) (k + 1) ≠ 0 := poch_ne_zero fun j _ => by
    have : (1 / 2 : ℂ) + (j : ℂ) = (((1 / 2 : ℝ) + (j : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  set P0 := poch (-1 / 2) (2 * k + 2)
  set P1 := poch (1 : ℂ) k
  set Py := poch (1 + 3 * y) k
  set Pny := poch (1 - 3 * y) k
  set Q1 := poch (1 : ℂ) (2 * k + 1)
  set H0 := poch (1 / 2 : ℂ) (k + 1)
  set Hy := poch (1 / 2 + y) (k + 1)
  set Hny := poch (1 / 2 + -y) (k + 1)
  set N9 := (9 : ℂ) ^ (k + 1)
  have hC : P1 * P1 * H0 * H0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne1) hne2) hne2
  have hL : (8 * (k : ℂ) + 5) * -(P0 * P1 * P1 / (2 * Q1 * H0 * H0 * N9)) *
      (Py * Pny / (P1 * P1)) * (H0 * H0 / (Hy * Hny)) =
      (-(8 * (k : ℂ) + 5) * P0 * Py * Pny * (P1 * P1 * H0 * H0)) /
      ((2 * Q1 * Hy * Hny * N9) * (P1 * P1 * H0 * H0)) := by
    have h1 : (8 * (k : ℂ) + 5) * -(P0 * P1 * P1 / (2 * Q1 * H0 * H0 * N9)) =
        (-(8 * (k : ℂ) + 5) * P0 * P1 * P1) / (2 * Q1 * H0 * H0 * N9) := by ring
    rw [h1, div_mul_div_comm, div_mul_div_comm]
    congr 1 <;> ring
  rw [hL, mul_div_mul_right _ _ hC]
  ring

lemma T_u_norm_le (k : ℕ) (u : ℂ) (hu : u ∈ Metric.ball (0 : ℂ) (1 / 16)) :
    ‖T_u k u‖ ≤ (8 * (k : ℝ) + 5) * (4 / 27 : ℝ) * (8 / 27 : ℝ) ^ k := by
  have hu' : ‖u‖ < 1 / 16 := by simpa [Metric.mem_ball, dist_zero_right] using hu
  unfold T_u
  rw [norm_mul, norm_mul, norm_mul, norm_prod, norm_prod]
  have hlin : ‖8 * (k : ℂ) + 5‖ = 8 * (k : ℝ) + 5 := by
    have : 8 * (k : ℂ) + 5 = (((8 * (k : ℝ) + 5 : ℝ) : ℂ)) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hd : ‖(d (k + 1) : ℂ)‖ ≤ (1 / 9 : ℝ) ^ (k + 1) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (d_nonneg k)]
    exact d_le_pow_inv_nine k
  have hp1 : ∏ j ∈ Finset.range k, ‖1 - 9 * u / ((j : ℂ) + 1) ^ 2‖ ≤ (2 : ℝ) ^ k := by
    calc _ ≤ ∏ _j ∈ Finset.range k, (2 : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
          have hden : (1 : ℝ) ≤ ‖((j : ℂ) + 1) ^ 2‖ := by
            rw [norm_pow]
            have : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
              have h : (j : ℂ) + 1 = (((j : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
              rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            rw [this]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
          calc ‖1 - 9 * u / ((j : ℂ) + 1) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖9 * u / ((j : ℂ) + 1) ^ 2‖ := norm_sub_le _ _
            _ = 1 + 9 * ‖u‖ / ‖((j : ℂ) + 1) ^ 2‖ := by rw [norm_one, norm_div, norm_mul]; simp
            _ ≤ 1 + 9 * ‖u‖ / 1 := by gcongr
            _ ≤ 2 := by linarith
      _ = (2 : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_range]
  have hp2 : ∏ j ∈ Finset.range (k + 1), ‖((j : ℂ) + 1 / 2) ^ 2 / (((j : ℂ) + 1 / 2) ^ 2 - u)‖ ≤
      (4 / 3 : ℝ) ^ (k + 1) := by
    calc _ ≤ ∏ _j ∈ Finset.range (k + 1), (4 / 3 : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
          rw [norm_div]
          have hsq : ‖((j : ℂ) + 1 / 2) ^ 2‖ = ((j : ℝ) + 1 / 2) ^ 2 := by
            have h : ((j : ℂ) + 1 / 2) ^ 2 = ((((j : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
            rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hge14 : (1 / 4 : ℝ) ≤ ((j : ℝ) + 1 / 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
          have hden : (3 / 4 : ℝ) * ((j : ℝ) + 1 / 2) ^ 2 ≤ ‖((j : ℂ) + 1 / 2) ^ 2 - u‖ := by
            have htri : ‖((j : ℂ) + 1 / 2) ^ 2‖ - ‖u‖ ≤ ‖((j : ℂ) + 1 / 2) ^ 2 - u‖ := by
              have := norm_sub_le (((j : ℂ) + 1 / 2) ^ 2 - u) (-u)
              simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at this; linarith
            rw [hsq] at htri; linarith
          rw [hsq]
          calc ((j : ℝ) + 1 / 2) ^ 2 / ‖((j : ℂ) + 1 / 2) ^ 2 - u‖
              ≤ ((j : ℝ) + 1 / 2) ^ 2 / ((3 / 4 : ℝ) * ((j : ℝ) + 1 / 2) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ = 4 / 3 := by field_simp [(by positivity : (0 : ℝ) < ((j : ℝ) + 1 / 2) ^ 2).ne']
      _ = (4 / 3 : ℝ) ^ (k + 1) := by rw [Finset.prod_const, Finset.card_range]
  rw [hlin]
  calc (8 * (k : ℝ) + 5) * ‖(d (k + 1) : ℂ)‖ *
        (∏ j ∈ Finset.range k, ‖1 - 9 * u / ((j : ℂ) + 1) ^ 2‖) *
        (∏ j ∈ Finset.range (k + 1), ‖((j : ℂ) + 1 / 2) ^ 2 / (((j : ℂ) + 1 / 2) ^ 2 - u)‖)
      ≤ (8 * (k : ℝ) + 5) * (1 / 9 : ℝ) ^ (k + 1) * (2 : ℝ) ^ k * (4 / 3 : ℝ) ^ (k + 1) := by gcongr
    _ = (8 * (k : ℝ) + 5) * (4 / 27 : ℝ) * (8 / 27 : ℝ) ^ k := by
        rw [pow_succ, pow_succ]
        have : (1 / 9 : ℝ) ^ k * (2 : ℝ) ^ k * (4 / 3 : ℝ) ^ k = (8 / 27 : ℝ) ^ k := by
          rw [← mul_pow, ← mul_pow]; norm_num
        calc (8 * (k : ℝ) + 5) * ((1 / 9 : ℝ) ^ k * (1 / 9)) * (2 : ℝ) ^ k * ((4 / 3 : ℝ) ^ k * (4 / 3))
            = (8 * (k : ℝ) + 5) * (4 / 27 : ℝ) * ((1 / 9 : ℝ) ^ k * (2 : ℝ) ^ k * (4 / 3 : ℝ) ^ k) := by ring
          _ = (8 * (k : ℝ) + 5) * (4 / 27 : ℝ) * (8 / 27 : ℝ) ^ k := by rw [this]

/-- Harmonic identity of order 2: `∑_{j=0}^k 1/(j + 1/2)^2 = 4 * H 2 (2k + 1) - H 2 k`. -/
lemma sum_half_sq_eq_H2 (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / ((j : ℝ) + 1 / 2) ^ 2) = 4 * H 2 (2 * k + 1) - H 2 k := by
  induction k with
  | zero =>
    unfold H
    simp [Finset.Icc_self]
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hH1 : H 2 (k + 1) = H 2 k + 1 / ((k : ℝ) + 1) ^ 2 := by
      unfold H
      have : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]
      push_cast; ring
    have hH2 : H 2 (2 * (k + 1) + 1) =
        H 2 (2 * k + 1) + 1 / (2 * (k : ℝ) + 2) ^ 2 + 1 / (2 * (k : ℝ) + 3) ^ 2 := by
      unfold H
      have h1 : Finset.Icc 1 (2 * (k + 1) + 1) = insert (2 * k + 3) (Finset.Icc 1 (2 * k + 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 (2 * k + 2) = insert (2 * k + 2) (Finset.Icc 1 (2 * k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
      push_cast; ring
    rw [hH1, hH2]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 1 + 1 / 2 ≠ 0 := by positivity
    have h4 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4]
    ring

lemma sum_range_sq_eq_H2 (k : ℕ) :
    (∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) = H 2 k := by
  unfold H
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
  · intro j1 _ j2 _ h; omega
  · intro b hb; simp only [Finset.mem_Icc] at hb
    exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _; push_cast; rfl

/-- Elementary limit `(tan (π * y) - π * y) / y^3 → π^3 / 3` as `y → 0` in `ℝ`. -/
lemma tendsto_tan_sub_div_cube :
    Tendsto (fun y : ℝ => (Real.tan (Real.pi * y) - Real.pi * y) / y ^ 3)
      (𝓝[≠] (0 : ℝ)) (𝓝 (Real.pi ^ 3 / 3)) := by
  -- Use h(y) = sin(π*y) - π*y*cos(π*y), h'(y) = π^2 * y * sin(π*y), and L'Hopital / Cauchy MVT!
  set h : ℝ → ℝ := fun y => Real.sin (Real.pi * y) - Real.pi * y * Real.cos (Real.pi * y)
  have hh_deriv : ∀ y : ℝ, HasDerivAt h (Real.pi ^ 2 * y * Real.sin (Real.pi * y)) y := by
    intro y
    have hpiy : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi y := by
      simpa using (hasDerivAt_id y).const_mul Real.pi
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t)) (Real.cos (Real.pi * y) * Real.pi) y :=
      (Real.hasDerivAt_sin (Real.pi * y)).comp y hpiy
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t)) (-Real.sin (Real.pi * y) * Real.pi) y :=
      (Real.hasDerivAt_cos (Real.pi * y)).comp y hpiy
    have hmul := hpiy.fun_mul hcos
    refine (hsin.fun_sub hmul).congr_deriv ?_
    ring
  have hsin_div : Tendsto (fun c : ℝ => Real.sin (Real.pi * c) / c) (𝓝[≠] (0 : ℝ)) (𝓝 Real.pi) := by
    have hd : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t)) Real.pi 0 := by
      have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.pi
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi * 0)).comp 0 h1
    simpa [smul_eq_mul, div_eq_inv_mul] using (hasDerivAt_iff_tendsto_slope_zero).mp hd
  have hratio : Tendsto (fun c : ℝ => (Real.pi ^ 2 * c * Real.sin (Real.pi * c)) / (3 * c ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Real.pi ^ 3 / 3)) := by
    have h1 := hsin_div.const_mul (Real.pi ^ 2 / 3)
    have hval : Real.pi ^ 2 / 3 * Real.pi = Real.pi ^ 3 / 3 := by ring
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    field_simp [hc]
  have hh_div : Tendsto (fun y : ℝ => h y / y ^ 3) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.pi ^ 3 / 3)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendsto_nhds] at hratio
    have hr := hratio ε hε
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hr ⊢
    obtain ⟨δ, hδ, hδ_prop⟩ := hr
    refine ⟨δ, hδ, fun y ⟨hy, hy0⟩ => ?_⟩
    have hy_ne : y ≠ 0 := hy0
    have hcube : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := fun t => by
      simpa using hasDerivAt_pow 3 t
    have hcmvt : ∃ c, c ∈ Set.Ioo (min 0 y) (max 0 y) ∧
        (3 * c ^ 2) * (h y - h 0) = (y ^ 3 - 0 ^ 3) * (Real.pi ^ 2 * c * Real.sin (Real.pi * c)) := by
      rcases lt_or_gt_of_ne hy_ne with hlt | hgt
      · have hmin : min 0 y = y := min_eq_right hlt.le
        have hmax : max 0 y = 0 := max_eq_left hlt.le
        rw [hmin, hmax]
        obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h (fun t => Real.pi ^ 2 * t * Real.sin (Real.pi * t))
          hlt (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt) (fun t _ => hh_deriv t)
          (fun x : ℝ => x ^ 3) (fun t : ℝ => 3 * t ^ 2)
          (fun t _ => (hcube t).continuousAt.continuousWithinAt) (fun t _ => hcube t)
        exact ⟨c, hc, by linear_combination heq⟩
      · have hmin : min 0 y = 0 := min_eq_left hgt.le
        have hmax : max 0 y = y := max_eq_right hgt.le
        rw [hmin, hmax]
        obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope h (fun t => Real.pi ^ 2 * t * Real.sin (Real.pi * t))
          hgt (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt) (fun t _ => hh_deriv t)
          (fun x : ℝ => x ^ 3) (fun t : ℝ => 3 * t ^ 2)
          (fun t _ => (hcube t).continuousAt.continuousWithinAt) (fun t _ => hcube t)
        exact ⟨c, hc, by linear_combination -heq⟩
    obtain ⟨c, hc, heq⟩ := hcmvt
    have hc0 : c ≠ 0 := by
      rcases lt_or_gt_of_ne hy_ne with hlt | hgt
      · have : max 0 y = 0 := max_eq_left hlt.le
        rw [this] at hc; exact hc.2.ne
      · have : min 0 y = 0 := min_eq_left hgt.le
        rw [this] at hc; exact hc.1.ne'
    have hc_ball : c ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy ⊢
      rcases lt_or_gt_of_ne hy_ne with hlt | hgt
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hc
        rw [abs_of_neg hc.2]; rw [abs_of_neg hlt] at hy; linarith [hc.1]
      · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hc
        rw [abs_of_pos hc.1]; rw [abs_of_pos hgt] at hy; linarith [hc.2]
    have hh0 : h 0 = 0 := by simp [h]
    rw [hh0, sub_zero, zero_pow (by norm_num), sub_zero] at heq
    have hdiv_eq : h y / y ^ 3 = (Real.pi ^ 2 * c * Real.sin (Real.pi * c)) / (3 * c ^ 2) := by
      have h3c : 3 * c ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hc0)
      have hy3 : y ^ 3 ≠ 0 := pow_ne_zero 3 hy_ne
      rw [div_eq_div_iff hy3 h3c]
      linear_combination heq
    change dist (h y / y ^ 3) (Real.pi ^ 3 / 3) < ε
    rw [hdiv_eq]
    exact hδ_prop ⟨hc_ball, hc0⟩
  have hcos_tend : Tendsto (fun y : ℝ => (Real.cos (Real.pi * y))⁻¹) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    have h1 : ContinuousAt (fun y : ℝ => (Real.cos (Real.pi * y))⁻¹) 0 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.inv₀ (by simp)
    simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
  have hprod := hcos_tend.mul hh_div
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  have hcos_ne : ∀ᶠ y in 𝓝[≠] (0 : ℝ), Real.cos (Real.pi * y) ≠ 0 := by
    have hcont : ContinuousAt (fun y : ℝ => Real.cos (Real.pi * y)) 0 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt
    exact (hcont.eventually_ne (by simp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hcos_ne] with y hyc
  simp only [h, Real.tan_eq_sin_div_cos]
  field_simp [hyc]

/-- Identity (3) proved! -/
theorem identity_three :
    HasSum (fun k : ℕ => d (k + 1) * (8 * ((k + 1 : ℕ) : ℝ) - 3) *
        (2 * H 2 (2 * k + 1) - 5 * H 2 k))
      (Real.pi ^ 3 / (36 * Real.sqrt 3)) := by
  have hU_open : IsOpen (Metric.ball (0 : ℂ) (1 / 16)) := Metric.isOpen_ball
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 16) := Metric.mem_ball_self (by norm_num)
  have hu : Summable (fun k : ℕ => (8 * (k : ℝ) + 5) * (4 / 27 : ℝ) * (8 / 27 : ℝ) ^ k) := by
    have h1 : Summable (fun k : ℕ => (k : ℝ) * (8 / 27 : ℝ) ^ k) := by
      simpa [pow_one] using
        (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (8 / 27 : ℝ)) (by norm_num))
    have h0 : Summable (fun k : ℕ => (8 / 27 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact ((h1.mul_left (32 / 27)).add (h0.mul_left (20 / 27))).congr fun k => by ring
  have hTu_diff : ∀ k : ℕ, DifferentiableOn ℂ (T_u k) (Metric.ball (0 : ℂ) (1 / 16)) := by
    intro k u hu_mem
    have hu' : ‖u‖ < 1 / 16 := by simpa [Metric.mem_ball, dist_zero_right] using hu_mem
    have hp1 : DifferentiableAt ℂ (fun z : ℂ => ∏ j ∈ Finset.range k, (1 - 9 * z / ((j : ℂ) + 1) ^ 2)) u := by
      induction k with
      | zero => simp [differentiableAt_const]
      | succ k ih =>
        simp_rw [Finset.prod_range_succ]
        exact ih.fun_mul ((differentiableAt_const _).fun_sub
          ((differentiableAt_id.const_mul _).div_const _))
    have hp2 : DifferentiableAt ℂ
        (fun z : ℂ => ∏ j ∈ Finset.range (k + 1), (((j : ℂ) + 1 / 2) ^ 2 / (((j : ℂ) + 1 / 2) ^ 2 - z))) u := by
      have hgen : ∀ n : ℕ, DifferentiableAt ℂ
          (fun z : ℂ => ∏ j ∈ Finset.range n, (((j : ℂ) + 1 / 2) ^ 2 / (((j : ℂ) + 1 / 2) ^ 2 - z))) u := by
        intro n
        induction n with
        | zero => simp [differentiableAt_const]
        | succ n ih =>
          simp_rw [Finset.prod_range_succ]
          refine ih.fun_mul ((differentiableAt_const _).fun_div
            ((differentiableAt_const _).fun_sub differentiableAt_id) ?_)
          intro h0
          have hsq : ‖((n : ℂ) + 1 / 2) ^ 2‖ = ((n : ℝ) + 1 / 2) ^ 2 := by
            have h : ((n : ℂ) + 1 / 2) ^ 2 = ((((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
            rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hu_eq : u = ((n : ℂ) + 1 / 2) ^ 2 := by linear_combination -h0
          rw [hu_eq, hsq] at hu'
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact hgen (k + 1)
    exact (((differentiableAt_const _).fun_mul hp1).fun_mul hp2).differentiableWithinAt
  have hLHS := Complex.hasSum_deriv_of_summable_norm hu hTu_diff hU_open
    (fun k u hu_mem => T_u_norm_le k u hu_mem) h0_mem
  have hU_diff : DifferentiableOn ℂ (fun u : ℂ => ∑' k : ℕ, T_u k u) (Metric.ball (0 : ℂ) (1 / 16)) :=
    Complex.differentiableOn_tsum_of_summable_norm hu hTu_diff hU_open
      (fun k u hu_mem => T_u_norm_le k u hu_mem)
  -- Compute deriv (T_u k) 0 explicitly!
  have hderiv_Tu : ∀ k : ℕ, deriv (T_u k) 0 =
      ((2 * (d (k + 1) * (8 * ((k + 1 : ℕ) : ℝ) - 3) * (2 * H 2 (2 * k + 1) - 5 * H 2 k)) : ℝ) : ℂ) := by
    intro k
    have hd1 : HasDerivAt (fun u : ℂ => ∏ j ∈ Finset.range k, (1 - 9 * u / ((j : ℂ) + 1) ^ 2))
        (-(∑ j ∈ Finset.range k, (9 : ℂ) / ((j : ℂ) + 1) ^ 2)) 0 := by
      have hterm : ∀ j ∈ Finset.range k,
          HasDerivAt (fun u : ℂ => 1 - 9 * u / ((j : ℂ) + 1) ^ 2) (-9 / ((j : ℂ) + 1) ^ 2) 0 := by
        intro j _
        have h1 : HasDerivAt (fun u : ℂ => 9 * u / ((j : ℂ) + 1) ^ 2) (9 / ((j : ℂ) + 1) ^ 2) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).const_mul 9).div_const (((j : ℂ) + 1) ^ 2)
        have h2 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub h1
        refine h2.congr_deriv ?_; ring
      have hprod0 := HasDerivAt.finsetProd hterm
      have hfun : (fun u : ℂ => ∏ j ∈ Finset.range k, (1 - 9 * u / ((j : ℂ) + 1) ^ 2)) =
          (∏ j ∈ Finset.range k, fun u : ℂ => 1 - 9 * u / ((j : ℂ) + 1) ^ 2) := by
        ext u; simp [Finset.prod_apply]
      rw [hfun]
      refine hprod0.congr_deriv ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ∀ i ∈ (Finset.range k).erase j, (1 : ℂ) - 9 * 0 / ((i : ℂ) + 1) ^ 2 = 1 := by
        intro i _; simp
      rw [Finset.prod_eq_one h1, one_smul, neg_div]
    have hd2 : HasDerivAt
        (fun u : ℂ => ∏ j ∈ Finset.range (k + 1), (((j : ℂ) + 1 / 2) ^ 2 / (((j : ℂ) + 1 / 2) ^ 2 - u)))
        (∑ j ∈ Finset.range (k + 1), (1 : ℂ) / ((j : ℂ) + 1 / 2) ^ 2) 0 := by
      have h := hasDerivAt_prod_div_linear (Finset.range (k + 1)) (fun j => ((j : ℂ) + 1 / 2) ^ 2) (-1)
        (fun j _ => by
          have : ((j : ℂ) + 1 / 2) ^ 2 = ((((j : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity))
      have heq_f : (fun u : ℂ => ∏ j ∈ Finset.range (k + 1),
          (((j : ℂ) + 1 / 2) ^ 2 / (((j : ℂ) + 1 / 2) ^ 2 + (-1) * u))) =
          (fun u : ℂ => ∏ j ∈ Finset.range (k + 1),
          (((j : ℂ) + 1 / 2) ^ 2 / (((j : ℂ) + 1 / 2) ^ 2 - u))) := by
        ext u; refine Finset.prod_congr rfl fun j _ => by ring
      rw [heq_f] at h
      refine h.congr_deriv ?_
      simp [neg_div]
    have hp1_0 : (∏ j ∈ Finset.range k, ((1 : ℂ) - 9 * 0 / ((j : ℂ) + 1) ^ 2)) = 1 :=
      Finset.prod_eq_one fun j _ => by simp
    have hp2_0 : (∏ j ∈ Finset.range (k + 1), (((j : ℂ) + 1 / 2) ^ 2 / (((j : ℂ) + 1 / 2) ^ 2 - 0))) = 1 :=
      Finset.prod_eq_one fun j _ => by
        have hne : ((j : ℂ) + 1 / 2) ^ 2 ≠ 0 := by
          have : ((j : ℂ) + 1 / 2) ^ 2 = ((((j : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
        rw [sub_zero, div_self hne]
    have hd_all := (hd1.fun_mul hd2).const_mul ((8 * (k : ℂ) + 5) * (d (k + 1) : ℂ))
    have hfun : T_u k = fun u : ℂ => ((8 * (k : ℂ) + 5) * (d (k + 1) : ℂ)) *
        ((∏ j ∈ Finset.range k, (1 - 9 * u / ((j : ℂ) + 1) ^ 2)) *
         (∏ j ∈ Finset.range (k + 1), (((j : ℂ) + 1 / 2) ^ 2 / (((j : ℂ) + 1 / 2) ^ 2 - u)))) := by
      ext u; unfold T_u; ring
    rw [hfun, hd_all.deriv, hp1_0, hp2_0]
    have hs1 : (∑ j ∈ Finset.range k, (9 : ℂ) / ((j : ℂ) + 1) ^ 2) = 9 * ((H 2 k : ℝ) : ℂ) := by
      have hr := congrArg (fun x : ℝ => (9 : ℂ) * (x : ℂ)) (sum_range_sq_eq_H2 k)
      rw [← hr, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    have hs2 : (∑ j ∈ Finset.range (k + 1), (1 : ℂ) / ((j : ℂ) + 1 / 2) ^ 2) =
        ((4 * H 2 (2 * k + 1) - H 2 k : ℝ) : ℂ) := by
      have hr := congrArg ((↑) : ℝ → ℂ) (sum_half_sq_eq_H2 k)
      rw [← hr, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [hs1, hs2]
    push_cast
    ring
  -- Compute deriv U 0 = π^3 / (18 * √3) via U (y^2) = (√3/18) * tan(π*y) / y!
  set U : ℂ → ℂ := fun u => ∑' k : ℕ, T_u k u
  have hU_hasDeriv : HasDerivAt U (deriv U 0) 0 :=
    (hU_diff.differentiableAt (hU_open.mem_nhds h0_mem)).hasDerivAt
  have hU_slope : Tendsto (fun u : ℂ => (U u - U 0) / u) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv U 0)) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using (hasDerivAt_iff_tendsto_slope_zero).mp hU_hasDeriv
  have hsq_tend : Tendsto (fun y : ℝ => ((y : ℂ) ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun y : ℝ => ((y : ℂ) ^ 2)) 0 :=
        ((Complex.continuous_ofReal).pow 2).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hy)
  have ht1 : Tendsto (fun y : ℝ => (U ((y : ℂ) ^ 2) - U 0) / (y : ℂ) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (deriv U 0)) :=
    hU_slope.comp hsq_tend
  have hU0 : U 0 = ((Real.sqrt 3 * Real.pi / 18 : ℝ) : ℂ) := by
    have h1 : U 0 = S 0 0 := by
      unfold U S
      congr 1; ext k; simpa using T_u_sq_eq k 0
    rw [h1]
    have hhas : HasSum (fun k : ℕ => T k 0 0) ((Real.sqrt 3 * Real.pi / 18 : ℝ) : ℂ) := by
      have hr : HasSum (fun k : ℕ => (((8 * ((k + 1 : ℕ) : ℝ) - 3) * d (k + 1) : ℝ) : ℂ))
          ((Real.sqrt 3 * Real.pi / 18 : ℝ) : ℂ) := by
        simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasSum identity_one
      have hfun : (fun k : ℕ => (((8 * ((k + 1 : ℕ) : ℝ) - 3) * d (k + 1) : ℝ) : ℂ)) =
          (fun k : ℕ => T k 0 0) := by
        ext k; rw [T_zero_zero]; push_cast; rfl
      rwa [hfun] at hr
    exact hhas.tsum_eq
  have ht2 : Tendsto (fun y : ℝ => (U ((y : ℂ) ^ 2) - U 0) / (y : ℂ) ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (((Real.pi ^ 3 / (18 * Real.sqrt 3) : ℝ) : ℂ))) := by
    have hreal : Tendsto (fun y : ℝ => (Real.sqrt 3 / 18) * ((Real.tan (Real.pi * y) - Real.pi * y) / y ^ 3))
        (𝓝[≠] (0 : ℝ)) (𝓝 (Real.pi ^ 3 / (18 * Real.sqrt 3))) := by
      have h := tendsto_tan_sub_div_cube.const_mul (Real.sqrt 3 / 18)
      have hval : Real.sqrt 3 / 18 * (Real.pi ^ 3 / 3) = Real.pi ^ 3 / (18 * Real.sqrt 3) := by
        have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        have hrt3 : Real.sqrt 3 ≠ 0 := by positivity
        field_simp [hrt3]
        nlinarith [hsq]
      rwa [hval] at h
    have hcomp := (Complex.continuous_ofReal.tendsto _).comp hreal
    refine hcomp.congr' ?_
    have hball : ∀ᶠ y in 𝓝[≠] (0 : ℝ), |y| < 1 / 4 := by
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
      exact ⟨1 / 4, by norm_num, fun y ⟨hy, _⟩ => by simpa [Metric.mem_ball, Real.dist_eq] using hy⟩
    filter_upwards [hball, self_mem_nhdsWithin] with y hy hy0
    have hyD : (y : ℂ) ∈ D := by
      intro n hn
      have hr := congrArg Complex.re hn
      simp only [ofReal_re, add_re, intCast_re, div_ofNat_re, one_re] at hr
      have habs : |(n : ℝ) + 1 / 2| < 1 / 4 := by rwa [← hr]
      rcases le_or_gt 0 n with hge | hlt
      · have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        rw [abs_of_nonneg (by linarith)] at habs; linarith
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        rw [abs_of_neg (by linarith)] at habs; linarith
    have hUy : U ((y : ℂ) ^ 2) = ((Real.sqrt 3 / 18 : ℝ) : ℂ) * Complex.tan ((Real.pi : ℂ) * (y : ℂ)) / (y : ℂ) := by
      have h1 : U ((y : ℂ) ^ 2) = S (y : ℂ) (-(y : ℂ)) := by
        unfold U S; congr 1; ext k; exact T_u_sq_eq k (y : ℂ)
      rw [h1]
      have h2 := fDiag_eq_tan hyD
      unfold fDiag at h2
      have hyc0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
      rw [← h2, mul_div_cancel_left₀ _ hyc0]
    simp only [Function.comp_def]
    rw [hUy, hU0]
    have htan_eq : Complex.tan ((Real.pi : ℂ) * (y : ℂ)) = ((Real.tan (Real.pi * y) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_tan]
    rw [htan_eq]
    have hyc0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
    push_cast
    field_simp [hyc0]
  have hderivU : deriv U 0 = ((Real.pi ^ 3 / (18 * Real.sqrt 3) : ℝ) : ℂ) :=
    tendsto_nhds_unique ht1 ht2
  simp_rw [hderiv_Tu] at hLHS
  change HasSum _ (deriv U 0) at hLHS
  rw [hderivU] at hLHS
  have hLHS_r := Complex.reCLM.hasSum hLHS
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hLHS_r
  have hdiv2 := hLHS_r.mul_left (1 / 2 : ℝ)
  have hfun : (fun k : ℕ => (1 / 2 : ℝ) * (2 * (d (k + 1) * (8 * ((k + 1 : ℕ) : ℝ) - 3) *
      (2 * H 2 (2 * k + 1) - 5 * H 2 k)))) =
      (fun k : ℕ => d (k + 1) * (8 * ((k + 1 : ℕ) : ℝ) - 3) * (2 * H 2 (2 * k + 1) - 5 * H 2 k)) := by
    ext k; ring
  have hval : (1 / 2 : ℝ) * (Real.pi ^ 3 / (18 * Real.sqrt 3)) = Real.pi ^ 3 / (36 * Real.sqrt 3) := by ring
  rwa [hfun, hval] at hdiv2

end Mo456779Proof

theorem OMA.solution : type_of% @OMA.S_mo_456779.main := by
  exact ⟨Mo456779Proof.identity_one, Mo456779Proof.identity_two, Mo456779Proof.identity_three⟩
