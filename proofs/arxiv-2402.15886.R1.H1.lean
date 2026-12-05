import OMAReductions.R_arxiv_2402_15886_R1
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

open scoped LaurentPolynomial Polynomial
open LaurentPolynomial

namespace OMA2402

noncomputable def G : ℕ → ℤ → ℤ[T;T⁻¹]
  | 0, r => if r = 0 then 1 else 0
  | m+1, r => G m r + T (m+1 - r) * G m (r-1)

lemma T_mul_int (a b : ℤ) : (T a * T b : ℤ[T;T⁻¹]) = T (a + b) := (T_add a b).symm

lemma G_succ' (n : ℕ) (r : ℤ) : G (n+1) r = G n r + T (n+1 - r) * G n (r-1) := rfl

lemma G_of_neg : ∀ (m : ℕ) (r : ℤ), r < 0 → G m r = 0 := by
  intro m
  induction m with
  | zero => intro r h; simp only [G, if_neg (by omega : (r:ℤ) ≠ 0)]
  | succ n ih =>
      intro r h
      rw [G_succ', ih (r - 1) (by omega : r - 1 < 0), ih r h]
      simp

lemma G_zero (m : ℕ) : G m 0 = 1 := by
  induction m with
  | zero => simp [G]
  | succ n ih =>
      simp [G_succ' n 0, ih, G_of_neg n (-1) (by omega)]

lemma gauss_rel : ∀ (m : ℕ) (r : ℤ),
    (1 - T r) * G m r = (1 - T ((m:ℤ) + 1 - r)) * G m (r-1) := by
  intro m
  induction m with
  | zero =>
      intro r
      rcases eq_or_ne r 0 with h0 | h0
      · rw [h0]; simp [G]
      · rcases eq_or_ne r 1 with h1 | h1
        · rw [h1]; simp [G]
        · have e1 : G 0 r = 0 := by simp only [G, if_neg (by omega : (r:ℤ) ≠ 0)]
          have e2 : G 0 (r-1) = 0 := by rw [G, if_neg (by omega : (r:ℤ) - 1 ≠ 0)]
          rw [e1, e2]; simp
  | succ n ih =>
      intro r
      rw [show T (((n+1 : ℕ) : ℤ) + 1 - r) = T ((n:ℤ) + 2 - r) from by push_cast; ring]
      have hB : G n ((r-1) - 1) = G n (r-2) := by
        rw [show ((r:ℤ) - 1 - 1 = r - 2) from by ring]
      have hL : G (n+1) r = G n r + T ((n:ℤ)+1-r) * G n (r-1) := rfl
      have hR : G (n+1) (r-1) = G n (r-1) + T ((n:ℤ)+2-r) * G n (r-2) := by
        rw [G_succ' n (r-1), hB]
        congr 2
        push_cast; ring
      have ihB : (1 - T (r-1)) * G n (r-1) = (1 - T ((n:ℤ)+2-r)) * G n (r-2) := by
        rw [ih (r-1), hB]
        congr 2
        push_cast; ring
      have f1 : (T r * T ((n:ℤ)+1-r) : ℤ[T;T⁻¹]) = T ((n:ℤ)+1) := by
        rw [T_mul_int, show (r + (((n:ℤ)+1-r)) = ((n:ℤ)+1)) from by ring]
      have f1c : (T ((n:ℤ)+1-r) * T r : ℤ[T;T⁻¹]) = T ((n:ℤ)+1) := by
        rw [mul_comm (T ((n:ℤ)+1-r)) (T r), f1]
      have f2 : (T ((n:ℤ)+2-r) * T (r-1) : ℤ[T;T⁻¹]) = T ((n:ℤ)+1) := by
        rw [T_mul_int, show ((((n:ℤ)+2-r)) + (r-1) = ((n:ℤ)+1)) from by ring]
      have f2c : (T (r-1) * T ((n:ℤ)+2-r) : ℤ[T;T⁻¹]) = T ((n:ℤ)+1) := by
        rw [mul_comm (T (r-1)) (T ((n:ℤ)+2-r)), f2]
      rw [hL, hR]
      simp only [mul_add]
      rw [mul_comm (1 - T ((n:ℤ)+2-r)) (T ((n:ℤ)+2-r) * G n (r-2))]
      rw [mul_assoc (T ((n:ℤ)+2-r)) (G n (r-2)) (1 - T ((n:ℤ)+2-r))]
      rw [mul_comm (G n (r-2)) (1 - T ((n:ℤ)+2-r))]
      rw [(ihB).symm]
      rw [sub_mul (1:ℤ[T;T⁻¹]) (T (r-1)) (G n (r-1))]
      rw [one_mul]
      rw [mul_sub (T ((n:ℤ)+2-r)) (G n (r-1)) (T (r-1) * G n (r-1))]
      rw [← mul_assoc (T ((n:ℤ)+2-r)) (T (r-1)) (G n (r-1))]
      rw [f2]
      rw [mul_comm (1 - T r) (T ((n:ℤ)+1-r) * G n (r-1))]
      rw [mul_assoc (T ((n:ℤ)+1-r)) (G n (r-1)) (1 - T r)]
      rw [mul_comm (G n (r-1)) (1 - T r)]
      rw [sub_mul (1:ℤ[T;T⁻¹]) (T r) (G n (r-1))]
      rw [one_mul]
      rw [mul_sub (T ((n:ℤ)+1-r)) (G n (r-1)) (T r * G n (r-1))]
      rw [← mul_assoc (T ((n:ℤ)+1-r)) (T r) (G n (r-1))]
      rw [f1c]
      rw [ih r]
      ring

lemma pascal2 (n : ℕ) (r : ℤ) : G (n+1) r = G n (r-1) + T r * G n r := by
  linear_combination (norm := ring_nf) gauss_rel n r + G_succ' n r

lemma G_of_gt : ∀ (m : ℕ) (r : ℤ), (m:ℤ) < r → G m r = 0 := by
  intro m
  induction m with
  | zero => intro r h; simp only [G, if_neg (by omega : (r:ℤ) ≠ 0)]
  | succ n ih =>
      intro r h
      rw [G_succ']
      rw [ih r (by omega : (n:ℤ) < r), ih (r-1) (by omega : (n:ℤ) < r - 1)]
      simp

noncomputable def e1 (a b i j : ℤ) : ℤ := j * (3 * (a + b) * j + 3 * b - (a + b) * i)
noncomputable def e2 (a b i j : ℤ) : ℤ := 3 * (a + b) * j * j + (3 * b + (a + b) * i) * j + b * i

noncomputable def Dsum (a b i : ℤ) (m M : ℕ) (C : ℤ) : ℤ[T;T⁻¹] :=
  ∑ j ∈ Finset.Icc (-C) C,
    (T (e1 a b i j) * G m ((M:ℤ) - 3 * j) - T (e2 a b i j) * G m ((M:ℕ) - 3 * j - i))

lemma Dsum_term_vanish (a b i : ℤ) (m M : ℕ) (j : ℤ) (hi : 0 ≤ i ∧ i ≤ 2)
    (hj : ((j:ℤ) < -((m:ℤ) + (M:ℤ))) ∨ (((m:ℤ) + (M:ℤ)) < j)) :
    (T (e1 a b i j) * G m ((M:ℤ) - 3 * j) - T (e2 a b i j) * G m ((M:ℕ) - 3 * j - i)) = 0 := by
  rcases hj with h1 | h1
  · have hgr : (m:ℤ) < ((M:ℕ) : ℤ) - 3 * j := by omega
    have hgr2 : (m:ℤ) < ((M:ℕ) : ℤ) - 3 * j - i := by omega
    simp [G_of_gt m ((M:ℤ) - 3 * j) hgr, G_of_gt m ((M:ℕ) - 3 * j - i) hgr2]
  · have hgr : ((M:ℕ) : ℤ) - 3 * j < 0 := by omega
    have hgr2 : ((M:ℕ) : ℤ) - 3 * j - i < 0 := by omega
    simp [G_of_neg m ((M:ℤ) - 3 * j) hgr, G_of_neg m ((M:ℕ) - 3 * j - i) hgr2]

lemma Dsum_ext (a b i : ℤ) (m M : ℕ) (hi : 0 ≤ i ∧ i ≤ 2) {C C' : ℤ}
    (hCC : C ≤ C') (hC : ((m:ℤ) + ((M:ℕ) : ℤ)) ≤ C) :
    Dsum a b i m M C = Dsum a b i m M C' := by
  exact Finset.sum_subset
      (fun j hj => by
        have hm := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j hmem hnotmem => by
        have hm := Finset.mem_Icc.mp hmem
        have h1 : ¬(-C ≤ j ∧ j ≤ C) := fun h => hnotmem (Finset.mem_Icc.mpr h)
        have hvs : ((j:ℤ) < -((m:ℤ)+((M:ℕ) : ℤ))) ∨ (((m:ℤ)+((M:ℤ) : ℤ)) < j) := by omega
        exact Dsum_term_vanish a b i m M j hi hvs)

lemma e1_shift (a b i j : ℤ) : e1 (a-1) (b+1) i j = e1 a b i j + 3 * j := by
  simp only [e1]
  push_cast
  ring

lemma e2_shift (a b i j : ℤ) : e2 (a-1) (b+1) i j = e2 a b i j + 3 * j + i := by
  simp only [e2]
  push_cast
  ring

lemma G_symm : ∀ (m : ℕ) (r : ℤ), G m r = G m ((m:ℤ) - r) := by
  intro m
  induction m with
  | zero =>
      intro r
      rcases eq_or_ne r 0 with h | h
      · rw [h]; simp [G]
      · have f1 : G 0 r = 0 := by simp only [G, if_neg (by omega : (r:ℤ) ≠ 0)]
        have f2 : G 0 (((0:ℕ) : ℤ) - r) = 0 := by
          rw [G, if_neg (by omega : (((0:ℕ) : ℤ) - r) ≠ 0)]
        rw [f1, f2]
  | succ n ih =>
      intro r
      rw [congrArg (G (n+1)) (show (((n+1 : ℕ) : ℤ) - r = ((n:ℤ)+1 - r)) from by push_cast; ring),
          pascal2 n r, G_succ' n ((n:ℤ)+1-r),
          congrArg T (show (((n:ℤ)+1 - ((n:ℤ)+1-r))) = r from by push_cast; ring),
          show (((n:ℤ)+1-r) - 1 = ((n:ℤ) - r)) from by push_cast; ring, ih r,
          ih (r-1),
          congrArg (G n) (show (((n:ℤ) - (r-1)) = ((n:ℤ)+1-r)) from by ring)]

lemma G_zero_of_ne (r : ℤ) (h : r ≠ 0) : G 0 r = 0 := by rw [G, if_neg h]

lemma e1_shift2 (a b i j : ℤ) : e1 (a+1) (b-1) i j = e1 a b i j - 3 * j := by
  simp only [e1]
  push_cast
  ring

lemma e2_shift2 (a b i j : ℤ) : e2 (a+1) (b-1) i j = e2 a b i j - 3 * j - i := by
  simp only [e2]
  push_cast
  ring

lemma hmon (e a k : ℤ) : (C a * T e).coeff k = if k = e then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T a e, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
  split_ifs <;> omega

lemma coeff_T_mul (n k : ℤ) : ∀ f : ℤ[T;T⁻¹], (T n * f).coeff k = f.coeff (k - n) := by
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | C_mul_T m a =>
      rw [← mul_assoc, mul_comm (T n) (C a), mul_assoc, T_mul_int,
          hmon (n + m) a k, hmon m a (k - n)]
      split_ifs <;> omega
  | add p q ih1 ih2 =>
      have hdec1 : (AddMonoidAlgebra.coeff (T n * p + T n * q)) k
          = (AddMonoidAlgebra.coeff (T n * p)) k + (AddMonoidAlgebra.coeff (T n * q)) k := by
        simp [AddMonoidAlgebra.coeff_add]
      have hdec2 : (AddMonoidAlgebra.coeff (p + q)) (k - n)
          = (AddMonoidAlgebra.coeff p) (k - n) + (AddMonoidAlgebra.coeff q) (k - n) := by
        simp [AddMonoidAlgebra.coeff_add]
      rw [mul_add, hdec1, hdec2, ih1, ih2]

lemma Dsum_base (a b i : ℤ) (hi : 1 ≤ i ∧ i ≤ 2) (C : ℤ) (hC : (0:ℤ) ≤ C) :
    Dsum a b i 0 0 C = 1 := by
  simp only [Dsum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_Icc.mpr ⟨by have := hC; omega, by omega⟩)
      (fun j hj hne => by
        have hz : (((0:ℕ) : ℤ) - 3 * j) ≠ 0 := by omega
        have hzi : (((0:ℕ) : ℤ) - 3 * j - i) ≠ 0 := by omega
        rw [G_zero_of_ne _ hz, G_zero_of_ne _ hzi, mul_zero, mul_zero, sub_zero])]
  have hG1 : G 0 (((0:ℕ) : ℤ) - 3 * 0) = 1 := by
    have hc : ((((0:ℕ) : ℤ)) - 3 * 0) = (0:ℤ) := by omega
    rw [hc, G_zero 0]
  have hG2 : G 0 (((0:ℕ) : ℤ) - 3 * 0 - i) = 0 := by
    have hc : ((((0:ℕ) : ℤ) - 3 * 0 - i)) = (-(i:ℤ)) := by omega
    rw [hc, G_of_neg 0 (-(i:ℤ)) (by have := hi.1; omega)]
  rw [show (e1 a b i 0 = (0:ℤ)) from by simp only [e1]; ring,
      show (e2 a b i 0 = b * i) from by simp only [e2]; ring,
      hG1, hG2, LaurentPolynomial.T_zero, one_mul, mul_zero, sub_zero]

lemma one_coeff_zero (k : ℤ) (hk : k ≠ 0) : ((1 : ℤ[T;T⁻¹]).coeff k) = 0 := by
  have h1 : (1 : ℤ[T;T⁻¹]) = C 1 * T 0 := LaurentPolynomial.single_eq_C_mul_T 1 0
  rw [h1, hmon 0 1 k, if_neg hk]

lemma G_coeff_neg : ∀ m : ℕ, ∀ r k : ℤ, k < 0 → (G m r).coeff k = 0 := by
  intro m
  induction m with
  | zero =>
      intro r k hk
      rcases eq_or_ne r 0 with h | h
      · rw [h, G_zero 0, one_coeff_zero k (by omega : k ≠ 0)]
      · rw [G_zero_of_ne r (by omega)]
        simp [AddMonoidAlgebra.coeff_zero]
  | succ n ih =>
      intro r k hk
      have hdec : (AddMonoidAlgebra.coeff (G n r + T ((n:ℤ) + 1 - r) * G n (r-1))) k
          = (G n r).coeff k + (T ((n:ℤ) + 1 - r) * G n (r-1)).coeff k := by
        simp [AddMonoidAlgebra.coeff_add]
      rw [G_succ', hdec, coeff_T_mul ((n:ℤ) + 1 - r) k (G n (r-1))]
      by_cases hgt : ((n:ℤ) < r - 1)
      · have h2 : G n r = 0 := G_of_gt n r (by omega)
        have h1 : (G n (r-1)).coeff (k - ((n:ℤ) + 1 - r)) = 0 := by
          rw [G_of_gt n (r-1) hgt]
          simp
        rw [h2, h1]
        simp
      · rw [ih r k hk, ih (r-1) (k - ((n:ℤ) + 1 - r)) (by push_cast; omega)]
        ring

lemma e1_pos (a b i j : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ a + b) (hi : 1 ≤ i ∧ i ≤ 2) : 0 ≤ e1 a b i j := by
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have hf2 : 3 * (a + b) * j + 3 * b - (a + b) * i ≤ 0 := by
      nlinarith [3 * (a + b) * j, 3 * b, (a + b) * i, j]
    have h1 : (0:ℤ) ≤ -j := by omega
    have h2 : (0:ℤ) ≤ -(3 * (a + b) * j + 3 * b - (a + b) * i) := by omega
    simp only [e1]
    calc j * (3 * (a + b) * j + 3 * b - (a + b) * i)
        = (-j) * (-(3 * (a + b) * j + 3 * b - (a + b) * i)) := by ring
      _ ≥ 0 := mul_nonneg h1 h2
  · subst hj
    have hexp : e1 a b i 0 = 0 := by norm_num [e1]
    omega
  · have hf1 : 0 ≤ 3 * (a + b) * j + 3 * b - (a + b) * i := by
      nlinarith [3 * (a + b) * j, 3 * b, (a + b) * i, j]
    have h2 : (0:ℤ) ≤ j := by omega
    have hexp : e1 a b i j = j * (3 * (a + b) * j + 3 * b - (a + b) * i) := rfl
    rw [hexp]
    exact mul_nonneg h2 hf1

lemma e2_pos (a b i j : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ a + b) (hi : 1 ≤ i ∧ i ≤ 2) : 0 ≤ e2 a b i j := by
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have hf1 : (a + b) * j + b ≤ 0 := by
      nlinarith [(a + b) * j, b, -j]
    have hf2 : 3 * j + i ≤ 0 := by omega
    have g1 : (0:ℤ) ≤ -(a + b) * j - b := by linarith [hf1]
    have g2 : (0:ℤ) ≤ -(3 * j + i) := by omega
    have hexp : e2 a b i j = ((a + b) * j + b) * (3 * j + i) := by
      simp only [e2]; ring
    rw [hexp]
    calc ((a + b) * j + b) * (3 * j + i)
        = (-(a + b) * j - b) * (-(3 * j + i)) := by ring
      _ ≥ 0 := mul_nonneg g1 g2
  · subst hj
    have hb' : 0 ≤ b := by omega
    have hil : 0 ≤ i := by have := hi.1; omega
    have hexp : e2 a b i 0 = b * i := by simp only [e2]; ring
    rw [hexp]
    exact mul_nonneg hb' hil
  · have hf1 : 0 ≤ (a + b) * j + b := by
      nlinarith [(a + b) * j, b, j]
    have hf2 : 0 ≤ 3 * j + i := by omega
    have hexp : e2 a b i j = ((a + b) * j + b) * (3 * j + i) := by
      simp only [e2]; ring
    rw [hexp]
    exact mul_nonneg hf1 hf2

lemma Dsum_02M0 (b : ℤ) (C : ℤ) (hC : ((2:ℕ) : ℤ) ≤ C) : Dsum 0 b 1 2 0 C = 0 := by
  simp only [Dsum, Finset.sum_sub_distrib]
  have huniv : ∀ j ∈ Finset.Icc (-C) C, j ∉ Finset.Icc (-1) 0 →
      (T (e1 0 b 1 j) * G 2 (((0:ℕ) : ℤ) - 3 * j)) = 0 ∧ (T (e2 0 b 1 j) * G 2 (((0:ℕ) : ℤ) - 3 * j - 1)) = 0 := by
    intro j hj hnot
    have h1 : ¬(-1 ≤ j ∧ j ≤ 0) := fun h => hnot (Finset.mem_Icc.mpr h)
    have hsign : ((1:ℤ) ≤ j) ∨ (j ≤ -2) := by omega
    rcases hsign with hs | hs
    · rw [G_of_neg 2 (((0:ℕ) : ℤ) - 3 * j) (by omega), mul_zero,
        G_of_neg 2 (((0:ℕ) : ℤ) - 3 * j - 1) (by omega), mul_zero]
      constructor <;> rfl
    · rw [G_of_gt 2 (((0:ℕ) : ℤ) - 3 * j) (by omega), mul_zero,
        G_of_gt 2 (((0:ℕ) : ℤ) - 3 * j - 1) (by omega), mul_zero]
      constructor <;> rfl
  have hsubA : (∑ x ∈ Finset.Icc (-1) 0, T (e1 0 b 1 x) * G 2 (((0:ℕ) : ℤ) - 3 * x))
      = (∑ x ∈ Finset.Icc (-C) C, T (e1 0 b 1 x) * G 2 (((0:ℕ) : ℤ) - 3 * x)) := by
    exact Finset.sum_subset (Finset.Icc_subset_Icc (by have := hC; omega) (by omega))
      (fun x hx hnot => by
        have hv := huniv x hx hnot
        exact hv.1)
  have hsubB : (∑ x ∈ Finset.Icc (-1) 0, T (e2 0 b 1 x) * G 2 (((0:ℕ) : ℤ) - 3 * x - 1))
      = (∑ x ∈ Finset.Icc (-C) C, T (e2 0 b 1 x) * G 2 (((0:ℕ) : ℤ) - 3 * x - 1)) := by
    exact Finset.sum_subset (Finset.Icc_subset_Icc (by have := hC; omega) (by omega))
      (fun x hx hnot => by
        have hv := huniv x hx hnot
        exact hv.2)
  rw [← hsubA, ← hsubB]
  have hdecA : (∑ x ∈ Finset.Icc (-1) 0, T (e1 0 b 1 x) * G 2 (((0:ℕ) : ℤ) - 3 * x))
      = (T (e1 0 b 1 0) * G 2 (((0:ℕ) : ℤ) - 3 * 0) + T (e1 0 b 1 (-1)) * G 2 (((0:ℕ) : ℤ) - 3 * (-1))) := by
    rw [show (Finset.Icc (-1) 0 = insert 0 (Finset.Icc (-1) (-1))) from by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega,
      Finset.sum_insert (by simp [Finset.mem_Icc] : 0 ∉ (Finset.Icc (-1) (-1) : Finset ℤ)),
      Finset.Icc_self,
      Finset.sum_singleton (fun x => T (e1 0 b 1 x) * G 2 (((0:ℕ) : ℤ) - 3 * x)) (-1)]
  have hdecB : (∑ x ∈ Finset.Icc (-1) 0, T (e2 0 b 1 x) * G 2 (((0:ℕ) : ℤ) - 3 * x - 1))
      = (T (e2 0 b 1 0) * G 2 (((0:ℕ) : ℤ) - 3 * 0 - 1) + T (e2 0 b 1 (-1)) * G 2 (((0:ℕ) : ℤ) - 3 * (-1) - 1)) := by
    rw [show (Finset.Icc (-1) 0 = insert 0 (Finset.Icc (-1) (-1))) from by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega,
      Finset.sum_insert (by simp [Finset.mem_Icc] : 0 ∉ (Finset.Icc (-1) (-1) : Finset ℤ)),
      Finset.Icc_self,
      Finset.sum_singleton (fun x => T (e2 0 b 1 x) * G 2 (((0:ℕ) : ℤ) - 3 * x - 1)) (-1)]
  rw [hdecA, hdecB]
  have he1 : T (e1 0 b 1 0) * G 2 (((0:ℕ) : ℤ) - 3 * 0) = 1 := by
    rw [show (e1 0 b 1 0 = (0:ℤ)) from by norm_num [e1],
        show (((((0:ℕ) : ℤ) - 3 * 0) = (0:ℤ))) from by omega, G_zero 2,
        LaurentPolynomial.T_zero, one_mul]
  have he2 : T (e1 0 b 1 (-1)) * G 2 (((0:ℕ) : ℤ) - 3 * (-1)) = 0 := by
    rw [show (((0:ℕ) : ℤ) - 3 * (-1) = 3) from by omega, G_of_gt 2 3 (by omega), mul_zero]
  have he3 : T (e2 0 b 1 0) * G 2 (((0:ℕ) : ℤ) - 3 * 0 - 1) = 0 := by
    rw [show ((((0:ℕ) : ℤ) - 3 * 0 - 1) = (-(1:ℤ))) from by omega,
        G_of_neg 2 (-(1:ℤ)) (by omega), mul_zero]
  have he4 : T (e2 0 b 1 (-1)) * G 2 (((0:ℕ) : ℤ) - 3 * (-1) - 1) = 1 := by
    rw [show (((0:ℕ) : ℤ) - 3 * (-1) - 1 = 2) from by omega,
        G_symm 2 2, show ((((2:ℕ) : ℤ) - 2) = (0:ℤ)) from by omega, G_zero 2,
        show (e2 0 b 1 (-1) = (0:ℤ)) from by norm_num [e2],
        LaurentPolynomial.T_zero, one_mul]
  linear_combination (norm := ring_nf) (he1 + he2 - he3 - he4)
lemma addsub4 {α : Type*} [AddCommGroup α] (A B X Y : α) :
    (A + X) - (B + Y) = (A - B) + (X - Y) := by
  abel

lemma Dsum_rec1 (a b i : ℤ) (m M : ℕ) (C : ℤ) :
    Dsum a b i (m+1) (M+1) C
      = Dsum a b i m M C + T (((M+1:ℕ) : ℤ)) * Dsum (a+1) (b-1) i m (M+1) C := by
  simp only [Dsum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [pascal2 m (((M+1:ℕ) : ℤ) - 3*j), pascal2 m (((M+1:ℕ) : ℤ) - 3*j - i),
      show ((((M+1:ℕ) : ℤ) - 3*j) - 1 = (((M:ℕ) : ℤ) - 3*j)) from by push_cast; ring,
      show (((((M+1:ℕ) : ℤ) - 3*j - i) - 1) = (((M:ℕ) : ℤ) - 3*j - i)) from by push_cast; ring]
  have hA : (T (e1 a b i j) * T (((M+1:ℕ) : ℤ) - 3*j) : ℤ[T;T⁻¹])
      = T (((M+1:ℕ) : ℤ)) * T (e1 (a+1) (b-1) i j) := by
    rw [T_mul_int, mul_comm (T (((M+1:ℕ) : ℤ))) (T (e1 (a+1) (b-1) i j)), T_mul_int, e1_shift2]
    push_cast; ring
  have hB : (T (e2 a b i j) * T (((M+1:ℕ) : ℤ) - 3*j - i) : ℤ[T;T⁻¹])
      = T (((M+1:ℕ) : ℤ)) * T (e2 (a+1) (b-1) i j) := by
    rw [T_mul_int, mul_comm (T (((M+1:ℕ) : ℤ))) (T (e2 (a+1) (b-1) i j)), T_mul_int, e2_shift2]
    push_cast; ring
  have hA' : (T (e1 a b i j) : ℤ[T;T⁻¹]) * (T (((M+1:ℕ) : ℤ) - 3*j) * G m (((M+1:ℕ) : ℤ) - 3*j))
      = T (((M+1:ℕ) : ℤ)) * (T (e1 (a+1) (b-1) i j) * G m (((M+1:ℕ) : ℤ) - 3*j)) := by
    rw [← mul_assoc, hA, mul_assoc]
  have hB' : (T (e2 a b i j) : ℤ[T;T⁻¹]) * (T (((M+1:ℕ) : ℤ) - 3*j - i) * G m (((M+1:ℕ) : ℤ) - 3*j - i))
      = T (((M+1:ℕ) : ℤ)) * (T (e2 (a+1) (b-1) i j) * G m (((M+1:ℕ) : ℤ) - 3*j - i)) := by
    rw [← mul_assoc, hB, mul_assoc]
  rw [mul_add, mul_add, hA', hB']
  rw [mul_sub]
  exact addsub4 (α := ℤ[T;T⁻¹]) _ _ _ _

lemma Dsum_rec2 (a b i : ℤ) (m M : ℕ) (hM : 1 ≤ M) (C : ℤ) :
    Dsum a b i (m+1) M C
      = Dsum a b i m M C + T (((m:ℕ)+1 : ℤ) - ((M:ℕ) : ℤ)) * Dsum (a-1) (b+1) i m (M-1) C := by
  simp only [Dsum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [G_succ' m (((M:ℕ) : ℤ) - 3*j), G_succ' m (((M:ℕ) : ℤ) - 3*j - i),
      show ((((((M:ℕ) : ℤ) - 3*j) - 1)) = ((((M:ℕ)-1:ℕ) : ℤ) - 3*j)) from by push_cast; omega,
      show ((((((M:ℕ) : ℤ) - 3*j - i) - 1)) = ((((M:ℕ)-1:ℕ) : ℤ) - 3*j - i)) from by push_cast; omega]
  have hA : (T (e1 a b i j) * T (((m:ℕ)+1 : ℤ) - (((M:ℕ) : ℤ) - 3*j)) : ℤ[T;T⁻¹])
      = T (((m:ℕ)+1 : ℤ) - ((M:ℕ) : ℤ)) * T (e1 (a-1) (b+1) i j) := by
    rw [T_mul_int, mul_comm (T (((m:ℕ)+1 : ℤ) - ((M:ℕ) : ℤ))) (T (e1 (a-1) (b+1) i j)),
        T_mul_int, e1_shift]
    push_cast; ring
  have hB : (T (e2 a b i j) * T (((m:ℕ)+1 : ℤ) - (((M:ℕ) : ℤ) - 3*j - i)) : ℤ[T;T⁻¹])
      = T (((m:ℕ)+1 : ℤ) - ((M:ℕ) : ℤ)) * T (e2 (a-1) (b+1) i j) := by
    rw [T_mul_int, mul_comm (T (((m:ℕ)+1 : ℤ) - ((M:ℕ) : ℤ))) (T (e2 (a-1) (b+1) i j)),
        T_mul_int, e2_shift]
    push_cast; ring
  rw [mul_sub, mul_add, mul_add, ← mul_assoc, ← mul_assoc, hA, hB, mul_assoc, mul_assoc]
  exact addsub4 (α := ℤ[T;T⁻¹]) _ _ _ _

lemma vanish_V1 (a i : ℤ) (m M : ℕ) (C : ℤ)
    (hW : (((m:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i) = 0) :
    Dsum a 0 i m M C = 0 := by
  have hzero0 : (T (e1 a 0 i 0) * G m (((M:ℕ) : ℤ) - 3*0)
      - T (e2 a 0 i 0) * G m (((M:ℕ) : ℤ) - 3*0 - i)) = 0 := by
    have hez1 : e1 a 0 i 0 = 0 := by simp only [e1]; ring
    have hez2 : e2 a 0 i 0 = 0 := by simp only [e2]; ring
    rw [hez1, hez2, LaurentPolynomial.T_zero,
        show ((((M:ℕ) : ℤ) - 3*0) = ((M:ℕ) : ℤ)) from by push_cast; ring,
        one_mul, one_mul, G_symm m ((M:ℕ) : ℤ),
        show ((((m:ℕ) : ℤ) - ((M:ℕ) : ℤ)) = (((M:ℕ) : ℤ) - i)) from by
          push_cast; omega,
        sub_self]
  simp only [Dsum]
  have key : ∀ j : ℤ, (T (e1 a 0 i j) * G m (((M:ℕ) : ℤ) - 3*j)
      - T (e2 a 0 i j) * G m (((M:ℕ) : ℤ) - 3*j - i)
      + (T (e1 a 0 i (-j)) * G m (((M:ℕ) : ℤ) - 3*(-j))
      - T (e2 a 0 i (-j)) * G m (((M:ℕ) : ℤ) - 3*(-j) - i))) = 0 := by
    intro j
    have hE2 : e2 a 0 i (-j) = e1 a 0 i j := by simp only [e1, e2]; ring
    have hE1 : e1 a 0 i (-j) = e2 a 0 i j := by simp only [e1, e2]; ring
    have harg1 : (((m:ℕ) : ℤ) - (((M:ℕ) : ℤ) - 3*j))
        = (((M:ℕ) : ℤ) + 3*j - i) := by push_cast; omega
    have harg2 : (((m:ℕ) : ℤ) - (((M:ℕ) : ℤ) - 3*j - i))
        = (((M:ℕ) : ℤ) + 3*j) := by push_cast; omega
    have s1 : G m (((M:ℕ) : ℤ) - 3*j) = G m (((M:ℕ) : ℤ) + 3*j - i) := by
      rw [G_symm m (((M:ℕ) : ℤ) - 3*j), harg1]
    have s2 : G m (((M:ℕ) : ℤ) - 3*j - i) = G m (((M:ℕ) : ℤ) + 3*j) := by
      rw [G_symm m (((M:ℕ) : ℤ) - 3*j - i), harg2]
    rw [hE2, hE1, s1, s2]
    ring
  exact Finset.sum_involution (fun j _ => -j) (fun j _ => key j)
      (fun j _ hf => by
        by_cases hjz : j = 0
        · subst hjz
          exact absurd hzero0 hf
        · omega)
      (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun j _ => by simp)

lemma vanish_V2 (b i : ℤ) (m M : ℕ) (C : ℤ) (hi : 1 ≤ i ∧ i ≤ 2)
    (hW : (((m:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i) = 3)
    (hC : (1 : ℤ) ≤ C ∧ ((M:ℕ) : ℤ) ≤ C) :
    Dsum 0 b i m M C = 0 := by
  simp only [Dsum]
  have C_nonneg : (0:ℤ) ≤ C := by have := hC; omega
  have M_le_C : ((M:ℕ) : ℤ) ≤ C := by have := hC; omega
  have key : ∀ j : ℤ, (T (e1 0 b i j) * G m (((M:ℕ) : ℤ) - 3*j)
      - T (e2 0 b i j) * G m (((M:ℕ) : ℤ) - 3*j - i)
      + (T (e1 0 b i (-j-1)) * G m (((M:ℕ) : ℤ) - 3*(-j-1))
      - T (e2 0 b i (-j-1)) * G m (((M:ℕ) : ℤ) - 3*(-j-1) - i))) = 0 := by
    intro j
    have hE2 : e2 0 b i (-j-1) = e1 0 b i j := by simp only [e1, e2]; ring
    have hE1 : e1 0 b i (-j-1) = e2 0 b i j := by simp only [e1, e2]; ring
    have harg1 : (((m:ℕ) : ℤ) - (((M:ℕ) : ℤ) - 3*j))
        = (((M:ℕ) : ℤ) + 3*j + 3 - i) := by push_cast; omega
    have harg2 : (((m:ℕ) : ℤ) - (((M:ℕ) : ℤ) + 3*j + 3))
        = (((M:ℕ) : ℤ) - 3*j - i) := by push_cast; omega
    have s1 : G m (((M:ℕ) : ℤ) - 3*j) = G m (((M:ℕ) : ℤ) + 3*j + 3 - i) := by
      rw [G_symm m (((M:ℕ) : ℤ) - 3*j), harg1]
    have s2 : G m (((M:ℕ) : ℤ) - 3*j - i) = G m (((M:ℕ) : ℤ) + 3*j + 3) := by
      rw [G_symm m (((M:ℕ) : ℤ) + 3*j + 3), harg2]
    rw [hE2, hE1, s1, s2]
    ring
  have h1 : (∑ x ∈ Finset.Icc (-C) (C-1), (T (e1 0 b i x) * G m (((M:ℕ) : ℤ) - 3*x)
      - T (e2 0 b i x) * G m (((M:ℕ) : ℤ) - 3*x - i))) = 0 := by
    refine Finset.sum_involution (fun j _ => -j-1) (fun j _ => key j)
      (fun j _ hf => by intro hcon; omega)
      (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun j _ => by push_cast; omega)
  have htail : (T (e1 0 b i C) * G m (((M:ℕ) : ℤ) - 3*C)
      - T (e2 0 b i C) * G m (((M:ℕ) : ℤ) - 3*C - i)) = 0 := by
    rw [G_of_neg m (((M:ℕ) : ℤ) - 3*C)
        (by omega : (((M:ℕ) : ℤ) - 3*C) < 0),
        G_of_neg m (((M:ℕ) : ℤ) - 3*C - i)
        (by omega : (((M:ℕ) : ℤ) - 3*C - i) < 0), mul_zero, mul_zero, sub_zero]
  have hsplit : (∑ x ∈ Finset.Icc (-C) C,
        (T (e1 0 b i x) * G m (((M:ℕ) : ℤ) - 3*x)
          - T (e2 0 b i x) * G m (((M:ℕ) : ℤ) - 3*x - i)))
      = ((∑ x ∈ Finset.Icc (-C) (C-1), (T (e1 0 b i x) * G m (((M:ℕ) : ℤ) - 3*x)
          - T (e2 0 b i x) * G m (((M:ℕ) : ℤ) - 3*x - i)))
        + (T (e1 0 b i C) * G m (((M:ℕ) : ℤ) - 3*C)
          - T (e2 0 b i C) * G m (((M:ℕ) : ℤ) - 3*C - i))) := by
    rw [show (((Finset.Icc (-C) C)) = insert (C:ℤ) (Finset.Icc (-C) (C-1))) from by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        omega,
        Finset.sum_insert (fun hc => by simp only [Finset.mem_Icc] at hc; omega)]
    rw [add_comm]
  rw [hsplit, h1, htail, add_zero]

lemma cloVal_family {a b i : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : a + b = 1 ∨ a + b = 2) :
    (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 1) := by
  rcases hsum with h | h <;> omega

lemma Dsum_m1_direct (a b : ℤ) (C : ℤ) (hC : (0:ℤ) ≤ C) :
    Dsum a b 1 1 0 C = 1 := by
  simp only [Dsum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_Icc.mpr ⟨by have := hC; omega, by omega⟩)
      (fun j hj hne => by
        have hm := Finset.mem_Icc.mp hj
        by_cases hjs : j ≤ 0
        · have h1 : (1:ℤ) < (((0:ℕ) : ℤ) - 3*j) := by have := hne; omega
          have h2 : (1:ℤ) < (((0:ℕ) : ℤ) - 3*j - 1) := by have := hne; omega
          rw [G_of_gt 1 (((0:ℕ) : ℤ) - 3*j) h1, G_of_gt 1 (((0:ℕ) : ℤ) - 3*j - 1) h2,
              mul_zero, mul_zero, sub_zero]
        · have h1 : (((0:ℕ) : ℤ) - 3*j) < 0 := by omega
          have h2 : (((0:ℕ) : ℤ) - 3*j - 1) < 0 := by omega
          rw [G_of_neg 1 (((0:ℕ) : ℤ) - 3*j) h1, G_of_neg 1 (((0:ℕ) : ℤ) - 3*j - 1) h2,
              mul_zero, mul_zero, sub_zero])]
  have hA2 : e2 a b 1 0 = b := by simp only [e2]; ring
  have hA4 : G 1 (((0:ℕ) : ℤ) - 3*0 - 1) = 0 := by
    rw [show ((((0:ℕ) : ℤ) - 3*0 - 1) = (-(1:ℤ))) from by norm_num]
    try rw [G_of_neg 1 (-(1:ℤ)) (by omega)]
  have hA3 : G 1 (((0:ℕ) : ℤ) - 3*0) = 1 := G_zero 1
  rw [show (e1 a b 1 0 = (0:ℤ)) from by norm_num [e1], hA2, hA4, hA3, mul_zero, sub_zero,
      mul_one, LaurentPolynomial.T_zero]


lemma G_1_1 : G 1 1 = 1 := by
  have h1 : G 1 1 = G 0 1 + T (((0:ℕ) : ℤ) + 1 - 1) * G 0 (((1:ℤ) - 1)) :=
    G_succ' 0 1
  rw [h1]
  have e1 : G 0 ((1:ℤ)) = 0 := by simp only [G, if_neg (by omega : ((1:ℤ) ≠ 0))]
  have e2 : G 0 (((1:ℤ) - 1)) = 1 := by rw [show (((1:ℤ) - 1) = (0:ℤ)) from by ring]; exact G_zero 0
  rw [e1, e2]
  rw [show (((0:ℕ) : ℤ) + 1 - 1) = (0:ℤ) from by norm_num]
  simp [LaurentPolynomial.T_zero]

lemma Dsum_0b2 (b : ℤ) (C : ℤ) (hC : (1:ℤ) ≤ C) : Dsum 0 b 2 1 0 C = 0 := by
  simp only [Dsum]
  have huniv : ∀ j ∈ Finset.Icc (-(C:ℤ)) C, j ∉ Finset.Icc (-1) 0 →
      (T (e1 0 b 2 j) * G 1 (((0:ℕ) : ℤ) - 3 * j)
        - T (e2 0 b 2 j) * G 1 (((0:ℕ) : ℤ) - 3 * j - 2)) = 0 := by
    intro j hj hnot
    have h1 : ¬(-1 ≤ j ∧ j ≤ 0) := fun h => hnot (Finset.mem_Icc.mpr h)
    rcases (show j ≤ -2 ∨ 1 ≤ j from by omega) with hs | hs
    · rw [G_of_gt 1 (((0:ℕ) : ℤ) - 3 * j) (by omega : (1:ℤ) < ((0:ℕ) : ℤ) - 3 * j),
        G_of_gt 1 (((0:ℕ) : ℤ) - 3 * j - 2) (by omega : (1:ℤ) < ((0:ℕ) : ℤ) - 3 * j - 2),
        mul_zero, mul_zero, sub_zero]
    · rw [G_of_neg 1 (((0:ℕ) : ℤ) - 3 * j) (by omega : (((0:ℕ) : ℤ) - 3 * j) < 0),
        G_of_neg 1 (((0:ℕ) : ℤ) - 3 * j - 2) (by omega : (((0:ℕ) : ℤ) - 3 * j - 2) < 0),
        mul_zero, mul_zero, sub_zero]
  have hsub : (∑ x ∈ Finset.Icc (-1) 0, (T (e1 0 b 2 x) * G 1 (((0:ℕ) : ℤ) - 3 * x)
      - T (e2 0 b 2 x) * G 1 (((0:ℕ) : ℤ) - 3 * x - 2)))
      = (∑ x ∈ Finset.Icc (-(C:ℤ)) C, (T (e1 0 b 2 x) * G 1 (((0:ℕ) : ℤ) - 3 * x)
      - T (e2 0 b 2 x) * G 1 (((0:ℕ) : ℤ) - 3 * x - 2))) := by
    exact Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega))
      (fun x hx hnot => by exact huniv x hx hnot)
  have hsplit : (∑ x ∈ Finset.Icc (-1) 0, (T (e1 0 b 2 x) * G 1 (((0:ℕ) : ℤ) - 3 * x)
      - T (e2 0 b 2 x) * G 1 (((0:ℕ) : ℤ) - 3 * x - 2)))
      = ((T (e1 0 b 2 (-1)) * G 1 (((0:ℕ) : ℤ) - 3 * (-1))
        - T (e2 0 b 2 (-1)) * G 1 (((0:ℕ) : ℤ) - 3 * (-1) - 2))
        + (T (e1 0 b 2 0) * G 1 (((0:ℕ) : ℤ) - 3 * 0)
        - T (e2 0 b 2 0) * G 1 (((0:ℕ) : ℤ) - 3 * 0 - 2))) := by
    rw [show ((Finset.Icc (-1) 0) = insert (0:ℤ) (Finset.Icc (-1) (-1))) from by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega,
      Finset.sum_insert (by simp [Finset.mem_Icc] : (0:ℤ) ∉ (Finset.Icc (-1) (-1) : Finset ℤ)),
      Finset.Icc_self,
      Finset.sum_singleton (fun x => (T (e1 0 b 2 x) * G 1 (((0:ℕ) : ℤ) - 3 * x)
        - T (e2 0 b 2 x) * G 1 (((0:ℕ) : ℤ) - 3 * x - 2))) (-1)]
    abel
  have hG0 : G 1 (((0:ℕ) : ℤ) - 3 * 0) = 1 := by
    rw [show (((0:ℕ) : ℤ) - 3 * 0) = (0:ℤ) from by norm_num]; exact G_zero 1
  have hG1' : G 1 (((0:ℕ) : ℤ) - 3 * 0 - 2) = 0 := by
    rw [show (((0:ℕ) : ℤ) - 3 * 0 - 2) = (-2:ℤ) from by norm_num]
    exact G_of_neg 1 (-2) (by norm_num)
  have hG2' : G 1 (((0:ℕ) : ℤ) - 3 * (-1)) = 0 := by
    rw [show (((0:ℕ) : ℤ) - 3 * (-1)) = (3:ℤ) from by norm_num]
    exact G_of_gt 1 3 (by norm_num)
  have hG3' : G 1 (((0:ℕ) : ℤ) - 3 * (-1) - 2) = 1 := by
    rw [show (((0:ℕ) : ℤ) - 3 * (-1) - 2) = (1:ℤ) from by norm_num]; exact G_1_1
  have hE0 : e1 0 b 2 0 = 0 := by simp only [e1]; ring
  have hE1m : e1 0 b 2 (-1) = 2 * b := by simp only [e1]; ring
  have hE2m : e2 0 b 2 (-1) = 0 := by simp only [e2]; ring
  have hE0' : e2 0 b 2 0 = 2 * b := by simp only [e2]; ring
  rw [← hsub, hsplit]
  rw [hG2', hG3', hG0, hG1', hE0, hE2m, hE1m, hE0', LaurentPolynomial.T_zero]
  ring
lemma Dsum_rec1p (a b i : ℤ) (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M) (C : ℤ) :
    Dsum a b i m M C
      = Dsum a b i (m-1) (M-1) C + T ((M:ℕ) : ℤ) * Dsum (a+1) (b-1) i (m-1) M C := by
  have hm1 : ((m-1:ℕ)) + 1 = m := by omega
  have hM1 : ((M-1:ℕ)) + 1 = M := by omega
  have hxx : Dsum a b i m M C = Dsum a b i ((m-1:ℕ)+1) ((M-1:ℕ)+1) C := by rw [hm1, hM1]
  rw [hxx, Dsum_rec1 a b i (m-1) (M-1) C]
  have hT : (((M - 1 : ℕ) + 1 : ℕ) : ℤ) = ((M:ℕ) : ℤ) := by rw [hM1]
  rw [congrArg T hT, hM1]

lemma Dsum_rec2p (a b i : ℤ) (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M) (C : ℤ) :
    Dsum a b i m M C
      = Dsum a b i (m-1) M C
          + T ((((m:ℕ) - 1 : ℕ) + 1 : ℤ) - ((M:ℕ) : ℤ))
              * Dsum (a-1) (b+1) i (m-1) (M-1) C := by
  have hm1 : ((m-1:ℕ)) + 1 = m := by omega
  have hxx : Dsum a b i m M C = Dsum a b i ((m-1:ℕ)+1) M C := by rw [hm1]
  rw [hxx, Dsum_rec2 a b i (m-1) M hM C]



noncomputable def cloVal : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ[T;T⁻¹]
  | 0, 1, 1, M, W => if W = 3 then 0 else T (M * (M + 2*W - 3))
  | 0, 1, 2, M, W => if W = 3 then 0 else T ((M-1)*(M-1) + (W-1)*(2*M-1))
  | 0, 2, 1, M, W => if W = 2 then T M else 0
  | 0, 2, 2, M, W => if W = 2 then T M else 0
  | 1, 0, 1, M, W => if W = 0 then 0 else T (M*M)
  | 1, 0, 2, M, W => if W = 0 then 0 else T (M*(M-1))
  | 1, 1, _, M, W => 1
  | 2, 0, 1, M, W => if W = 0 then 0 else T M
  | 2, 0, 2, M, W => if W = 0 then 0 else T (M-1)
  | _, _, _, _, _ => 0

lemma clo_R1_011 (M W : ℤ) (h1 : (1:ℤ) ≤ W) (h2 : W ≤ 2) :
    cloVal 0 1 1 M W = cloVal 0 1 1 (M-1) (W+1) + T M * cloVal 1 0 1 M (W-1) := by
  rcases (show W = 1 ∨ W = 2 from by omega) with hW | hW <;> subst hW
  · simp only [cloVal]
    rw [if_neg (by norm_num : (1:ℤ) ≠ 3), if_neg (by norm_num : (1:ℤ)+1 ≠ 3),
      if_pos (by norm_num : ((1:ℤ)-1 : ℤ) = 0), mul_zero, add_zero]
    congr 1
    ring
  · simp only [cloVal]
    rw [if_neg (by norm_num : (2:ℤ) ≠ 3), if_pos (by norm_num : ((2:ℤ)+1 : ℤ) = 3),
      if_neg (by norm_num : ((2:ℤ)-1 : ℤ) ≠ 0), zero_add, T_mul_int]
    congr 1
    ring

lemma clo_R1_012 (M W : ℤ) (h1 : (1:ℤ) ≤ W) (h2 : W ≤ 2) :
    cloVal 0 1 2 M W = cloVal 0 1 2 (M-1) (W+1) + T M * cloVal 1 0 2 M (W-1) := by
  rcases (show W = 1 ∨ W = 2 from by omega) with hW | hW <;> subst hW
  · simp only [cloVal]
    rw [if_neg (by norm_num : (1:ℤ) ≠ 3), if_neg (by norm_num : (1:ℤ)+1 ≠ 3),
      if_pos (by norm_num : ((1:ℤ)-1 : ℤ) = 0), mul_zero, add_zero]
    congr 1
    ring
  · simp only [cloVal]
    rw [if_neg (by norm_num : (2:ℤ) ≠ 3), if_pos (by norm_num : ((2:ℤ)+1 : ℤ) = 3),
      if_neg (by norm_num : ((2:ℤ)-1 : ℤ) ≠ 0), zero_add, T_mul_int]
    congr 1
    ring

lemma clo_R1_021 (M W : ℤ) (h1 : (2:ℤ) ≤ W) (h2 : W ≤ 2) :
    cloVal 0 2 1 M W = cloVal 0 2 1 (M-1) (W+1) + T M * cloVal 1 1 1 M (W-1) := by
  rcases (show W = 2 from by omega) with rfl
  simp only [cloVal]
  rw [if_pos (by trivial), if_neg (by norm_num : (2:ℤ)+1 ≠ 2), zero_add, mul_one]

lemma clo_R1_022 (M W : ℤ) (h1 : (2:ℤ) ≤ W) (h2 : W ≤ 2) :
    cloVal 0 2 2 M W = cloVal 0 2 2 (M-1) (W+1) + T M * cloVal 1 1 2 M (W-1) := by
  rcases (show W = 2 from by omega) with rfl
  simp only [cloVal]
  rw [if_pos (by trivial), if_neg (by norm_num : (2:ℤ)+1 ≠ 2), zero_add, mul_one]

lemma clo_R1_111 (M W : ℤ) (h1 : (1:ℤ) ≤ W) (h2 : W ≤ 1) :
    cloVal 1 1 1 M W = cloVal 1 1 1 (M-1) (W+1) + T M * cloVal 2 0 1 M (W-1) := by
  rcases (show W = 1 from by omega) with rfl
  simp only [cloVal]
  rw [if_pos (by norm_num : ((1:ℤ)-1 : ℤ) = 0), mul_zero, add_zero]

lemma clo_R1_112 (M W : ℤ) (h1 : (1:ℤ) ≤ W) (h2 : W ≤ 1) :
    cloVal 1 1 2 M W = cloVal 1 1 2 (M-1) (W+1) + T M * cloVal 2 0 2 M (W-1) := by
  rcases (show W = 1 from by omega) with rfl
  simp only [cloVal]
  rw [if_pos (by norm_num : ((1:ℤ)-1 : ℤ) = 0), mul_zero, add_zero]

lemma clo_R2_101 (M W : ℤ) (h1 : (1:ℤ) ≤ W) (h2 : W ≤ 2) :
    cloVal 1 0 1 M W = cloVal 1 0 1 M (W-1) + T (W+M-1) * cloVal 0 1 1 (M-1) (W+1) := by
  rcases (show W = 1 ∨ W = 2 from by omega) with hW | hW <;> subst hW
  · simp only [cloVal]
    rw [if_neg (by norm_num : (1:ℤ) ≠ 0), if_pos (by norm_num : ((1:ℤ)-1 : ℤ) = 0),
      if_neg (by norm_num : (1:ℤ)+1 ≠ 3), zero_add, T_mul_int]
    congr 1
    ring
  · simp only [cloVal]
    rw [if_neg (by norm_num : (2:ℤ) ≠ 0), if_neg (by norm_num : ((2:ℤ)-1 : ℤ) ≠ 0),
      if_pos (by norm_num : ((2:ℤ)+1 : ℤ) = 3), mul_zero, add_zero]

lemma clo_R2_102 (M W : ℤ) (h1 : (1:ℤ) ≤ W) (h2 : W ≤ 2) :
    cloVal 1 0 2 M W = cloVal 1 0 2 M (W-1) + T (W+M-2) * cloVal 0 1 2 (M-1) (W+1) := by
  rcases (show W = 1 ∨ W = 2 from by omega) with hW | hW <;> subst hW
  · simp only [cloVal]
    rw [if_neg (by norm_num : (1:ℤ) ≠ 0), if_pos (by norm_num : ((1:ℤ)-1 : ℤ) = 0),
      if_neg (by norm_num : (1:ℤ)+1 ≠ 3), zero_add, T_mul_int]
    congr 1
    ring
  · simp only [cloVal]
    rw [if_neg (by norm_num : (2:ℤ) ≠ 0), if_neg (by norm_num : ((2:ℤ)-1 : ℤ) ≠ 0),
      if_pos (by norm_num : ((2:ℤ)+1 : ℤ) = 3), mul_zero, add_zero]

lemma clo_R2_201 (M W : ℤ) (h1 : (1:ℤ) ≤ W) (h2 : W ≤ 1) :
    cloVal 2 0 1 M W = cloVal 2 0 1 M (W-1) + T (W+M-1) * cloVal 1 1 1 (M-1) (W+1) := by
  rcases (show W = 1 from by omega) with rfl
  simp only [cloVal]
  rw [if_neg (by norm_num : (1:ℤ) ≠ 0), if_pos (by norm_num : ((1:ℤ)-1 : ℤ) = 0),
    zero_add, mul_one]
  congr 1
  ring

lemma clo_R2_202 (M W : ℤ) (h1 : (1:ℤ) ≤ W) (h2 : W ≤ 1) :
    cloVal 2 0 2 M W = cloVal 2 0 2 M (W-1) + T (W+M-2) * cloVal 1 1 2 (M-1) (W+1) := by
  rcases (show W = 1 from by omega) with rfl
  simp only [cloVal]
  rw [if_neg (by norm_num : (1:ℤ) ≠ 0), if_pos (by norm_num : ((1:ℤ)-1 : ℤ) = 0),
    zero_add, mul_one]
  congr 1
  ring

lemma clo_R2_111 (M W : ℤ) (h1 : (1:ℤ) ≤ W) (h2 : W ≤ 2) (hn : W ≠ 1) :
    cloVal 1 1 1 M W = cloVal 1 1 1 M (W-1) + T (W+M-1) * cloVal 0 2 1 (M-1) (W+1) := by
  rcases (show W = 2 from by omega) with rfl
  simp only [cloVal]
  rw [if_neg (by norm_num : ((2:ℤ)+1 : ℤ) ≠ 2), mul_zero, add_zero]

lemma clo_R2_112 (M W : ℤ) (h1 : (1:ℤ) ≤ W) (h2 : W ≤ 2) (hn : W ≠ 1) :
    cloVal 1 1 2 M W = cloVal 1 1 2 M (W-1) + T (W+M-2) * cloVal 0 2 2 (M-1) (W+1) := by
  rcases (show W = 2 from by omega) with rfl
  simp only [cloVal]
  rw [if_neg (by norm_num : ((2:ℤ)+1 : ℤ) ≠ 2), mul_zero, add_zero]
lemma clo_m00 (a b i : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : a + b = 1 ∨ a + b = 2)
    (hi : 1 ≤ i ∧ i ≤ 2) (hwl : b ≤ i) (hwu : i ≤ 3 - a) :
    cloVal a b i 0 i = 1 := by
  rcases hsum with hs | hs
  · rcases (show a = 0 ∨ a = 1 from by omega) with hae | hae
    · subst hae
      have hbe : b = 1 := by omega
      subst hbe
      rcases (show i = 1 ∨ i = 2 from by omega) with hie | hie
      · subst hie
        norm_num [cloVal, LaurentPolynomial.T_zero, mul_zero, add_zero, zero_mul, zero_add]
      · subst hie
        norm_num [cloVal, LaurentPolynomial.T_zero, mul_zero, add_zero, zero_mul, zero_add]
    · subst hae
      have hbe : b = 0 := by omega
      subst hbe
      rcases (show i = 1 ∨ i = 2 from by omega) with hie | hie
      · subst hie
        norm_num [cloVal, LaurentPolynomial.T_zero, mul_zero, add_zero, zero_mul, zero_add]
      · subst hie
        norm_num [cloVal, LaurentPolynomial.T_zero, mul_zero, add_zero, zero_mul, zero_add]
  · rcases (show a = 0 ∨ a = 1 ∨ a = 2 from by omega) with hae | hae | hae
    · subst hae
      have hbe : b = 2 := by omega
      subst hbe
      rcases (show i = 1 ∨ i = 2 from by omega) with hie | hie
      · omega
      · subst hie
        norm_num [cloVal, LaurentPolynomial.T_zero, mul_zero, add_zero, zero_mul, zero_add]
    · subst hae
      have hbe : b = 1 := by omega
      subst hbe
      norm_num [cloVal, LaurentPolynomial.T_zero, mul_zero, add_zero, zero_mul, zero_add]
    · subst hae
      have hbe : b = 0 := by omega
      subst hbe
      rcases (show i = 1 ∨ i = 2 from by omega) with hie | hie
      · subst hie
        norm_num [cloVal, LaurentPolynomial.T_zero, mul_zero, add_zero, zero_mul, zero_add]
      · omega

theorem borwein_mono (m : ℕ) : ∀ a b i : ℤ, 0 ≤ a → 0 ≤ b →
    (a + b = 1 ∨ a + b = 2) → 1 ≤ i → i ≤ 2 →
    ∀ M : ℕ, ∀ C : ℤ, (1:ℤ) ≤ C → ((M:ℕ) : ℤ) ≤ C →
    b ≤ ((m:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i →
    ((m:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i ≤ 3 - a →
    Dsum a b i m M C = cloVal a b i ((M:ℕ) : ℤ) (((m:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i) := by
  induction m with
  | zero =>
    intro a b i ha hb hsum hi hii M C hC1 hMC hWl hWu
    by_cases hM : M = 0
    · subst hM
      have hwl : b ≤ i := by omega
      have hwu : i ≤ 3 - a := by omega
      norm_num
      rw [Dsum_base a b i ⟨hi, hii⟩ C (by omega), clo_m00 a b i ha hb hsum ⟨hi, hii⟩ hwl hwu]
    · -- M ≥ 1, m = 0: b = 0, M = 1, i = 2 forced
      have hb0 : b = 0 := by omega
      have hM1 : M = 1 := by omega
      have hie : i = 2 := by omega
      subst hb0; subst hM1; subst hie
      rw [show (((0:ℕ) : ℤ) - ((1:ℕ) : ℤ) - ((1:ℕ) : ℤ) + 2) = (0:ℤ) from by norm_num]
      rw [vanish_V1 a 2 0 1 C (by norm_num : (((0:ℕ) : ℤ) - ((1:ℕ) : ℤ) - ((1:ℕ) : ℤ) + 2) = 0)]
      rcases (show a = 1 ∨ a = 2 from by omega) with hae | hae <;> subst hae <;>
        norm_num [cloVal]
  | succ m ih =>
    intro a b i ha hb hsum hi hii M C hC1 hMC hWl hWu
    by_cases hWz : ((((m:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) = -1
    · -- level-m window = -1 ⟹ level-(m+1) window = 0 ⟹ b = 0: vanish
      have hb0 : b = 0 := by omega
      subst hb0
      have hWe : (((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i) = 0 := by omega
      rw [vanish_V1 a i (m+1) M C hWe, hWe]
      rcases (show a = 1 ∨ a = 2 from by omega) with hae | hae <;>
        rcases (show i = 1 ∨ i = 2 from by omega) with hie | hie <;>
        subst hae <;> subst hie <;> norm_num [cloVal]
    · by_cases hC2f : a = 0 ∧ ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) = 3
      · rw [hC2f.1, vanish_V2 b i (m+1) M C ⟨hi, hii⟩ hC2f.2 ⟨hC1, hMC⟩, hC2f.2]
        rcases hsum with hs | hs
        · have hbe : b = 1 := by omega
          subst hbe
          rcases (show i = 1 ∨ i = 2 from by omega) with hie | hie <;> subst hie <;>
            norm_num [cloVal]
        · have hbe : b = 2 := by omega
          subst hbe
          rcases (show i = 1 ∨ i = 2 from by omega) with hie | hie <;> subst hie <;>
            norm_num [cloVal]
      · -- recursions
        by_cases hM0 : M = 0
        · subst hM0
          -- window = (m+1) + i ≤ 3 - a ⟹ m ≤ 1: two degenerate levels
          have hml : m = 0 ∨ m = 1 := by omega
          rcases hml with hm | hm
          · subst hm
            rcases (show i = 1 ∨ i = 2 from by omega) with hie | hie
            · subst hie
              rw [show (Dsum a b 1 ((0:ℕ)+1) 0 C : ℤ[T;T⁻¹]) = Dsum a b 1 1 0 C from rfl,
                Dsum_m1_direct a b C (by omega)]
              rcases cloVal_family (i := (1:ℤ)) ha hb hsum with
                ⟨hae, hbe⟩ | ⟨hae, hbe⟩ | ⟨hae, hbe⟩ | ⟨hae, hbe⟩ | ⟨hae, hbe⟩ <;>
                subst hae <;> subst hbe <;> norm_num [cloVal]
            · subst hie
              have ha0 : a = 0 := by omega
              subst ha0
              rw [show (Dsum 0 b 2 ((0:ℕ)+1) 0 C : ℤ[T;T⁻¹]) = Dsum 0 b 2 1 0 C from rfl,
                Dsum_0b2 b C (by have := hC1; omega)]
              rcases hsum with hs | hs
              · have hbe : b = 1 := by omega
                subst hbe; norm_num [cloVal]
              · have hbe : b = 2 := by omega
                subst hbe; norm_num [cloVal]
          · subst hm
            have ha0 : a = 0 := by omega
            have hie1 : i = 1 := by omega
            subst ha0; subst hie1
            rw [show (Dsum 0 b 1 2 0 C : ℤ[T;T⁻¹]) = Dsum 0 b 1 2 0 (C+1) from
              Dsum_ext 0 b 1 2 0 ⟨by omega, hii⟩ (by omega) (by omega),
              Dsum_02M0 b (C+1) (by have := hC1; omega)]
            rcases hsum with hs | hs
            · have hbe : b = 1 := by omega
              subst hbe; norm_num [cloVal]
            · have hbe : b = 2 := by omega
              subst hbe; norm_num [cloVal]
        · -- M ≥ 1: dispatch — rec2p iff (1 ≤ a ∧ b < W'), else rec1p (b ≥ 1 ∧ W' ≤ 2 - a)
          have hM : 1 ≤ (M:ℕ) := by omega
          have hWm1 : ((((m:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) =
              ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) - 1 := by push_cast; omega
          have hWp1 : ((((m:ℕ) : ℤ) - ((M-1:ℕ) : ℤ) - ((M-1:ℕ) : ℤ) + i)) =
              ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) + 1 := by push_cast; omega
          have hMc : (((M-1:ℕ)) : ℤ) = ((M:ℤ) - 1) := by push_cast; omega
          by_cases hrec2 : ((1:ℤ) ≤ a ∧
            b < (((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i))
          · -- rec2p path
            obtain ⟨ha1, hbW⟩ := hrec2
            have ht1w : b ≤ ((((m:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) := by omega
            have ht1u : ((((m:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) ≤ 3 - a := by omega
            have ht2w : (b + 1) ≤ ((((m:ℕ) : ℤ) - ((M-1:ℕ) : ℤ) - ((M-1:ℕ) : ℤ) + i)) := by omega
            have ht2u : ((((m:ℕ) : ℤ) - ((M-1:ℕ) : ℤ) - ((M-1:ℕ) : ℤ) + i)) ≤ 3 - (a - 1) := by omega
            have hTarg : (T (((((m:ℕ) : ℤ) + 1) - ((M:ℕ) : ℤ))) : ℤ[T;T⁻¹]) =
                T (((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) + ((M:ℕ) : ℤ) - i) := by
              congr 1; push_cast; omega
            rw [Dsum_rec2p a b i (m+1) M (by omega) hM C]
            rw [show (((m+1:ℕ) - 1 : ℕ) = m) from by omega]
            rw [ih a b i ha hb hsum hi hii M C hC1 hMC ht1w ht1u, hWm1]
            rw [ih (a-1) (b+1) i (by omega) (by omega) (by omega) hi hii (M-1) C hC1
              (by omega) ht2w ht2u, hWp1, hMc, hTarg]
            rcases (show i = 1 ∨ i = 2 from by omega) with hie | hie <;> subst hie
            · rcases hsum with hs | hs
              · -- (1, 0, 1): 1 ≤ W' ≤ 2
                have hae : a = 1 := by omega
                have hbe : b = 0 := by omega
                subst hae; subst hbe
                try simp only [show (((0:ℤ) + 1) = (1:ℤ)) from rfl, show (((1:ℤ) - 1) = (0:ℤ)) from rfl,
                  show (((1:ℤ) + 1) = (2:ℤ)) from rfl, show (((2:ℤ) - 1) = (1:ℤ)) from rfl]
                rw [clo_R2_101 ((M:ℕ) : ℤ)
                  ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + 1)) (by omega) (by omega)]
              · -- (2, 0, 1): W' = 1, then (1, 1): W' = 2
                rcases (show a = 1 ∨ a = 2 from by omega) with hae | hae
                · have hbe : b = 1 := by omega
                  have hW2 : ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + 1)) = 2 := by omega
                  subst hae; subst hbe
                  try simp only [show (((0:ℤ) + 1) = (1:ℤ)) from rfl, show (((1:ℤ) - 1) = (0:ℤ)) from rfl,
                    show (((1:ℤ) + 1) = (2:ℤ)) from rfl, show (((2:ℤ) - 1) = (1:ℤ)) from rfl]
                  rw [hW2, clo_R2_111 ((M:ℕ) : ℤ) 2 (by omega) (by omega) (by omega)]
                · have hbe : b = 0 := by omega
                  have hW1 : ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + 1)) = 1 := by omega
                  subst hae; subst hbe
                  try simp only [show (((0:ℤ) + 1) = (1:ℤ)) from rfl, show (((1:ℤ) - 1) = (0:ℤ)) from rfl,
                    show (((1:ℤ) + 1) = (2:ℤ)) from rfl, show (((2:ℤ) - 1) = (1:ℤ)) from rfl]
                  rw [hW1, clo_R2_201 ((M:ℕ) : ℤ) 1 (by omega) (by omega)]
            · rcases hsum with hs | hs
              · -- (1, 0, 2): 1 ≤ W' ≤ 2
                have hae : a = 1 := by omega
                have hbe : b = 0 := by omega
                subst hae; subst hbe
                try simp only [show (((0:ℤ) + 1) = (1:ℤ)) from rfl, show (((1:ℤ) - 1) = (0:ℤ)) from rfl,
                  show (((1:ℤ) + 1) = (2:ℤ)) from rfl, show (((2:ℤ) - 1) = (1:ℤ)) from rfl]
                rw [clo_R2_102 ((M:ℕ) : ℤ)
                  ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + 2)) (by omega) (by omega)]
              · rcases (show a = 1 ∨ a = 2 from by omega) with hae | hae
                · have hbe : b = 1 := by omega
                  have hW2 : ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + 2)) = 2 := by omega
                  subst hae; subst hbe
                  try simp only [show (((0:ℤ) + 1) = (1:ℤ)) from rfl, show (((1:ℤ) - 1) = (0:ℤ)) from rfl,
                    show (((1:ℤ) + 1) = (2:ℤ)) from rfl, show (((2:ℤ) - 1) = (1:ℤ)) from rfl]
                  rw [hW2, clo_R2_112 ((M:ℕ) : ℤ) 2 (by omega) (by omega) (by omega)]
                · have hbe : b = 0 := by omega
                  have hW1 : ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + 2)) = 1 := by omega
                  subst hae; subst hbe
                  try simp only [show (((0:ℤ) + 1) = (1:ℤ)) from rfl, show (((1:ℤ) - 1) = (0:ℤ)) from rfl,
                    show (((1:ℤ) + 1) = (2:ℤ)) from rfl, show (((2:ℤ) - 1) = (1:ℤ)) from rfl]
                  rw [hW1, clo_R2_202 ((M:ℕ) : ℤ) 1 (by omega) (by omega)]
          · -- rec1p path: b ≥ 1 and W' ≤ 2 - a
            have hb1 : 1 ≤ b := by
              by_contra hbl
              push_neg at hbl
              rcases (show a = 0 ∨ (1:ℤ) ≤ a from by omega) with ha0 | haA
              · omega
              · have hbW' : b ≥ ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) := by
                  by_contra hbC
                  exact hrec2 ⟨haA, by omega⟩
                have hW0 : ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) = 0 := by omega
                exact hWz (by omega)
            have hW2a : ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) ≤ 2 - a := by
              rcases (show a = 0 ∨ (1:ℤ) ≤ a from by omega) with ha0 | haA
              · omega
              · have hbW' : b ≥ ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) := by
                  by_contra hbC
                  exact hrec2 ⟨haA, by omega⟩
                omega
            have ht1w : b ≤ ((((m:ℕ) : ℤ) - ((M-1:ℕ) : ℤ) - ((M-1:ℕ) : ℤ) + i)) := by omega
            have ht1u : ((((m:ℕ) : ℤ) - ((M-1:ℕ) : ℤ) - ((M-1:ℕ) : ℤ) + i)) ≤ 3 - a := by omega
            have ht2w : b - 1 ≤ ((((m:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) := by omega
            have ht2u : ((((m:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + i)) ≤ 3 - (a + 1) := by omega
            rw [Dsum_rec1p a b i (m+1) M (by omega) hM C]
            rw [show (((m+1:ℕ) - 1 : ℕ) = m) from by omega]
            rw [ih a b i ha hb hsum hi hii (M-1) C hC1 (by omega) ht1w ht1u, hWp1, hMc]
            rw [ih (a+1) (b-1) i (by omega) (by omega) (by omega) hi hii M C hC1 hMC ht2w ht2u,
              hWm1]
            rcases (show i = 1 ∨ i = 2 from by omega) with hie | hie <;> subst hie
            · rcases hsum with hs | hs
              · -- (0, 1, 1): 1 ≤ W' ≤ 2
                have hae : a = 0 := by omega
                have hbe : b = 1 := by omega
                subst hae; subst hbe
                try simp only [show (((0:ℤ) + 1) = (1:ℤ)) from rfl, show (((1:ℤ) - 1) = (0:ℤ)) from rfl,
                  show (((1:ℤ) + 1) = (2:ℤ)) from rfl, show (((2:ℤ) - 1) = (1:ℤ)) from rfl]
                rw [clo_R1_011 ((M:ℕ) : ℤ)
                  ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + 1)) (by omega) (by omega)]
              · -- a = 1: (1, 1, 1): W' = 1
                rcases (show a = 0 ∨ a = 1 from by omega) with hae | hae
                · have hbe : b = 2 := by omega
                  have hW2 : ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + 1)) = 2 := by omega
                  subst hae; subst hbe
                  try simp only [show (((0:ℤ) + 1) = (1:ℤ)) from rfl, show (((1:ℤ) - 1) = (0:ℤ)) from rfl,
                    show (((1:ℤ) + 1) = (2:ℤ)) from rfl, show (((2:ℤ) - 1) = (1:ℤ)) from rfl]
                  rw [hW2, clo_R1_021 ((M:ℕ) : ℤ) 2 (by omega) (by omega)]
                · have hbe : b = 1 := by omega
                  have hW1 : ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + 1)) = 1 := by omega
                  subst hae; subst hbe
                  try simp only [show (((0:ℤ) + 1) = (1:ℤ)) from rfl, show (((1:ℤ) - 1) = (0:ℤ)) from rfl,
                    show (((1:ℤ) + 1) = (2:ℤ)) from rfl, show (((2:ℤ) - 1) = (1:ℤ)) from rfl]
                  rw [hW1, clo_R1_111 ((M:ℕ) : ℤ) 1 (by omega) (by omega)]
            · rcases hsum with hs | hs
              · -- (0, 1, 2): 1 ≤ W' ≤ 2
                have hae : a = 0 := by omega
                have hbe : b = 1 := by omega
                subst hae; subst hbe
                try simp only [show (((0:ℤ) + 1) = (1:ℤ)) from rfl, show (((1:ℤ) - 1) = (0:ℤ)) from rfl,
                  show (((1:ℤ) + 1) = (2:ℤ)) from rfl, show (((2:ℤ) - 1) = (1:ℤ)) from rfl]
                rw [clo_R1_012 ((M:ℕ) : ℤ)
                  ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + 2)) (by omega) (by omega)]
              · rcases (show a = 0 ∨ a = 1 from by omega) with hae | hae
                · have hbe : b = 2 := by omega
                  have hW2 : ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + 2)) = 2 := by omega
                  subst hae; subst hbe
                  try simp only [show (((0:ℤ) + 1) = (1:ℤ)) from rfl, show (((1:ℤ) - 1) = (0:ℤ)) from rfl,
                    show (((1:ℤ) + 1) = (2:ℤ)) from rfl, show (((2:ℤ) - 1) = (1:ℤ)) from rfl]
                  rw [hW2, clo_R1_022 ((M:ℕ) : ℤ) 2 (by omega) (by omega)]
                · have hbe : b = 1 := by omega
                  have hW1 : ((((m+1:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + 2)) = 1 := by omega
                  subst hae; subst hbe
                  try simp only [show (((0:ℤ) + 1) = (1:ℤ)) from rfl, show (((1:ℤ) - 1) = (0:ℤ)) from rfl,
                    show (((1:ℤ) + 1) = (2:ℤ)) from rfl, show (((2:ℤ) - 1) = (1:ℤ)) from rfl]
                  rw [hW1, clo_R1_112 ((M:ℕ) : ℤ) 1 (by omega) (by omega)]

lemma coeff_T_eq (c k : ℤ) : (T (c:ℤ) : ℤ[T;T⁻¹]).coeff k = if k = c then (1:ℤ) else 0 := by
  rw [show ((T (c:ℤ) : ℤ[T;T⁻¹]) = C (1:ℤ) * T c) from
    LaurentPolynomial.single_eq_C_mul_T (1:ℤ) c, hmon c (1:ℤ) k]

lemma lau_one_coeff (k : ℤ) : ((1 : ℤ[T;T⁻¹]).coeff k) = if k = 0 then (1:ℤ) else 0 := by
  rw [show ((1 : ℤ[T;T⁻¹]) = T ((0:ℤ))) from rfl, coeff_T_eq]

lemma lau_coeff_add (f g : ℤ[T;T⁻¹]) (k : ℤ) :
    (f + g).coeff k = f.coeff k + g.coeff k := by
  simp [AddMonoidAlgebra.coeff_add]

lemma lau_coeff_sub (f g : ℤ[T;T⁻¹]) (k : ℤ) :
    (f - g).coeff k = f.coeff k - g.coeff k := by
  simp [AddMonoidAlgebra.coeff_sub]

lemma lau_zero_coeff (k : ℤ) : ((0 : ℤ[T;T⁻¹]).coeff k) = 0 := rfl

lemma lau_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℤ[T;T⁻¹]) (k : ℤ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      rw [Finset.sum_insert has, lau_coeff_add, Finset.sum_insert has, ih]

-- gaussianAt lemmas (the reduction file's copies are private)
private lemma gaussian_eq_zero_of_gt : ∀ n r : ℕ, n < r →
    OMA.S_arxiv_2402_15886.gaussian n r = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, r + 1, h => by
    simp only [OMA.S_arxiv_2402_15886.gaussian]
    rw [gaussian_eq_zero_of_gt n (r + 1) (by omega),
      gaussian_eq_zero_of_gt n r (by omega)]
    simp

private lemma gaussianAt_eq_zero_of_lt (n : ℕ) (r : ℤ) (hr : r < 0) :
    OMA.S_arxiv_2402_15886.gaussianAt n r = 0 := by
  simp [OMA.S_arxiv_2402_15886.gaussianAt, hr]

private lemma gaussianAt_eq_zero_of_gt (n : ℕ) (r : ℤ) (hr : (n : ℤ) < r) :
    OMA.S_arxiv_2402_15886.gaussianAt n r = 0 := by
  unfold OMA.S_arxiv_2402_15886.gaussianAt
  split_ifs with h
  · rfl
  · exact gaussian_eq_zero_of_gt n r.toNat (by omega)

private lemma gaussianAt_zero (n : ℕ) : OMA.S_arxiv_2402_15886.gaussianAt n 0 = 1 := by
  cases n <;> simp [OMA.S_arxiv_2402_15886.gaussianAt, OMA.S_arxiv_2402_15886.gaussian]

private lemma gaussianAt_pascal_left (n : ℕ) (r : ℤ) :
    OMA.S_arxiv_2402_15886.gaussianAt (n + 1) r =
      OMA.S_arxiv_2402_15886.gaussianAt n r +
        Polynomial.X ^ ((n + 1 : ℤ) - r).toNat * OMA.S_arxiv_2402_15886.gaussianAt n (r - 1) := by
  by_cases hlt : r < 0
  · rw [gaussianAt_eq_zero_of_lt _ r hlt, gaussianAt_eq_zero_of_lt _ r hlt,
      gaussianAt_eq_zero_of_lt _ (r - 1) (by omega)]
    simp
  · by_cases h0 : r = 0
    · subst h0
      rw [gaussianAt_zero, gaussianAt_zero, gaussianAt_eq_zero_of_lt _ ((0 : ℤ) - 1) (by omega)]
      simp
    · by_cases hgt : (n + 1 : ℤ) < r
      · rw [gaussianAt_eq_zero_of_gt _ r (by omega), gaussianAt_eq_zero_of_gt _ r (by omega),
          gaussianAt_eq_zero_of_gt _ (r - 1) (by omega)]
        simp
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, r = (k : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
        subst hk
        unfold OMA.S_arxiv_2402_15886.gaussianAt
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [show ((k : ℤ) + 1).toNat = k + 1 by omega,
          show ((k : ℤ) + 1 - 1).toNat = k by omega,
          show ((n + 1 : ℤ) - ((k : ℤ) + 1)).toNat = n - k by omega]
        rfl

lemma gauss_eq : ∀ m : ℕ, ∀ r : ℤ, ∀ k : ℕ,
    (OMA.S_arxiv_2402_15886.gaussianAt m r).coeff k = (G m r).coeff ((k:ℤ)) := by
  intro m
  induction m with
  | zero =>
      intro r k
      rcases eq_or_ne r 0 with h0 | h0
      · rw [h0, gaussianAt_zero 0, G_zero 0, Polynomial.coeff_one, lau_one_coeff]
        simp
      · have hp : OMA.S_arxiv_2402_15886.gaussianAt 0 r = 0 := by
          by_cases hr : r < 0
          · exact gaussianAt_eq_zero_of_lt 0 r hr
          · unfold OMA.S_arxiv_2402_15886.gaussianAt
            rw [if_neg hr]
            exact gaussian_eq_zero_of_gt 0 r.toNat (by omega)
        rw [hp, G_zero_of_ne r h0]
        simp
  | succ n ih =>
      intro r k
      by_cases hr : r < 0
      · rw [gaussianAt_eq_zero_of_lt (n+1) r hr, G_of_neg (n+1) r (by omega)]
        simp
      · by_cases hgt : ((n+1:ℕ) : ℤ) < r
        · rw [gaussianAt_eq_zero_of_gt (n+1) r (by omega), G_of_gt (n+1) r (by omega)]
          simp
        · have hnn : (0:ℤ) ≤ (((n:ℕ):ℤ) + 1 - r) := by omega
          have htn : ((((n:ℕ):ℤ) + 1 - r).toNat : ℤ) = ((n:ℕ):ℤ) + 1 - r :=
            Int.toNat_of_nonneg hnn
          rw [gaussianAt_pascal_left n r, G_succ' n r, lau_coeff_add, Polynomial.coeff_add,
            Polynomial.coeff_X_pow_mul', coeff_T_mul]
          rcases (show ((((n:ℕ):ℤ) + 1 - r).toNat ≤ k) ∨ (k < ((((n:ℕ):ℤ) + 1 - r).toNat))
            from by omega) with hc | hc
          · have h1 : (((k - (((n:ℕ):ℤ) + 1 - r).toNat : ℕ) : ℤ))
              = ((k:ℤ) - (((n:ℕ):ℤ) + 1 - r)) := by rw [Nat.cast_sub hc, htn]
            rw [if_pos hc, ih r k, ih (r-1) (k - (((n:ℕ):ℤ) + 1 - r).toNat), h1]
          · rw [if_neg (by omega : ¬((((n:ℕ):ℤ) + 1 - r).toNat ≤ k)),
              G_coeff_neg n (r-1) ((k:ℤ) - (((n:ℕ):ℤ) + 1 - r)) (by rw [← htn]; omega),
              ih r k]

lemma term_coeff (m : ℕ) (r r' e e' : ℤ) (he : 0 ≤ e) (he' : 0 ≤ e') (k : ℕ) :
    (((Polynomial.X ^ (e.toNat) * OMA.S_arxiv_2402_15886.gaussianAt m r)
      - (Polynomial.X ^ (e'.toNat) * OMA.S_arxiv_2402_15886.gaussianAt m r') : Polynomial ℤ).coeff k)
      = ((T e * G m r) - (T e' * G m r') : ℤ[T;T⁻¹]).coeff ((k:ℤ)) := by
  have htn : ((e.toNat : ℤ)) = e := Int.toNat_of_nonneg he
  have htn' : ((e'.toNat : ℤ)) = e' := Int.toNat_of_nonneg he'
  rw [Polynomial.coeff_sub, lau_coeff_sub, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_X_pow_mul', coeff_T_mul, coeff_T_mul]
  by_cases hck : e.toNat ≤ k
  · have h1 : (((k - e.toNat : ℕ) : ℤ)) = ((k:ℤ) - e) := by rw [Nat.cast_sub hck, htn]
    by_cases hck2 : e'.toNat ≤ k
    · have h2 : (((k - e'.toNat : ℕ) : ℤ)) = ((k:ℤ) - e') := by rw [Nat.cast_sub hck2, htn']
      rw [if_pos hck, if_pos hck2, gauss_eq m r _, h1, gauss_eq m r' _, h2]
    · rw [if_pos hck, if_neg hck2, gauss_eq m r _, h1,
        G_coeff_neg m r' ((k:ℤ) - e') (by rw [← htn']; omega), sub_zero]
  · by_cases hck2 : e'.toNat ≤ k
    · have h2 : (((k - e'.toNat : ℕ) : ℤ)) = ((k:ℤ) - e') := by rw [Nat.cast_sub hck2, htn']
      rw [if_neg hck, if_pos hck2, gauss_eq m r' _, h2,
        G_coeff_neg m r ((k:ℤ) - e) (by rw [← htn]; omega)]
    · rw [if_neg hck, if_neg hck2,
        G_coeff_neg m r ((k:ℤ) - e) (by rw [← htn]; omega),
        G_coeff_neg m r' ((k:ℤ) - e') (by rw [← htn']; omega)]

lemma borweinSum_coeff_eq (a b i N M : ℕ) (hi1 : 0 < i) (hi2 : i < 3)
    (hs : ((a:ℤ) + (b:ℤ) = 1 ∨ (a:ℤ) + (b:ℤ) = 2)) (d : ℕ) :
    (OMA.S_arxiv_2402_15886.borweinSum 3 i N M (3*a) (3*b) (a*i) (b*i)).coeff d
      = (Dsum (a:ℤ) (b:ℤ) (i:ℤ) (N+M) M ((((N+M:ℕ):ℤ) + 1))).coeff ((d:ℤ)) := by
  have hB : ((((N+M:ℕ):ℤ) + 1) : ℤ) = ((N:ℤ) + (M:ℤ) + 1) := by push_cast; omega
  have hik : ((1:ℤ) ≤ ((i:ℤ))) ∧ (((i:ℤ)) ≤ 2) := ⟨by omega, by omega⟩
  have hp1 : ((1:ℤ) ≤ ((a:ℤ)) + ((b:ℤ))) := by rcases hs with h | h <;> omega
  have hexp1 : ∀ j : ℤ,
      (j:ℤ) * ((((3*a:ℕ):ℤ) + ((3*b:ℕ):ℤ)) * j + ((3*b:ℕ):ℤ) - (((a*i:ℕ):ℤ) + ((b*i:ℕ):ℤ)))
        = e1 (a:ℤ) (b:ℤ) (i:ℤ) j := by
    intro j; push_cast; simp only [e1]; ring
  have hexp2 : ∀ j : ℤ,
      ((((3*a:ℕ):ℤ) + ((3*b:ℕ):ℤ)) * j ^ 2)
        + (((3*b:ℕ):ℤ) + (((a*i:ℕ):ℤ) + ((b*i:ℕ):ℤ))) * j + ((b*i:ℕ):ℤ)
        = e2 (a:ℤ) (b:ℤ) (i:ℤ) j := by
    intro j; push_cast; simp only [e2]; ring
  have hepos : ∀ j : ℤ, 0 ≤ e1 ((a:ℤ)) ((b:ℤ)) ((i:ℤ)) j ∧ 0 ≤ e2 ((a:ℤ)) ((b:ℤ)) ((i:ℤ)) j :=
    fun j => ⟨e1_pos ((a:ℤ)) ((b:ℤ)) ((i:ℤ)) j (by omega) (by omega) hp1 hik,
      e2_pos ((a:ℤ)) ((b:ℤ)) ((i:ℤ)) j (by omega) (by omega) hp1 hik⟩
  simp only [Dsum, hB, lau_sum_coeff, lau_coeff_sub]
  simp only [OMA.S_arxiv_2402_15886.borweinSum, Polynomial.finsetSum_coeff,
    Polynomial.coeff_sub,
    show (((M:ℕ) + (N:ℕ)) = N + M) from Nat.add_comm M N]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hexp1 j, hexp2 j]
  exact term_coeff (N+M) ((M:ℤ) - 3 * j) ((M:ℤ) - 3 * j - (i:ℤ))
    (e1 ((a:ℤ)) ((b:ℤ)) ((i:ℤ)) j) (e2 ((a:ℤ)) ((b:ℤ)) ((i:ℤ)) j)
    (hepos j).1 (hepos j).2 d

/-- `cloVal` always takes one of the values 0, `T c` or 1, so every coefficient is
nonnegative. -/
lemma cloVal_coeff_nonneg (a b i M W : ℤ) (d : ℤ) : 0 ≤ (cloVal a b i M W).coeff d := by
  unfold cloVal
  split
  all_goals (try split)
  all_goals simp only [coeff_T_eq, lau_one_coeff, lau_zero_coeff]
  all_goals (try split_ifs)
  all_goals omega

end OMA2402

open OMA2402 in
theorem OMA.solution : OMA.R_arxiv_2402_15886_R1.H1 := by
  intro i N M alphaK betaK alphaI betaI hi0 hiK hN hM hA hB hs3 hs6
  show ((betaK:ℤ) ≤ ((3:ℤ) * ((N:ℤ) - (M:ℤ) + (i:ℤ)))) →
    (((3:ℤ) * ((N:ℤ) - (M:ℤ) + (i:ℤ))) + (alphaK:ℤ)) ≤ (9:ℤ) →
    ∀ d : ℕ, 0 ≤ (OMA.S_arxiv_2402_15886.borweinSum 3 i N M alphaK betaK alphaI betaI).coeff d
  intro gapL gapH d
  have hI12 : i = 1 ∨ i = 2 := by omega
  obtain ⟨a, ha⟩ : ∃ u : ℕ, alphaK = 3 * u := by
    rcases hI12 with hI | hI
    · subst hI
      exact ⟨alphaI, by omega⟩
    · subst hI
      have hd : (3:ℕ) ∣ alphaK * 2 := ⟨alphaI, by omega⟩
      have hco : Nat.Coprime (3:ℕ) 2 := by decide
      have hd3 : (3:ℕ) ∣ alphaK := (Nat.Coprime.dvd_mul_right hco).mp hd
      obtain ⟨u, hu⟩ := hd3
      exact ⟨u, hu⟩
  obtain ⟨b, hb⟩ : ∃ u : ℕ, betaK = 3 * u := by
    rcases hI12 with hI | hI
    · subst hI
      exact ⟨betaI, by omega⟩
    · subst hI
      have hd : (3:ℕ) ∣ betaK * 2 := ⟨betaI, by omega⟩
      have hco : Nat.Coprime (3:ℕ) 2 := by decide
      have hd3 : (3:ℕ) ∣ betaK := (Nat.Coprime.dvd_mul_right hco).mp hd
      obtain ⟨u, hu⟩ := hd3
      exact ⟨u, hu⟩
  have hAI : alphaI = a * i := by
    have h2 : alphaI * 3 = (a * i) * 3 := by rw [hA, ha]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) h2
  have hBI : betaI = b * i := by
    have h2 : betaI * 3 = (b * i) * 3 := by rw [hB, hb]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) h2
  have hs : ((a:ℤ) + (b:ℤ) = 1 ∨ (a:ℤ) + (b:ℤ) = 2) := by
    have hkk : (alphaK + betaK : ℕ) = 3 * (a + b) := by rw [ha, hb]; ring
    omega
  have hWl : ((b:ℤ)) ≤ ((N:ℤ) - (M:ℤ) + (i:ℤ)) := by omega
  have hWu : ((N:ℤ) - (M:ℤ) + (i:ℤ)) ≤ 3 - ((a:ℤ)) := by omega
  have hw : (((N+M:ℕ) : ℤ) - ((M:ℕ) : ℤ) - ((M:ℕ) : ℤ) + ((i:ℕ) : ℤ)) = (((N : ℤ) - (M : ℤ) + ((i:ℕ) : ℤ))) := by
    push_cast; omega
  have hmono := borwein_mono (N + M) (a:ℤ) (b:ℤ) (i:ℤ)
    (by omega) (by omega) hs (by omega) (by omega)
    M (((N+M:ℕ):ℤ) + 1) (by omega) (by omega)
    (by omega) (by omega)
  have hmono' : Dsum (a:ℤ) (b:ℤ) (i:ℤ) (N+M) M (((N+M:ℕ):ℤ) + 1)
      = cloVal (a:ℤ) (b:ℤ) (i:ℤ) ((M:ℤ)) ((N:ℤ) - (M:ℤ) + (i:ℤ)) := by
    rw [hmono, hw]
  have hcoeff : (OMA.S_arxiv_2402_15886.borweinSum 3 i N M alphaK betaK alphaI betaI).coeff d
      = (Dsum (a:ℤ) (b:ℤ) (i:ℤ) (N+M) M (((N+M:ℕ):ℤ) + 1)).coeff ((d:ℤ)) := by
    rw [ha, hb]
    simp only [hAI, hBI]
    exact borweinSum_coeff_eq a b i N M (by omega) (by omega) hs d
  rw [hcoeff, hmono']
  exact cloVal_coeff_nonneg ((a:ℤ)) ((b:ℤ)) ((i:ℤ)) ((M:ℤ)) ((N:ℤ) - (M:ℤ) + (i:ℤ)) (d:ℤ)
