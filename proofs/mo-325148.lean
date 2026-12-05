import OMAStatements.S_mo_325148
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace Mo325148Aux

open Finset Polynomial

noncomputable def H (k : ℕ) : ℚ :=
  ∑ t ∈ Icc 1 k, (1 : ℚ) / (t : ℚ)

def a (n j : ℕ) : ℚ :=
  (-1 : ℚ) ^ j * (n.choose j : ℚ) * ((n + j).choose n : ℚ)

def b (n j : ℕ) : ℚ :=
  (-1 : ℚ) ^ j * (n.choose j : ℚ)

noncomputable def linProd (S : Finset ℕ) (f : ℕ → ℚ) : Polynomial ℚ :=
  ∏ t ∈ S, (X - C (f t))

lemma linProd_eval (S : Finset ℕ) (f : ℕ → ℚ) (x : ℚ) :
    (linProd S f).eval x = ∏ t ∈ S, (x - f t) := by
  simp [linProd, Polynomial.eval_prod]

lemma linProd_eval_ne_zero {S : Finset ℕ} {f : ℕ → ℚ} {x : ℚ}
    (hx : ∀ t ∈ S, x ≠ f t) : (linProd S f).eval x ≠ 0 := by
  rw [linProd_eval, Finset.prod_ne_zero_iff]
  intro t ht
  exact sub_ne_zero.mpr (hx t ht)

lemma linProd_natDegree_le (S : Finset ℕ) (f : ℕ → ℚ) :
    (linProd S f).natDegree ≤ S.card := by
  unfold linProd
  calc
    (∏ t ∈ S, (X - C (f t))).natDegree
        ≤ ∑ t ∈ S, (X - C (f t)).natDegree := Polynomial.natDegree_prod_le S _
    _ ≤ ∑ _t ∈ S, 1 := by
        apply Finset.sum_le_sum
        intro t _
        exact (Polynomial.natDegree_X_sub_C (f t)).le
    _ = S.card := by simp

lemma linProd_deriv_eval (S : Finset ℕ) (f : ℕ → ℚ) (x : ℚ)
    (hx : ∀ t ∈ S, x ≠ f t) :
    (Polynomial.derivative (linProd S f)).eval x =
      (linProd S f).eval x * ∑ t ∈ S, 1 / (x - f t) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [linProd]
  | @insert u S hu ih =>
    have hS : ∀ t ∈ S, x ≠ f t := fun t ht => hx t (mem_insert_of_mem ht)
    have hu_ne : x - f u ≠ 0 := sub_ne_zero.mpr (hx u (mem_insert_self u S))
    have hprod : linProd (insert u S) f = (X - C (f u)) * linProd S f := by
      simp [linProd, Finset.prod_insert hu]
    rw [hprod, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Finset.sum_insert hu, ih hS]
    field_simp [hu_ne]

noncomputable def lagrangeDenom (n s : ℕ) : Polynomial ℚ :=
  linProd ((range (n + 1)).erase s) (Nat.cast)

lemma lagrangeDenom_natDegree_le (n s : ℕ) (hs : s ∈ range (n + 1)) :
    (lagrangeDenom n s).natDegree ≤ n := by
  have hcard : ((range (n + 1)).erase s).card = n := by
    rw [Finset.card_erase_of_mem hs, Finset.card_range]
    omega
  simpa [lagrangeDenom, hcard] using linProd_natDegree_le ((range (n + 1)).erase s) Nat.cast

lemma lagrangeDenom_eval_self_ne_zero (n s : ℕ) :
    (lagrangeDenom n s).eval (s : ℚ) ≠ 0 := by
  apply linProd_eval_ne_zero
  intro t ht
  have hts : t ≠ s := (Finset.mem_erase.mp ht).1
  exact_mod_cast hts.symm

lemma lagrangeDenom_eval_of_ne {n s k : ℕ} (hk : k ∈ range (n + 1)) (hks : k ≠ s) :
    (lagrangeDenom n s).eval (k : ℚ) = 0 := by
  rw [lagrangeDenom, linProd_eval]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hks, hk⟩)
  simp

lemma lagrangeDenom_deriv_eval_of_ne {n s j : ℕ}
    (hs : s ∈ range (n + 1)) (hj : j ∈ range (n + 1)) (hsj : s ≠ j) :
    (Polynomial.derivative (lagrangeDenom n s)).eval (j : ℚ) =
      (lagrangeDenom n j).eval (j : ℚ) / ((j : ℚ) - s) := by
  have hj_mem : j ∈ (range (n + 1)).erase s := Finset.mem_erase.mpr ⟨hsj.symm, hj⟩
  have hsplit : lagrangeDenom n s =
      (X - C (j : ℚ)) * linProd (((range (n + 1)).erase s).erase j) Nat.cast := by
    unfold lagrangeDenom linProd
    exact (Finset.mul_prod_erase ((range (n + 1)).erase s) (fun t => X - C (t : ℚ)) hj_mem).symm
  rw [hsplit, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero, linProd_eval]
  have hcomm : ((range (n + 1)).erase s).erase j = ((range (n + 1)).erase j).erase s :=
    Finset.erase_right_comm
  rw [hcomm]
  have hs_mem : s ∈ (range (n + 1)).erase j := Finset.mem_erase.mpr ⟨hsj, hs⟩
  have hmul : ((j : ℚ) - s) * ∏ t ∈ ((range (n + 1)).erase j).erase s, ((j : ℚ) - t) =
      (lagrangeDenom n j).eval (j : ℚ) := by
    rw [lagrangeDenom, linProd_eval]
    exact Finset.mul_prod_erase ((range (n + 1)).erase j) (fun t => (j : ℚ) - t) hs_mem
  have hjs : (j : ℚ) - s ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hsj.symm)
  rw [← hmul]
  field_simp [hjs]

lemma lagrange_identity (n : ℕ) (P : Polynomial ℚ) (hdeg : P.natDegree ≤ n) :
    P = ∑ s ∈ range (n + 1),
      C (P.eval (s : ℚ) / (lagrangeDenom n s).eval (s : ℚ)) * lagrangeDenom n s := by
  set Q : Polynomial ℚ :=
    ∑ s ∈ range (n + 1),
      C (P.eval (s : ℚ) / (lagrangeDenom n s).eval (s : ℚ)) * lagrangeDenom n s
  have hQdeg : Q.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro s hs
    calc
      (C (P.eval (s : ℚ) / (lagrangeDenom n s).eval (s : ℚ)) * lagrangeDenom n s).natDegree
          ≤ (C (P.eval (s : ℚ) / (lagrangeDenom n s).eval (s : ℚ))).natDegree +
              (lagrangeDenom n s).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + n := by
          rw [Polynomial.natDegree_C]
          exact Nat.add_le_add_left (lagrangeDenom_natDegree_le n s hs) 0
      _ = n := zero_add n
  have hdiffdeg : (P - Q).natDegree ≤ n :=
    (Polynomial.natDegree_sub_le P Q).trans (max_le hdeg hQdeg)
  set pts : Finset ℚ := (range (n + 1)).image (Nat.cast : ℕ → ℚ)
  have hcard : (P - Q).natDegree < pts.card := by
    have hinj : Function.Injective (Nat.cast : ℕ → ℚ) := Nat.cast_injective
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    omega
  have heval : ∀ x ∈ pts, (P - Q).eval x = 0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Polynomial.eval_sub, sub_eq_zero]
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single k]
    · have hne : (lagrangeDenom n k).eval (k : ℚ) ≠ 0 := lagrangeDenom_eval_self_ne_zero n k
      field_simp [hne]
    · intro s hs hsk
      rw [lagrangeDenom_eval_of_ne hk hsk.symm, mul_zero]
    · intro hnk
      exact False.elim (hnk hk)
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P - Q) pts heval hcard)

lemma lagrange_deriv_formula (n : ℕ) (P : Polynomial ℚ) (hdeg : P.natDegree ≤ n)
    {j : ℕ} (hj : j ∈ range (n + 1)) :
    ∑ s ∈ (range (n + 1)).erase j,
        (P.eval (s : ℚ) / (lagrangeDenom n s).eval (s : ℚ)) / ((j : ℚ) - s) =
      (Polynomial.derivative P).eval (j : ℚ) / (lagrangeDenom n j).eval (j : ℚ) +
        (P.eval (j : ℚ) / (lagrangeDenom n j).eval (j : ℚ)) *
          ∑ t ∈ (range (n + 1)).erase j, 1 / ((t : ℚ) - j) := by
  have hP := lagrange_identity n P hdeg
  have hderiv : (Polynomial.derivative P).eval (j : ℚ) =
      ∑ s ∈ range (n + 1),
        (P.eval (s : ℚ) / (lagrangeDenom n s).eval (s : ℚ)) *
          (Polynomial.derivative (lagrangeDenom n s)).eval (j : ℚ) := by
    conv_lhs => rw [hP]
    simp only [Polynomial.derivative_sum, Polynomial.derivative_C_mul,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [← Finset.add_sum_erase (range (n + 1)) _ hj] at hderiv
  have hself : (Polynomial.derivative (lagrangeDenom n j)).eval (j : ℚ) =
      (lagrangeDenom n j).eval (j : ℚ) *
        ∑ t ∈ (range (n + 1)).erase j, 1 / ((j : ℚ) - t) := by
    unfold lagrangeDenom
    apply linProd_deriv_eval
    intro t ht
    exact_mod_cast (Finset.mem_erase.mp ht).1.symm
  have hother : ∑ s ∈ (range (n + 1)).erase j,
      (P.eval (s : ℚ) / (lagrangeDenom n s).eval (s : ℚ)) *
        (Polynomial.derivative (lagrangeDenom n s)).eval (j : ℚ) =
      (lagrangeDenom n j).eval (j : ℚ) *
        ∑ s ∈ (range (n + 1)).erase j,
          (P.eval (s : ℚ) / (lagrangeDenom n s).eval (s : ℚ)) / ((j : ℚ) - s) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hs_mem : s ∈ range (n + 1) := (Finset.mem_erase.mp hs).2
    have hsj : s ≠ j := (Finset.mem_erase.mp hs).1
    rw [lagrangeDenom_deriv_eval_of_ne hs_mem hj hsj]
    ring
  rw [hself, hother] at hderiv
  have hDj : (lagrangeDenom n j).eval (j : ℚ) ≠ 0 := lagrangeDenom_eval_self_ne_zero n j
  have hflip : ∑ t ∈ (range (n + 1)).erase j, 1 / ((t : ℚ) - j) =
      -∑ t ∈ (range (n + 1)).erase j, 1 / ((j : ℚ) - t) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [← div_neg, neg_sub]
  have hcancel : (P.eval (j : ℚ) / (lagrangeDenom n j).eval (j : ℚ)) *
      ((lagrangeDenom n j).eval (j : ℚ) *
        ∑ t ∈ (range (n + 1)).erase j, 1 / ((j : ℚ) - t)) =
      P.eval (j : ℚ) * ∑ t ∈ (range (n + 1)).erase j, 1 / ((j : ℚ) - t) := by
    field_simp [hDj]
  rw [hcancel] at hderiv
  rw [hflip]
  apply mul_left_cancel₀ hDj
  have hterm : (lagrangeDenom n j).eval (j : ℚ) *
      ((P.eval (j : ℚ) / (lagrangeDenom n j).eval (j : ℚ)) *
        -∑ t ∈ (range (n + 1)).erase j, 1 / ((j : ℚ) - t)) =
      -(P.eval (j : ℚ) * ∑ t ∈ (range (n + 1)).erase j, 1 / ((j : ℚ) - t)) := by
    field_simp [hDj]
  rw [mul_add, mul_div_cancel₀ _ hDj, hterm]
  linarith

lemma prod_range_sub (s : ℕ) :
    ∏ t ∈ range s, ((s : ℚ) - t) = (s.factorial : ℚ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, add_sub_add_right_eq_sub,
      Nat.factorial_succ, Nat.cast_mul]
    rw [ih, mul_comm]

lemma prod_Icc_sub (s n : ℕ) (hsn : s ≤ n) :
    ∏ t ∈ Icc (s + 1) n, ((s : ℚ) - t) =
      (-1 : ℚ) ^ (n - s) * ((n - s).factorial : ℚ) := by
  induction n, hsn using Nat.le_induction with
  | base =>
    simp
  | succ m hsm ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    rw [ih]
    have hsub : m + 1 - s = (m - s) + 1 := by omega
    rw [hsub, Nat.factorial_succ, pow_succ]
    have hcast : ((s : ℚ) - ((m + 1 : ℕ) : ℚ)) = -(((m - s + 1 : ℕ) : ℚ)) := by
      have hm1 : ((m + 1 : ℕ) : ℚ) = (s : ℚ) + ((m - s + 1 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : m + 1 = s + (m - s + 1))
      linarith
    rw [hcast]
    push_cast
    ring

lemma lagrangeDenom_eval_exact {n s : ℕ} (hs : s ∈ range (n + 1)) :
    (lagrangeDenom n s).eval (s : ℚ) =
      (-1 : ℚ) ^ (n - s) * (s.factorial : ℚ) * ((n - s).factorial : ℚ) := by
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hsplit : (range (n + 1)).erase s = range s ∪ Icc (s + 1) n := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (range s) (Icc (s + 1) n) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_range] at ht1
    simp only [Finset.mem_Icc] at ht2
    omega
  rw [lagrangeDenom, linProd_eval, hsplit, Finset.prod_union hdisj,
    prod_range_sub s, prod_Icc_sub s n hsn]
  ring

lemma b_eq_eval_div {n s : ℕ} (hs : s ∈ range (n + 1)) :
    (-1 : ℚ) ^ n * b n s =
      (C (n.factorial : ℚ)).eval (s : ℚ) / (lagrangeDenom n s).eval (s : ℚ) := by
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hne : (lagrangeDenom n s).eval (s : ℚ) ≠ 0 := lagrangeDenom_eval_self_ne_zero n s
  rw [eq_div_iff hne, Polynomial.eval_C, lagrangeDenom_eval_exact hs, b]
  have hfact : n.choose s * s.factorial * (n - s).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hsn
  have hcast : (n.choose s : ℚ) * (s.factorial : ℚ) * ((n - s).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast hfact
  have hsign : (-1 : ℚ) ^ n * (-1 : ℚ) ^ s * (-1 : ℚ) ^ (n - s) = 1 := by
    rw [← pow_add, ← pow_add]
    have h2n : n + s + (n - s) = 2 * n := by omega
    rw [h2n, pow_mul]
    norm_num
  calc
    (-1 : ℚ) ^ n * ((-1 : ℚ) ^ s * (n.choose s : ℚ)) *
        ((-1 : ℚ) ^ (n - s) * (s.factorial : ℚ) * ((n - s).factorial : ℚ))
        = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ s * (-1 : ℚ) ^ (n - s)) *
            ((n.choose s : ℚ) * (s.factorial : ℚ) * ((n - s).factorial : ℚ)) := by ring
    _ = 1 * (n.factorial : ℚ) := by rw [hsign, hcast]
    _ = (n.factorial : ℚ) := one_mul _

lemma identity_b (n : ℕ) {j : ℕ} (hj : j ∈ range (n + 1)) :
    ∑ s ∈ (range (n + 1)).erase j, b n s / ((j : ℚ) - s) =
      b n j * ∑ t ∈ (range (n + 1)).erase j, 1 / ((t : ℚ) - j) := by
  have h := lagrange_deriv_formula n (C (n.factorial : ℚ)) (by simp) hj
  simp only [Polynomial.derivative_C, Polynomial.eval_zero, zero_div, zero_add] at h
  have hlhs : ∑ s ∈ (range (n + 1)).erase j,
      ((C (n.factorial : ℚ)).eval (s : ℚ) / (lagrangeDenom n s).eval (s : ℚ)) / ((j : ℚ) - s) =
      (-1 : ℚ) ^ n * ∑ s ∈ (range (n + 1)).erase j, b n s / ((j : ℚ) - s) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [← b_eq_eval_div (Finset.mem_erase.mp hs).2]
    ring
  rw [hlhs, ← b_eq_eval_div hj] at h
  have hpow : (-1 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hpow
  simpa [mul_assoc] using h

noncomputable def P2 (n : ℕ) : Polynomial ℚ :=
  linProd (Icc 1 n) (fun t => -(t : ℚ))

lemma P2_natDegree_le (n : ℕ) : (P2 n).natDegree ≤ n := by
  have hcard : (Icc 1 n).card = n := by simp
  simpa [P2, hcard] using linProd_natDegree_le (Icc 1 n) (fun t => -(t : ℚ))

lemma P2_eval (n s : ℕ) :
    (P2 n).eval (s : ℚ) = ((n + s).choose n : ℚ) * (n.factorial : ℚ) := by
  rw [P2, linProd_eval]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    simp only [sub_neg_eq_add]
    have h1 : (n + 1 + s).choose (n + 1) * (n + 1).factorial * s.factorial =
        (n + 1 + s).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : n + 1 ≤ n + 1 + s)
      have hsub : n + 1 + s - (n + 1) = s := by omega
      rwa [hsub] at h
    have h2 : (n + s).choose n * n.factorial * s.factorial = (n + s).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ n + s)
      have hsub : n + s - n = s := by omega
      rwa [hsub] at h
    have hnat : ((n + 1 + s).choose (n + 1) * (n + 1).factorial) * s.factorial =
        ((s + (n + 1)) * ((n + s).choose n * n.factorial)) * s.factorial := by
      rw [h1, mul_assoc (s + (n + 1)), h2]
      have heq : n + 1 + s = (n + s) + 1 := by omega
      rw [heq, Nat.factorial_succ]
      ring
    have hs_ne : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hq : (((n + 1 + s).choose (n + 1) : ℚ) * ((n + 1).factorial : ℚ)) * (s.factorial : ℚ) =
        (((s : ℚ) + ((n + 1 : ℕ) : ℚ)) * (((n + s).choose n : ℚ) * (n.factorial : ℚ))) * (s.factorial : ℚ) := by
      exact_mod_cast hnat
    have hq2 := mul_right_cancel₀ hs_ne hq
    rw [hq2]
    push_cast
    ring

lemma a_eq_eval_div {n s : ℕ} (hs : s ∈ range (n + 1)) :
    (-1 : ℚ) ^ n * a n s =
      (P2 n).eval (s : ℚ) / (lagrangeDenom n s).eval (s : ℚ) := by
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hne : (lagrangeDenom n s).eval (s : ℚ) ≠ 0 := lagrangeDenom_eval_self_ne_zero n s
  rw [eq_div_iff hne, P2_eval, lagrangeDenom_eval_exact hs, a]
  have hfact : n.choose s * s.factorial * (n - s).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hsn
  have hcast : (n.choose s : ℚ) * (s.factorial : ℚ) * ((n - s).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast hfact
  have hsign : (-1 : ℚ) ^ n * (-1 : ℚ) ^ s * (-1 : ℚ) ^ (n - s) = 1 := by
    rw [← pow_add, ← pow_add]
    have h2n : n + s + (n - s) = 2 * n := by omega
    rw [h2n, pow_mul]
    norm_num
  calc
    (-1 : ℚ) ^ n * ((-1 : ℚ) ^ s * (n.choose s : ℚ) * ((n + s).choose n : ℚ)) *
        ((-1 : ℚ) ^ (n - s) * (s.factorial : ℚ) * ((n - s).factorial : ℚ))
        = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ s * (-1 : ℚ) ^ (n - s)) *
            ((n.choose s : ℚ) * (s.factorial : ℚ) * ((n - s).factorial : ℚ)) *
            ((n + s).choose n : ℚ) := by ring
    _ = 1 * (n.factorial : ℚ) * ((n + s).choose n : ℚ) := by rw [hsign, hcast]
    _ = ((n + s).choose n : ℚ) * (n.factorial : ℚ) := by ring

lemma identity_a (n : ℕ) {j : ℕ} (hj : j ∈ range (n + 1)) :
    ∑ s ∈ (range (n + 1)).erase j, a n s / ((j : ℚ) - s) =
      a n j * ((∑ t ∈ Icc 1 n, 1 / ((j : ℚ) + t)) +
        ∑ t ∈ (range (n + 1)).erase j, 1 / ((t : ℚ) - j)) := by
  have h := lagrange_deriv_formula n (P2 n) (P2_natDegree_le n) hj
  have hderiv : (Polynomial.derivative (P2 n)).eval (j : ℚ) =
      (P2 n).eval (j : ℚ) * ∑ t ∈ Icc 1 n, 1 / ((j : ℚ) + t) := by
    unfold P2
    have hne : ∀ t ∈ Icc 1 n, (j : ℚ) ≠ -(t : ℚ) := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      intro heq
      have hnonneg : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
      have hneg : -(t : ℚ) < 0 := by
        have htpos : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr (by omega)
        linarith
      linarith
    rw [linProd_deriv_eval (Icc 1 n) (fun t => -(t : ℚ)) (j : ℚ) hne]
    simp only [sub_neg_eq_add]
  rw [hderiv, mul_div_right_comm] at h
  have hlhs : ∑ s ∈ (range (n + 1)).erase j,
      ((P2 n).eval (s : ℚ) / (lagrangeDenom n s).eval (s : ℚ)) / ((j : ℚ) - s) =
      (-1 : ℚ) ^ n * ∑ s ∈ (range (n + 1)).erase j, a n s / ((j : ℚ) - s) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [← a_eq_eval_div (Finset.mem_erase.mp hs).2]
    ring
  rw [hlhs, ← a_eq_eval_div hj] at h
  have hpow : (-1 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hpow
  rw [← mul_add] at h
  simpa [mul_assoc] using h

lemma sum_Icc_H_diff {s r : ℕ} (hsr : s ≤ r) :
    ∑ t ∈ Icc (s + 1) r, (1 : ℚ) / (t : ℚ) = H r - H s := by
  have hsplit : Icc 1 r = Icc 1 s ∪ Icc (s + 1) r := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Icc 1 s) (Icc (s + 1) r) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_Icc] at ht1 ht2
    omega
  unfold H
  rw [hsplit, Finset.sum_union hdisj]
  ring

lemma left_eq_target (n : ℕ) :
    OMA.S_mo_325148.left n =
      ∑ j ∈ range (n + 1), H j *
        ∑ s ∈ (range (n + 1)).erase j, (a n j * b n s + a n s * b n j) / ((j : ℚ) - s) := by
  unfold OMA.S_mo_325148.left
  have h1 : ∀ s ∈ Icc 1 n,
      ∑ j ∈ Icc (n - s + 1) n,
        ((n.choose j : ℚ) ^ 2 * ((n + j).choose n : ℚ) / ((s : ℚ) - n + j)) *
          ((∑ t ∈ Icc 1 n, 1 / ((j : ℚ) + t)) +
            2 * ∑ t ∈ (range (n + 1)).erase j, 1 / ((t : ℚ) - j)) =
      ∑ j ∈ Icc 1 n,
        if n - s + 1 ≤ j then
          ((n.choose j : ℚ) ^ 2 * ((n + j).choose n : ℚ) / ((s : ℚ) - n + j)) *
            ((∑ t ∈ Icc 1 n, 1 / ((j : ℚ) + t)) +
              2 * ∑ t ∈ (range (n + 1)).erase j, 1 / ((t : ℚ) - j))
        else 0 := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsn : s ≤ n := (Finset.mem_Icc.mp hs).2
    have hsub : Icc (n - s + 1) n = (Icc 1 n).filter (fun j => n - s + 1 ≤ j) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [hsub, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ j ∈ Icc 1 n,
      ∑ s ∈ Icc 1 n,
        (if n - s + 1 ≤ j then
          ((n.choose j : ℚ) ^ 2 * ((n + j).choose n : ℚ) / ((s : ℚ) - n + j)) *
            ((∑ t ∈ Icc 1 n, 1 / ((j : ℚ) + t)) +
              2 * ∑ t ∈ (range (n + 1)).erase j, 1 / ((t : ℚ) - j))
        else 0) =
      H j * ((n.choose j : ℚ) ^ 2 * ((n + j).choose n : ℚ) *
        ((∑ t ∈ Icc 1 n, 1 / ((j : ℚ) + t)) +
          2 * ∑ t ∈ (range (n + 1)).erase j, 1 / ((t : ℚ) - j))) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hcond : ∑ s ∈ Icc 1 n,
        (if n - s + 1 ≤ j then
          ((n.choose j : ℚ) ^ 2 * ((n + j).choose n : ℚ) / ((s : ℚ) - n + j)) *
            ((∑ t ∈ Icc 1 n, 1 / ((j : ℚ) + t)) +
              2 * ∑ t ∈ (range (n + 1)).erase j, 1 / ((t : ℚ) - j))
        else 0) =
        ∑ s ∈ Icc (n - j + 1) n,
          (1 / ((s : ℚ) - n + j)) *
            ((n.choose j : ℚ) ^ 2 * ((n + j).choose n : ℚ) *
              ((∑ t ∈ Icc 1 n, 1 / ((j : ℚ) + t)) +
                2 * ∑ t ∈ (range (n + 1)).erase j, 1 / ((t : ℚ) - j))) := by
      have hfil : Icc (n - j + 1) n = (Icc 1 n).filter (fun s => n - s + 1 ≤ j) := by
        ext s
        simp only [Finset.mem_Icc, Finset.mem_filter]
        omega
      rw [hfil, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs
      · ring
      · rfl
    rw [hcond, ← Finset.sum_mul]
    congr 1
    have hshift : ∑ s ∈ Icc (n - j + 1) n, 1 / ((s : ℚ) - n + j) = H j := by
      unfold H
      apply Finset.sum_nbij' (fun s => s - (n - j)) (fun k => k + (n - j))
      · intro s hs
        simp only [Finset.mem_Icc] at hs ⊢
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro s hs
        simp only [Finset.mem_Icc] at hs
        omega
      · intro k _
        omega
      · intro s hs
        simp only [Finset.mem_Icc] at hs
        have hcast : ((s - (n - j) : ℕ) : ℚ) = (s : ℚ) - n + j := by
          have h1 : s = (s - (n - j)) + (n - j) := by omega
          have h2 : (n : ℚ) = ((n - j : ℕ) : ℚ) + (j : ℚ) := by exact_mod_cast (by omega : n = n - j + j)
          have h3 : (s : ℚ) = ((s - (n - j) : ℕ) : ℚ) + ((n - j : ℕ) : ℚ) := by exact_mod_cast h1
          linarith
        rw [hcast]
    exact hshift
  rw [Finset.sum_congr rfl h2]
  have h3 : ∑ j ∈ Icc 1 n, H j * ((n.choose j : ℚ) ^ 2 * ((n + j).choose n : ℚ) *
      ((∑ t ∈ Icc 1 n, 1 / ((j : ℚ) + t)) +
        2 * ∑ t ∈ (range (n + 1)).erase j, 1 / ((t : ℚ) - j))) =
      ∑ j ∈ range (n + 1), H j * ((n.choose j : ℚ) ^ 2 * ((n + j).choose n : ℚ) *
        ((∑ t ∈ Icc 1 n, 1 / ((j : ℚ) + t)) +
          2 * ∑ t ∈ (range (n + 1)).erase j, 1 / ((t : ℚ) - j))) := by
    have hsplit : range (n + 1) = insert 0 (Icc 1 n) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0 : (0 : ℕ) ∉ Icc 1 n := by simp
    rw [hsplit, Finset.sum_insert h0]
    have hH0 : H 0 = 0 := by simp [H]
    rw [hH0, zero_mul, zero_add]
  rw [h3]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  have hab : a n j * b n j = (n.choose j : ℚ) ^ 2 * ((n + j).choose n : ℚ) := by
    unfold a b
    have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
      rw [← pow_add, ← two_mul]
      simp
    calc
      (-1 : ℚ) ^ j * (n.choose j : ℚ) * ((n + j).choose n : ℚ) * ((-1 : ℚ) ^ j * (n.choose j : ℚ))
          = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j) * (n.choose j : ℚ) ^ 2 * ((n + j).choose n : ℚ) := by ring
      _ = (n.choose j : ℚ) ^ 2 * ((n + j).choose n : ℚ) := by rw [hsq, one_mul]
  have hsum : ∑ s ∈ (range (n + 1)).erase j, (a n j * b n s + a n s * b n j) / ((j : ℚ) - s) =
      a n j * ∑ s ∈ (range (n + 1)).erase j, b n s / ((j : ℚ) - s) +
      b n j * ∑ s ∈ (range (n + 1)).erase j, a n s / ((j : ℚ) - s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [hsum, identity_b n hj, identity_a n hj, ← hab]
  ring

lemma right_eq_target (n : ℕ) :
    OMA.S_mo_325148.right n =
      ∑ r ∈ range (n + 1), H r *
        ∑ s ∈ (range (n + 1)).erase r, (a n r * b n s + a n s * b n r) / ((r : ℚ) - s) := by
  unfold OMA.S_mo_325148.right
  let W : ℕ → ℕ → ℚ := fun r s =>
    (a n r * b n s + a n s * b n r) * (H r - H s) / ((r : ℚ) - s)
  have hW_symm : ∀ r s, W r s = W s r := by
    intro r s
    dsimp [W]
    by_cases hrs : (r : ℚ) = (s : ℚ)
    · simp [hrs]
    · have hrs1 : (r : ℚ) - s ≠ 0 := sub_ne_zero.mpr hrs
      have hrs2 : (s : ℚ) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrs)
      field_simp [hrs1, hrs2]
      ring
  have hrewrite :
      ∑ s ∈ range (n + 1), ∑ r ∈ Icc (s + 1) n,
        ((n.choose r : ℚ) * (n.choose s : ℚ) * (-1 : ℚ) ^ (r + s) / ((r : ℚ) - s)) *
          (((n + r).choose n : ℚ) + ((n + s).choose n : ℚ)) *
          ∑ t ∈ Icc (s + 1) r, 1 / (t : ℚ) =
      ∑ s ∈ range (n + 1), ∑ r ∈ Icc (s + 1) n, W r s := by
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro r hr
    have hsr : s ≤ r := by
      have := (Finset.mem_Icc.mp hr).1
      omega
    rw [sum_Icc_H_diff hsr]
    dsimp [W, a, b]
    rw [pow_add]
    ring
  rw [hrewrite]
  have hdouble :
      2 * (∑ s ∈ range (n + 1), ∑ r ∈ Icc (s + 1) n, W r s) =
      ∑ r ∈ range (n + 1), ∑ s ∈ (range (n + 1)).erase r, W r s := by
    have hupper : ∑ s ∈ range (n + 1), ∑ r ∈ Icc (s + 1) n, W r s =
        ∑ r ∈ range (n + 1), ∑ s ∈ (range (n + 1)).filter (fun s => s < r), W r s := by
      have h1 : ∀ s ∈ range (n + 1),
          ∑ r ∈ Icc (s + 1) n, W r s =
          ∑ r ∈ range (n + 1), if s < r then W r s else 0 := by
        intro s _
        have hsub : Icc (s + 1) n = (range (n + 1)).filter (fun r => s < r) := by
          ext r
          simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
          omega
        rw [hsub, Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_filter]
    have hlower : ∑ s ∈ range (n + 1), ∑ r ∈ Icc (s + 1) n, W r s =
        ∑ r ∈ range (n + 1), ∑ s ∈ (range (n + 1)).filter (fun s => r < s), W r s := by
      have h1 : ∀ s ∈ range (n + 1),
          ∑ r ∈ Icc (s + 1) n, W r s =
          ∑ r ∈ range (n + 1), if s < r then W s r else 0 := by
        intro s _
        have hsub : Icc (s + 1) n = (range (n + 1)).filter (fun r => s < r) := by
          ext r
          simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
          omega
        rw [hsub, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro r _
        split_ifs
        · exact hW_symm r s
        · rfl
      rw [Finset.sum_congr rfl h1]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_filter]
    have hsplit : ∑ r ∈ range (n + 1), ∑ s ∈ (range (n + 1)).erase r, W r s =
        (∑ r ∈ range (n + 1), ∑ s ∈ (range (n + 1)).filter (fun s => s < r), W r s) +
        (∑ r ∈ range (n + 1), ∑ s ∈ (range (n + 1)).filter (fun s => r < s), W r s) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      have hunion : (range (n + 1)).erase r =
          (range (n + 1)).filter (fun s => s < r) ∪ (range (n + 1)).filter (fun s => r < s) := by
        ext s
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        omega
      have hdisj : Disjoint ((range (n + 1)).filter (fun s => s < r))
          ((range (n + 1)).filter (fun s => r < s)) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [Finset.mem_filter] at hs1 hs2
        omega
      rw [hunion, Finset.sum_union hdisj]
    linarith
  have hsplitW :
      ∑ r ∈ range (n + 1), ∑ s ∈ (range (n + 1)).erase r, W r s =
      2 * (∑ r ∈ range (n + 1), H r *
        ∑ s ∈ (range (n + 1)).erase r, (a n r * b n s + a n s * b n r) / ((r : ℚ) - s)) := by
    let F : ℕ → ℕ → ℚ := fun r s =>
      H r * ((a n r * b n s + a n s * b n r) / ((r : ℚ) - s))
    have h1 : ∑ r ∈ range (n + 1), ∑ s ∈ (range (n + 1)).erase r, W r s =
        (∑ r ∈ range (n + 1), ∑ s ∈ (range (n + 1)).erase r, F r s) +
        (∑ r ∈ range (n + 1), ∑ s ∈ (range (n + 1)).erase r, F s r) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have hsr : (s : ℚ) ≠ (r : ℚ) := by exact_mod_cast (Finset.mem_erase.mp hs).1
      have hrs1 : (r : ℚ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hsr)
      have hsr1 : (s : ℚ) - r ≠ 0 := sub_ne_zero.mpr hsr
      dsimp [W, F]
      field_simp [hrs1, hsr1]
      ring
    have h2 : ∑ r ∈ range (n + 1), ∑ s ∈ (range (n + 1)).erase r, F s r =
        ∑ r ∈ range (n + 1), ∑ s ∈ (range (n + 1)).erase r, F r s := by
      have ha : ∀ r ∈ range (n + 1),
          ∑ s ∈ (range (n + 1)).erase r, F s r =
          ∑ s ∈ range (n + 1), if s ≠ r then F s r else 0 := by
        intro r _
        rw [← Finset.sum_filter]
        congr 1
        ext s
        simp [Finset.mem_erase, Finset.mem_filter, and_comm]
      have hb : ∀ r ∈ range (n + 1),
          ∑ s ∈ (range (n + 1)).erase r, F r s =
          ∑ s ∈ range (n + 1), if s ≠ r then F r s else 0 := by
        intro r _
        rw [← Finset.sum_filter]
        congr 1
        ext s
        simp [Finset.mem_erase, Finset.mem_filter, and_comm]
      rw [Finset.sum_congr rfl ha, Finset.sum_comm]
      rw [Finset.sum_congr rfl hb]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s = r <;> simp [h, Ne.symm]
    rw [h1, h2]
    have h3 : ∑ r ∈ range (n + 1), ∑ s ∈ (range (n + 1)).erase r, F r s =
        ∑ r ∈ range (n + 1), H r *
          ∑ s ∈ (range (n + 1)).erase r, (a n r * b n s + a n s * b n r) / ((r : ℚ) - s) := by
      apply Finset.sum_congr rfl
      intro r _
      dsimp [F]
      rw [Finset.mul_sum]
    linarith
  linarith

end Mo325148Aux

theorem OMA.solution : type_of% @OMA.S_mo_325148.main := by
  intro n _hn
  rw [Mo325148Aux.left_eq_target, Mo325148Aux.right_eq_target]
