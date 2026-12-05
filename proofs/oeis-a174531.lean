import OMAStatements.S_oeis_a174531

/-!
# The two remaining coefficient conjectures for A174531

The recurrences without denominators come from Shevelev and Moses,
*On a sequence of polynomials with hypothetically integer coefficients*
(https://arxiv.org/abs/1112.5715). An exact shift identity gives the comparison
between adjacent odd and even polynomials and proves the prime direction.
For an odd composite index, interpolate a specific coefficient along odd
indices and use the root at the index corresponding to zero. Clearing
denominators leaves an integer polynomial that detects failed divisibility.
-/

/- Use the denominator-free Shevelev–Moses recurrences and their shift identities. -/
namespace ShevelevCoefficients

open Polynomial Finset
open scoped Polynomial

variable {R : Type*} [CommRing R]

private noncomputable def shift : R[X] →+* R[X] := Polynomial.compRingHom (X + 1)

@[simp] private theorem shift_X : shift (X : R[X]) = X + 1 := by
  simp [shift]

@[simp] private theorem shift_C (r : R) : shift (C r) = C r := by
  simp [shift]

private noncomputable def rising (R : Type*) [CommRing R] (k : ℕ) : R[X] :=
  ∏ i ∈ range k, (X + (i : R[X]) + 1)

private theorem rising_succ (k : ℕ) :
    rising R (k + 1) = (X + (k : R[X]) + 1) * rising R k := by
  simp only [rising, prod_range_succ]
  exact mul_comm _ _

private theorem rising_shift (k : ℕ) :
    rising R (k + 1) = (X + 1) * shift (rising R k) := by
  rw [rising, prod_range_succ', mul_comm]
  simp only [rising, map_prod, map_add, shift_X, map_natCast, map_one,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  apply congrArg (fun z : R[X] => (X + 1) * z)
  apply prod_congr rfl
  intro i hi
  ring

private noncomputable def evenPoly (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | k + 1 => (X + 2 * (k : R[X]) + 3) * shift (evenPoly R k) + rising R (k + 1)

private noncomputable def oddPoly (R : Type*) [CommRing R] (k : ℕ) : R[X] :=
  2 * (X + 2 * (k : R[X]) + 2) * evenPoly R k + X * rising R k

private theorem even_identity (k : ℕ) :
    2 * (X + 2 * (k : R[X]) + 2) * evenPoly R k -
      (2 * X + 2 * (k : R[X]) + 3) * shift (evenPoly R k) =
      ((k : R[X]) + 1) * rising R k := by
  induction k with
  | zero =>
    simp [evenPoly, rising]
    ring
  | succ k ih =>
    have hh := congrArg shift ih
    simp only [map_sub, map_mul, map_add, shift_X, map_natCast, map_one, map_ofNat] at hh
    have hq : shift (rising R (k + 1)) = (X + (k : R[X]) + 2) * shift (rising R k) := by
      rw [rising_succ]
      simp only [map_mul, map_add, shift_X, map_natCast, map_one]
      ring
    simp only [evenPoly, Nat.cast_succ, map_add, map_mul, shift_X, map_natCast, map_ofNat]
    rw [hq, rising_shift]
    linear_combination (X + 2 * (k : R[X]) + 4) * hh

private theorem odd_shifted_form (k : ℕ) :
    oddPoly R k = (2 * X + 2 * (k : R[X]) + 3) * shift (evenPoly R k) +
      rising R (k + 1) := by
  rw [oddPoly, rising_succ]
  linear_combination even_identity (R := R) k

private theorem shift_odd_form (k : ℕ) :
    shift (oddPoly R k) = 2 * (X + 2 * (k : R[X]) + 3) * shift (evenPoly R k) +
      rising R (k + 1) := by
  rw [oddPoly, rising_shift]
  simp only [map_add, map_mul, shift_X, map_natCast, map_ofNat]
  ring

private theorem comparison_identity (k : ℕ) :
    oddPoly R k - evenPoly R (k+1) = X * shift (evenPoly R k) := by
  rw [odd_shifted_form, evenPoly]
  ring

private theorem difference_identity (k : ℕ) :
    shift (oddPoly R k) - oddPoly R k =
      (2 * (k : R[X]) + 3) * shift (evenPoly R k) := by
  rw [shift_odd_form, odd_shifted_form]
  ring

end ShevelevCoefficients

/- Match the denominator-free recurrences to the registered rational recursion. -/
namespace ShevelevCoefficients

open Finset Polynomial OMA.S_oeis_a174531

private theorem prod_match (k : ℕ) :
    (∏ i ∈ Icc 1 k, (X + C (i : ℚ))) = rising ℚ k := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    rw [prod_Icc_succ_top (by omega), rising_succ, ih, mul_comm]
    simp only [Nat.cast_succ, map_add, C_eq_natCast, C_1]
    ring

private theorem half_cancel : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := by
  rw [show (2 : ℚ[X]) = C 2 from (C_ofNat 2).symm, ← map_mul]
  norm_num

private theorem quarter_cancel : (4 : ℚ[X]) * C (1 / 4 : ℚ) = 1 := by
  rw [show (4 : ℚ[X]) = C 4 from (C_ofNat 4).symm, ← map_mul]
  norm_num

private theorem even_to_odd (k : ℕ) : step (2 * k + 2) (evenPoly ℚ k) = oddPoly ℚ k := by
  have he : Even (2 * k + 2) := ⟨k+1, by omega⟩
  have hi : (2 * k + 2) / 2 - 1 = k := by omega
  rw [step, if_pos he, hi, prod_match, oddPoly]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, map_natCast, map_add, map_mul,
    map_one, map_ofNat]
  change (X + (2 * (k : ℚ[X]) + 2)) * evenPoly ℚ k +
      C (1 / 2 : ℚ) * (2 * X + (2 * (k : ℚ[X]) + 2 + 1)) * shift (evenPoly ℚ k) +
      C (1 / 4 : ℚ) * (4 * X + (2 * (k : ℚ[X]) + 2)) * rising ℚ k = _
  apply mul_left_cancel₀ (show (4 : ℚ[X]) ≠ 0 by norm_num)
  linear_combination -2 * even_identity (R := ℚ) k +
      2 * (2 * X + 2 * (k : ℚ[X]) + 3) * shift (evenPoly ℚ k) * half_cancel +
      (4 * X + 2 * (k : ℚ[X]) + 2) * rising ℚ k * quarter_cancel

private theorem odd_to_even (k : ℕ) : step (2 * k + 3) (oddPoly ℚ k) = evenPoly ℚ (k+1) := by
  have he : ¬ Even (2 * k + 3) := by rw [Nat.even_iff]; omega
  have hi : (2 * k + 3 - 1) / 2 = k+1 := by omega
  rw [step, if_neg he, hi, prod_match]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, map_natCast, map_add, map_mul,
    map_one, map_ofNat]
  let n : ℚ[X] := 2 * (k : ℚ[X]) + 3
  change ((X+n) * oddPoly ℚ k + C (1/2 : ℚ) * (2*X+n) * shift (oddPoly ℚ k) +
    C (1/2 : ℚ) * (4*X+n) * rising ℚ (k+1)) / (2*(2*X+n)) = _
  have hden : (2 : ℚ[X]) * (2 * X+n) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    intro hz
    have hc := congrArg (fun p : ℚ[X] => p.coeff 1) hz
    have hn : n = C (2*(k:ℚ)+3) := by
      simp only [n, map_add, map_mul, C_eq_natCast, C_ofNat]
    rw [hn, show (2:ℚ[X]) = C 2 from (C_ofNat 2).symm,
      coeff_add, coeff_C_mul, coeff_X_one, coeff_C] at hc
    norm_num at hc
  have hnum : (X+n) * oddPoly ℚ k + C (1/2 : ℚ) * (2*X+n) * shift (oddPoly ℚ k) +
      C (1/2 : ℚ) * (4*X+n) * rising ℚ (k+1) =
      evenPoly ℚ (k+1) * (2*(2*X+n)) := by
    rw [shift_odd_form, odd_shifted_form, evenPoly]
    dsimp [n]
    linear_combination ((X+(2*(k : ℚ[X])+3))*(2*X+(2*(k : ℚ[X])+3))*shift (evenPoly ℚ k)
      + (3*X+(2*(k : ℚ[X])+3))*rising ℚ (k+1)) * half_cancel
  rw [hnum, mul_div_cancel_right₀ _ hden]

private theorem original_next (n : ℕ) (hn : 2 ≤ n) : P (n+1) = step n (P n) := by
  rw [P, if_neg (by omega)]

private theorem exact_match (k : ℕ) :
    P (2*k+2) = evenPoly ℚ k ∧ P (2*k+3) = oddPoly ℚ k := by
  induction k with
  | zero =>
    have h : P 2 = evenPoly ℚ 0 := by simp [P, evenPoly]
    exact ⟨h, (original_next 2 (by omega)).trans (by rw [h]; exact even_to_odd 0)⟩
  | succ k ih =>
    have he : P (2*(k+1)+2) = evenPoly ℚ (k+1) := by
      rw [show 2*(k+1)+2 = (2*k+3)+1 by omega,
        original_next (2*k+3) (by omega), ih.2, odd_to_even]
    refine ⟨he, ?_⟩
    rw [show 2*(k+1)+3 = (2*(k+1)+2)+1 by omega,
      original_next (2*(k+1)+2) (by omega), he, even_to_odd]

end ShevelevCoefficients

/- Use the binomial polynomial basis for finite differences and discrete antidifferentiation. -/
namespace ShevelevCoefficients

open Polynomial Finset
open scoped fwdDiff

private theorem eval_shift {R : Type*} [CommRing R] (f : R[X]) (x : R) :
    (shift f).eval x = f.eval (x + 1) := by
  simp [shift, eval_comp]

private theorem rat_poly_ext (f g : ℚ[X])
    (h : ∀ n : ℕ, f.eval (n : ℚ) = g.eval (n : ℚ)) : f = g := by
  let d := max f.natDegree g.natDegree + 1
  apply eq_of_natDegree_lt_card_of_eval_eq f g
    (ι := Fin d) (f := fun i => ((i : ℕ) : ℚ))
  · exact (Nat.cast_injective (R := ℚ)).comp Fin.val_injective
  · exact fun i => h i.val
  · simp [d]

private noncomputable def choosePoly (k : ℕ) : ℚ[X] :=
  C ((k.factorial : ℚ)⁻¹) * descPochhammer ℚ k

private theorem choose_nat_degree (k : ℕ) : (choosePoly k).natDegree ≤ k := by
  unfold choosePoly
  exact natDegree_mul_le.trans (by simp [descPochhammer_natDegree])

@[simp] private theorem choose_eval (k m : ℕ) :
    (choosePoly k).eval (m : ℚ) = (m.choose k : ℚ) := by
  simp [choosePoly, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, mul_assoc, Nat.factorial_ne_zero]

private theorem choose_first_difference (k : ℕ) :
    shift (choosePoly (k+1)) - choosePoly (k+1) = choosePoly k := by
  apply rat_poly_ext
  intro m
  simp only [eval_sub, eval_shift, ← Nat.cast_succ, choose_eval, Nat.choose_succ_succ']
  push_cast
  ring

private noncomputable def newtonCoeff (f : ℚ[X]) (j : ℕ) : ℚ :=
  ((fwdDiff (1 : ℕ))^[j] (fun k : ℕ => f.eval (k : ℚ))) 0

private theorem newton_degree (f : ℚ[X]) {d : ℕ} (h : f.natDegree ≤ d) :
    f = ∑ j ∈ range (d+1), C (newtonCoeff f j) * choosePoly j := by
  let g := ∑ j ∈ range (d+1), C (newtonCoeff f j) * choosePoly j
  have hg : g.natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have hjd : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
    exact natDegree_mul_le.trans (by
      rw [natDegree_C, zero_add]
      exact (choose_nat_degree j).trans hjd)
  apply eq_of_natDegree_lt_card_of_eval_eq f g
    (ι := Fin (d+1)) (f := fun i => ((i : ℕ) : ℚ))
  · exact (Nat.cast_injective (R := ℚ)).comp Fin.val_injective
  · intro i
    let m := i.val
    change f.eval (m : ℚ) = g.eval (m : ℚ)
    have hm : m < d+1 := i.isLt
    have hsmall : range (m+1) ⊆ range (d+1) :=
      range_subset_range.mpr (by omega)
    have hs : f.eval (m : ℚ) = ∑ j ∈ range (m+1), (m.choose j : ℚ) * newtonCoeff f j := by
      have hn := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun k : ℕ => f.eval (k : ℚ)) m 0
      have hm' : (0:ℕ)+m • (1:ℕ) = m := by simp
      rw [hm'] at hn
      simpa only [newtonCoeff, nsmul_eq_mul] using hn
    rw [hs]
    simp only [g, eval_finsetSum, eval_mul, eval_C, choose_eval]
    rw [← sum_subset hsmall (fun j _ hout => ?_)]
    · exact sum_congr rfl fun j _ => mul_comm _ _
    · have hlt : m < j := by simpa [mem_range] using hout
      simp [Nat.choose_eq_zero_of_lt hlt]
  · simpa using Nat.lt_succ_of_le (max_le h hg)

private theorem integral_newton (f : ℚ[X]) (hf : ∀ n : ℕ, ∃ z : ℤ, f.eval (n : ℚ) = (z : ℚ))
    (j : ℕ) : ∃ z : ℤ, newtonCoeff f j = (z : ℚ) := by
  choose z hz using hf
  refine ⟨∑ k ∈ range (j+1), ((-1 : ℤ) ^ (j-k) * j.choose k) * z k, ?_⟩
  rw [newtonCoeff, fwdDiff_iter_eq_sum_shift]
  simp [hz, nsmul_eq_mul, zsmul_eq_mul]

private theorem antidifference (f : ℚ[X]) {d : ℕ} (h : f.natDegree ≤ d) :
    ∃ g : ℚ[X], g.natDegree ≤ d+1 ∧ shift g - g = f := by
  let g := ∑ j ∈ range (d+1), C (newtonCoeff f j) * choosePoly (j+1)
  refine ⟨g, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact natDegree_mul_le.trans (by
      rw [natDegree_C, zero_add]
      exact (choose_nat_degree (j+1)).trans (by simpa using mem_range.mp hj))
  · simp only [g, map_sum, map_mul, shift_C, ← sum_sub_distrib, ← mul_sub, choose_first_difference]
    exact (newton_degree f h).symm

private theorem interpolate_antidifference (v : ℕ → ℚ) (f : ℚ[X]) {d : ℕ}
    (h : f.natDegree ≤ d) (hv : ∀ k, v (k+1)-v k = f.eval (k : ℚ)) :
    ∃ g : ℚ[X], g.natDegree ≤ d+1 ∧ ∀ k : ℕ, g.eval (k : ℚ) = v k := by
  obtain ⟨g, hdeg, hg⟩ := antidifference f h
  refine ⟨g + C (v 0 - g.eval 0), (natDegree_add_le _ _).trans ?_, ?_⟩
  · simp [hdeg]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hdiff := congrArg (fun P : ℚ[X] => P.eval (k : ℚ)) hg
    simp only [eval_sub, eval_shift] at hdiff
    simp only [eval_add, eval_C, Nat.cast_succ] at ih ⊢
    linarith [hv k]

end ShevelevCoefficients

/- Bound the degrees, prove coefficient positivity, and compute the odd constant terms. -/
namespace ShevelevCoefficients

open Polynomial Finset

variable {R : Type*} [CommRing R]

private theorem shift_degree (p : R[X]) : (shift p).natDegree = p.natDegree := by
  simpa [shift, taylor_apply] using natDegree_taylor p (1 : R)

private theorem shift_top (p : R[X]) {k : ℕ} (hk : p.natDegree ≤ k) :
    (shift p).coeff k = p.coeff k := by
  rcases lt_or_eq_of_le hk with h | rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa [shift_degree] using h),
      coeff_eq_zero_of_natDegree_lt h]
  · simpa [shift, taylor_apply] using coeff_taylor_natDegree (r := (1 : R)) (f := p)

private theorem shift_coeff (p : R[X]) {d : ℕ} (hd : p.natDegree ≤ d) (j : ℕ) :
    (shift p).coeff j = ∑ i ∈ range (d+1), p.coeff i * (i.choose j : R) := by
  nth_rw 1 [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
  simp only [map_sum, map_mul, shift_C, map_pow, shift_X, finsetSum_coeff,
    coeff_C_mul, coeff_X_add_one_pow]

private theorem coeff_linear_mul (p : R[X]) (c : R) (j : ℕ) :
    ((X + C c) * p).coeff j =
      (if j = 0 then 0 else p.coeff (j-1)) + c * p.coeff j := by
  cases j <;> simp [add_mul, coeff_X_mul]

private theorem rising_deg [Nontrivial R] (k : ℕ) : (rising R k).natDegree ≤ k := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    rw [rising_succ]
    have hlin : (X+(k : R[X])+1).natDegree = 1 := by
      simpa [add_assoc, C_ofNat] using natDegree_X_add_C ((k:R)+1)
    exact natDegree_mul_le.trans (by rw [hlin]; omega)

private theorem even_deg [Nontrivial R] (k : ℕ) : (evenPoly R k).natDegree ≤ k := by
  induction k with
  | zero => simp [evenPoly]
  | succ k ih =>
    rw [evenPoly]
    apply natDegree_add_le_of_degree_le _ (rising_deg (R := R) (k+1))
    have hlin : (X+2*(k : R[X])+3).natDegree = 1 := by
      simpa [add_assoc, C_ofNat] using natDegree_X_add_C (2*(k:R)+3)
    exact natDegree_mul_le.trans (by rw [hlin, shift_degree]; omega)

private theorem odd_deg [Nontrivial R] (k : ℕ) : (oddPoly R k).natDegree ≤ k+1 := by
  rw [oddPoly, mul_assoc]
  apply natDegree_add_le_of_degree_le
  · have hlin : (X+2*(k : R[X])+2).natDegree = 1 := by
      simpa [add_assoc, C_ofNat] using natDegree_X_add_C (2*(k:R)+2)
    nth_rw 1 [show (2:R[X]) = C 2 from (C_ofNat 2).symm]
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [hlin]
    have he := even_deg (R := R) k
    omega
  · refine natDegree_mul_le.trans ?_
    have hr := rising_deg (R := R) k
    simp
    omega

private theorem rising_top [Nontrivial R] (k : ℕ) : (rising R k).coeff k = 1 := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    have hc : (rising R k).coeff (k+1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((rising_deg (R := R) k).trans_lt (Nat.lt_succ_self _))
    rw [rising_succ, show (X + (k : R[X]) + 1) = X+C ((k:R)+1) by simp [add_assoc, C_ofNat],
      coeff_linear_mul]
    simp [hc, ih]

private theorem even_top [Nontrivial R] (k : ℕ) : (evenPoly R k).coeff k = (k : R)+1 := by
  induction k with
  | zero => simp [evenPoly]
  | succ k ih =>
    have hd := even_deg (R := R) k
    have hc : (shift (evenPoly R k)).coeff (k+1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [shift_degree]; omega)
    rw [evenPoly, coeff_add, rising_top,
      show (X + 2*(k : R[X]) + 3) = X+C (2*(k:R)+3) by simp [add_assoc, C_ofNat],
      coeff_linear_mul]
    simp [hc, shift_top _ hd, ih, Nat.cast_succ]

private theorem odd_top (k : ℕ) : (oddPoly ℚ k).coeff (k+1) = 2*(k:ℚ)+3 := by
  have hd := even_deg (R := ℚ) k
  have hc : (evenPoly ℚ k).coeff (k+1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [oddPoly, mul_assoc, coeff_add,
    show (X + 2*(k : ℚ[X]) + 2) = X+C (2*(k:ℚ)+2) by simp [add_assoc, C_ofNat],
    show (2:ℚ[X]) = C 2 from (C_ofNat 2).symm, coeff_C_mul,
    coeff_linear_mul, coeff_X_mul, rising_top]
  simp [hc, even_top] <;> ring

private theorem nonneg_linear {p : ℚ[X]} (hp : ∀ j, 0 ≤ p.coeff j)
    {c : ℚ} (hc : 0 ≤ c) (j : ℕ) : 0 ≤ ((X+C c)*p).coeff j := by
  rw [coeff_linear_mul]
  apply add_nonneg _ (mul_nonneg hc (hp j))
  split_ifs <;> simp [hp]

private theorem rising_nonneg (k j : ℕ) : 0 ≤ (rising ℚ k).coeff j := by
  induction k generalizing j with
  | zero => simp only [rising, prod_range_zero, coeff_one]; split_ifs <;> norm_num
  | succ k ih =>
    rw [rising_succ, show (X+(k:ℚ[X])+1) = X+C ((k:ℚ)+1) by simp [add_assoc, C_ofNat]]
    exact nonneg_linear ih (by positivity) j

private theorem rising_pos (k j : ℕ) (hj : j ≤ k) : 0 < (rising ℚ k).coeff j := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp [rising]
  | succ k ih =>
    rcases lt_or_eq_of_le hj with h | rfl
    · have hjk : j ≤ k := by omega
      rw [rising_succ, show (X+(k:ℚ[X])+1) = X+C ((k:ℚ)+1) by simp [add_assoc, C_ofNat],
        coeff_linear_mul]
      have hk : 0 < ((k:ℚ)+1) * (rising ℚ k).coeff j :=
        mul_pos (by positivity) (ih j hjk)
      split_ifs
      · simpa using hk
      · exact add_pos_of_nonneg_of_pos (rising_nonneg k _) hk
    · simp [rising_top]

private theorem shift_nonneg {p : ℚ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (j : ℕ) :
    0 ≤ (shift p).coeff j := by
  rw [shift_coeff p (le_refl p.natDegree)]
  exact sum_nonneg fun i _ => mul_nonneg (hp i) (by positivity)

private theorem even_nonneg (k : ℕ) : ∀ j : ℕ, 0 ≤ (evenPoly ℚ k).coeff j := by
  induction k with
  | zero => intro j; simp only [evenPoly, coeff_one]; split_ifs <;> norm_num
  | succ k ih =>
    intro j
    rw [evenPoly, coeff_add,
      show (X+2*(k:ℚ[X])+3) = X+C (2*(k:ℚ)+3) by simp [add_assoc, C_ofNat]]
    exact add_nonneg (nonneg_linear (shift_nonneg ih) (by positivity) j) (rising_nonneg _ j)

private theorem even_pos (k j : ℕ) (hj : j ≤ k) : 0 < (evenPoly ℚ k).coeff j := by
  cases k with
  | zero =>
    have : j = 0 := by omega
    subst j
    simp [evenPoly]
  | succ k =>
    rw [evenPoly, coeff_add,
      show (X+2*(k:ℚ[X])+3) = X+C (2*(k:ℚ)+3) by simp [add_assoc, C_ofNat]]
    exact add_pos_of_nonneg_of_pos (nonneg_linear (shift_nonneg (even_nonneg k)) (by positivity) j)
      (rising_pos _ j hj)

private theorem shifted_even_pos (k j : ℕ) (hj : j ≤ k) :
    0 < (shift (evenPoly ℚ k)).coeff j := by
  rw [shift_coeff _ (even_deg k)]
  refine lt_of_lt_of_le (b := (evenPoly ℚ k).coeff j) (even_pos k j hj) ?_
  simpa using
    (single_le_sum (f := fun i => (evenPoly ℚ k).coeff i * (i.choose j : ℚ))
      (fun i _ => mul_nonneg (even_nonneg k i) (by positivity))
      (show j ∈ range (k+1) from mem_range.mpr (by omega)))

private theorem comparison_at (k j : ℕ) (hj : j ≤ k+1) :
    (evenPoly ℚ (k+1)).coeff j ≤ (oddPoly ℚ k).coeff j ∧
      ((evenPoly ℚ (k+1)).coeff j = (oddPoly ℚ k).coeff j ↔ j = 0) := by
  have h := congrArg (fun p : ℚ[X] => p.coeff j) (comparison_identity (R := ℚ) k)
  simp only [coeff_sub] at h
  cases j with
  | zero =>
    rw [coeff_X_mul_zero] at h
    exact ⟨by linarith, by simp; linarith⟩
  | succ j =>
    rw [coeff_X_mul] at h
    have hp := shifted_even_pos k j (by omega)
    exact ⟨by linarith, by simp; linarith⟩

private theorem odd_constant (k : ℕ) : (oddPoly ℚ k).coeff 0 = 4^(k+1)*(k+1).factorial := by
  have he0 (i : ℕ) : (oddPoly ℚ i).coeff 0 = 4*((i:ℚ)+1)*(evenPoly ℚ i).coeff 0 := by
    rw [oddPoly, mul_assoc, coeff_add, coeff_X_mul_zero,
      show (X+2*(i:ℚ[X])+2) = X+C (2*(i:ℚ)+2) by simp [add_assoc, C_ofNat],
      show (2:ℚ[X]) = C 2 from (C_ofNat 2).symm, coeff_C_mul,
      coeff_linear_mul]
    simp <;> ring
  induction k with
  | zero => norm_num [he0, evenPoly]
  | succ k ih =>
    have h := congrArg (fun p : ℚ[X] => p.coeff 0) (comparison_identity (R := ℚ) k)
    simp only [coeff_sub, coeff_X_mul_zero, sub_eq_zero] at h
    have hf : (k+2).factorial = (k+2)*(k+1).factorial := Nat.factorial_succ (k+1)
    rw [he0, ← h, ih]
    simp only [Nat.cast_succ]
    rw [show k.succ+1 = k+2 by omega, hf, Nat.cast_mul, pow_succ (4:ℚ) (k+1)]
    push_cast
    ring

end ShevelevCoefficients

/- For an odd prime, the odd polynomial becomes translation-invariant over ZMod p. -/
namespace ShevelevCoefficients

open Polynomial Finset

private theorem map_shift {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R[X]) :
    (shift q).map f = shift (q.map f) := by
  simp [shift, Polynomial.map_comp]

private theorem map_rising {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (rising R k).map f = rising S k := by
  simp [rising, Polynomial.map_prod]

private theorem map_even {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (evenPoly R k).map f = evenPoly S k := by
  induction k with
  | zero => simp [evenPoly]
  | succ k ih =>
    simp [evenPoly, map_shift, map_rising, ih]

private theorem map_odd {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (oddPoly R k).map f = oddPoly S k := by
  simp [oddPoly, map_even, map_rising]

private theorem odd_prime_coeff (k : ℕ) (hp : Nat.Prime (2*k+3)) (j : ℕ) (hj : 1 ≤ j) :
    ∃ z : ℤ, (oddPoly ℚ k).coeff j = (2*(k:ℚ)+3) * (z : ℚ) := by
  let p := 2*k+3
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let w := oddPoly (ZMod p) k
  have hzero : (2 * (k : (ZMod p)[X]) + 3) = 0 := by
    have hc : (p : (ZMod p)[X]) = 0 := by
      rw [← C_eq_natCast p, ZMod.natCast_self, map_zero]
    simpa only [p, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hc
  have hshift : shift w = w := sub_eq_zero.mp (by
    dsimp [w]
    rw [difference_identity, hzero, zero_mul])
  have hnat (m : ℕ) : w.eval (m : ZMod p) = w.eval 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h := congrArg (fun q : (ZMod p)[X] => q.eval (m : ZMod p)) hshift
      rw [eval_shift] at h
      simpa [Nat.cast_succ, h] using ih
  have hconst : w = C (w.eval 0) := by
    apply eq_of_natDegree_lt_card_of_eval_eq w (C (w.eval 0))
      (ι := ZMod p) (f := id) Function.injective_id
    · intro x
      simp only [id_eq, eval_C]
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      exact hnat _
    · rw [natDegree_C, max_eq_left (Nat.zero_le _), ZMod.card]
      exact (odd_deg (R := ZMod p) k).trans_lt (by dsimp [p]; omega)
  have hc : ((oddPoly ℤ k).coeff j : ZMod p) = 0 := by
    have hw := congrArg (fun Q : (ZMod p)[X] => Q.coeff j) hconst
    change (Int.castRingHom (ZMod p)) ((oddPoly ℤ k).coeff j) = 0
    rw [← coeff_map, map_odd]
    simpa [w, coeff_C, show j ≠ 0 by omega] using hw
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  refine ⟨z, ?_⟩
  rw [← map_odd (Int.castRingHom ℚ), coeff_map, hz]
  change ((↑p * z : ℤ) : ℚ) = _
  rw [Int.cast_mul, Int.cast_natCast]
  change ((2*k+3 : ℕ) : ℚ) * (z : ℚ) = _
  push_cast
  rfl

private theorem even_not_multiple (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∀ j : ℕ, 1 ≤ j →
      ∃ z : ℤ, (evenPoly ℚ k).coeff j = (2*(k:ℚ)+2)*(z : ℚ) := by
  intro h
  obtain ⟨z, hz⟩ := h k hk
  rw [even_top] at hz
  have hdiv : ((2*k+2 : ℕ) : ℤ) ∣ ((k+1 : ℕ) : ℤ) := by
    refine ⟨z, ?_⟩
    exact_mod_cast hz
  have hle := Nat.le_of_dvd (show 0 < k+1 by omega) (Int.natCast_dvd_natCast.mp hdiv)
  omega

end ShevelevCoefficients

/- Read coefficients by their offsets from the degree bound, with zero outside that bound. -/
namespace ShevelevCoefficients

open Polynomial Finset

variable {R : Type*} [CommRing R]

private def topCoeff (p : R[X]) (d j : ℕ) : R :=
  if j ≤ d then p.coeff (d-j) else 0

private theorem top_add (p q : R[X]) (d j : ℕ) :
    topCoeff (p+q) d j = topCoeff p d j + topCoeff q d j := by
  by_cases h : j ≤ d <;> simp [topCoeff, h, coeff_add]

private theorem top_sub (p q : R[X]) (d j : ℕ) :
    topCoeff (p-q) d j = topCoeff p d j - topCoeff q d j := by
  by_cases h : j ≤ d <;> simp [topCoeff, h, coeff_sub]

private theorem top_scale (p : R[X]) (a : R) (d j : ℕ) :
    topCoeff (C a*p) d j = a*topCoeff p d j := by
  by_cases h : j ≤ d <;> simp [topCoeff, h, coeff_C_mul]

private theorem top_X_mul (p : R[X]) (d j : ℕ) :
    topCoeff (X*p) (d+1) j = topCoeff p d j := by
  by_cases hj : j ≤ d
  · have hd : d+1-j = (d-j)+1 := by omega
    simp [topCoeff, hj, show j ≤ d+1 by omega, hd, coeff_X_mul]
  · by_cases he : j = d+1
    · subst j; simp [topCoeff]
    · simp [topCoeff, hj, show ¬ j ≤ d+1 by omega]

private theorem top_C_mul_next (p : R[X]) (a : R) (d j : ℕ) :
    topCoeff (C a*p) (d+1) (j+1) = a*topCoeff p d j := by
  by_cases hj : j ≤ d
  · simp [topCoeff, hj, show j+1 ≤ d+1 by omega, show d+1-(j+1)=d-j by omega, coeff_C_mul]
  · simp [topCoeff, hj, show ¬ j+1 ≤ d+1 by omega]

private theorem top_linear_next (p : R[X]) (a : R) (d j : ℕ) :
    topCoeff ((X+C a)*p) (d+1) (j+1) =
      topCoeff p d (j+1) + a*topCoeff p d j := by
  rw [add_mul, top_add, top_X_mul, top_C_mul_next]

private theorem top_shift (p : R[X]) {d : ℕ} (hd : p.natDegree ≤ d) (j : ℕ) :
    topCoeff (shift p) d j =
      ∑ i ∈ range (j+1), topCoeff p d i * ((d-i).choose (j-i) : R) := by
  by_cases hj : j ≤ d
  · rw [topCoeff, if_pos hj, shift_coeff p hd]
    calc
      _ = ∑ i ∈ range (d+1), p.coeff (d-i) * ((d-i).choose (d-j) : R) := by
        simpa using (sum_range_reflect (fun i => p.coeff i * (i.choose (d-j) : R)) (d+1)).symm
      _ = ∑ i ∈ range (j+1), p.coeff (d-i) * ((d-i).choose (d-j) : R) := by
        symm
        apply sum_subset (range_subset_range.mpr (by omega))
        intro i hi hn
        have hdi : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
        have hij : j < i := by simpa [mem_range] using hn
        simp [Nat.choose_eq_zero_of_lt (show d-i < d-j by omega)]
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        have hji : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
        have hdi : i ≤ d := hji.trans hj
        have hc : (d-i).choose (j-i) = (d-i).choose (d-j) := by
          rw [← Nat.choose_symm (show d-j ≤ d-i by omega)]
          congr 1
          omega
        simp [topCoeff, hdi, hc]
  · rw [topCoeff, if_neg hj]
    symm
    apply sum_eq_zero
    intro i hi
    by_cases hdi : i ≤ d
    · simp [topCoeff, hdi, Nat.choose_eq_zero_of_lt (show d-i < j-i by omega)]
    · simp [topCoeff, hdi]

private noncomputable def shiftedChoose (d i : ℕ) : ℚ[X] :=
  (choosePoly d).comp (X - C (i : ℚ))

private theorem shifted_choose_eval (d i k : ℕ) (h : i ≤ k) :
    (shiftedChoose d i).eval (k:ℚ) = ((k-i).choose d : ℚ) := by
  rw [shiftedChoose, eval_comp]
  simp only [eval_sub, eval_X, eval_C, ← Nat.cast_sub h, choose_eval]

private theorem shifted_choose_degree (d i : ℕ) : (shiftedChoose d i).natDegree ≤ d := by
  unfold shiftedChoose
  exact natDegree_comp_le.trans (by
    rw [natDegree_X_sub_C, mul_one]
    exact choose_nat_degree d)

end ShevelevCoefficients

/- Interpolate each fixed offset as a polynomial in the sequence index. -/
namespace ShevelevCoefficients

open Polynomial Finset

private theorem linear_nat_degree (a b : ℚ) : (C a * X + C b).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · simp

private theorem degree_sum_products (F : ℕ → ℚ[X]) (d l : ℕ)
    (hld : l ≤ d+1) (hF : ∀ i < l, (F i).natDegree ≤ 2*i+1) :
    (∑ i ∈ range l, F i * shiftedChoose (d-i) i).natDegree ≤ d+l := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hil : i < l := mem_range.mp hi
  exact natDegree_mul_le.trans
    ((Nat.add_le_add (hF i hil) (shifted_choose_degree _ _)).trans (by omega))

private theorem eval_sum_products (F : ℕ → ℚ[X]) (p : ℚ[X]) (d l k : ℕ)
    (hF : ∀ i < l, (F i).eval (k:ℚ) = topCoeff p k i) :
    (∑ i ∈ range l, F i * shiftedChoose (d-i) i).eval (k:ℚ) =
      ∑ i ∈ range l, topCoeff p k i * ((k-i).choose (d-i) : ℚ) := by
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro i hi
  rw [eval_mul, hF i (mem_range.mp hi)]
  by_cases hk : i ≤ k
  · rw [shifted_choose_eval _ _ _ hk]
  · simp [topCoeff, hk]

private theorem rising_index (j : ℕ) :
    ∃ f : ℚ[X], f.natDegree ≤ 2*j ∧
      ∀ k : ℕ, f.eval (k:ℚ) = topCoeff (rising ℚ k) k j := by
  have hlin : (X + 1 : ℚ[X]).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (by simp)
  induction j with
  | zero =>
    exact ⟨1, by simp, fun k => by simp [topCoeff, rising_top]⟩
  | succ j ih =>
    obtain ⟨f, hf, hval⟩ := ih
    let g := (X+1)*f
    have hg : g.natDegree ≤ 2*j+1 := by
      exact natDegree_mul_le.trans (by omega)
    have hrec (k : ℕ) :
        topCoeff (rising ℚ (k+1)) (k+1) (j+1) - topCoeff (rising ℚ k) k (j+1) =
          g.eval (k:ℚ) := by
      rw [rising_succ, show (X+(k:ℚ[X])+1) = X+C ((k:ℚ)+1) by simp [add_assoc],
        top_linear_next]
      simp [g, hval]
    obtain ⟨a, ha, hav⟩ := interpolate_antidifference
      (fun k => topCoeff (rising ℚ k) k (j+1)) g hg hrec
    exact ⟨a, by omega, hav⟩

private theorem even_index (j : ℕ) :
    ∃ f : ℚ[X], f.natDegree ≤ 2*j+1 ∧
      ∀ k : ℕ, f.eval (k:ℚ) = topCoeff (evenPoly ℚ k) k j := by
  refine Nat.strong_induction_on j ?_
  intro j ih
  cases j with
  | zero =>
    exact ⟨X+1, (natDegree_add_le _ _).trans (by simp),
      fun k => by simp [topCoeff, even_top]⟩
  | succ j =>
    have hall (i : Fin (j+1)) : ∃ f : ℚ[X], f.natDegree ≤ 2*i.val+1 ∧
        ∀ k : ℕ, f.eval (k:ℚ) = topCoeff (evenPoly ℚ k) k i.val :=
      ih i.val i.isLt
    choose a hadeg haval using hall
    let F (i : ℕ) : ℚ[X] := if h : i < j+1 then a ⟨i,h⟩ else 0
    have hF (i : ℕ) (hi : i < j+1) : F i = a ⟨i,hi⟩ := dif_pos hi
    have hFdeg (i : ℕ) (hi : i < j+1) : (F i).natDegree ≤ 2*i+1 := by
      rw [hF i hi]
      exact hadeg ⟨i,hi⟩
    have hFval (k i : ℕ) (hi : i < j+1) :
        (F i).eval (k:ℚ) = topCoeff (evenPoly ℚ k) k i := by
      rw [hF i hi]
      exact haval ⟨i,hi⟩ k
    let A := ∑ i ∈ range (j+1), F i * shiftedChoose (j+1-i) i
    let B := ∑ i ∈ range (j+1), F i * shiftedChoose (j-i) i
    obtain ⟨q, hqdeg, hqval⟩ := rising_index (j+1)
    let g : ℚ[X] := A + (C 2*X+C 3)*B + shift q
    have hg : g.natDegree ≤ 2*j+2 := by
      have ha := degree_sum_products F (j+1) (j+1) (by omega) hFdeg
      have hb := degree_sum_products F j (j+1) (by omega) hFdeg
      apply natDegree_add_le_of_degree_le
      · apply natDegree_add_le_of_degree_le
        · dsimp [A]; omega
        · exact natDegree_mul_le.trans
            ((Nat.add_le_add (linear_nat_degree 2 3) hb).trans (by omega))
      · rw [shift_degree]
        omega
    have hrec (k : ℕ) :
        topCoeff (evenPoly ℚ (k+1)) (k+1) (j+1) - topCoeff (evenPoly ℚ k) k (j+1) =
          g.eval (k:ℚ) := by
      have hnew :
          topCoeff (evenPoly ℚ (k+1)) (k+1) (j+1) =
          topCoeff (shift (evenPoly ℚ k)) k (j+1) +
          (2*(k:ℚ)+3)*topCoeff (shift (evenPoly ℚ k)) k j +
          topCoeff (rising ℚ (k+1)) (k+1) (j+1) := by
        rw [evenPoly, show (X+2*(k:ℚ[X])+3) = X+C (2*(k:ℚ)+3) by simp [add_assoc, C_ofNat],
          top_add, top_linear_next]
      rw [top_shift _ (even_deg k) (j+1), sum_range_succ, top_shift _ (even_deg k) j] at hnew
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at hnew
      have ha := eval_sum_products F (evenPoly ℚ k) (j+1) (j+1) k (hFval k)
      have hb := eval_sum_products F (evenPoly ℚ k) j (j+1) k (hFval k)
      simp only [g, eval_add, eval_mul, eval_C, eval_X, eval_shift, ← Nat.cast_succ]
      rw [show A.eval (k:ℚ) = _ from ha, show B.eval (k:ℚ) = _ from hb, hqval]
      linarith [hnew]
    obtain ⟨f, hf, hv⟩ := interpolate_antidifference
      (fun k => topCoeff (evenPoly ℚ k) k (j+1)) g hg hrec
    exact ⟨f, by omega, hv⟩

private theorem odd_index (j : ℕ) :
    ∃ f : ℚ[X], f.natDegree ≤ 2*j+1 ∧
      ∀ k : ℕ, f.eval (k:ℚ) = topCoeff (oddPoly ℚ k) (k+1) j := by
  cases j with
  | zero =>
    exact ⟨C 2*X+C 3, linear_nat_degree 2 3, fun k => by simp [topCoeff, odd_top]⟩
  | succ j =>
    obtain ⟨e, hedeg, heval⟩ := even_index (j+1)
    obtain ⟨b, hbdeg, hbval⟩ := even_index j
    obtain ⟨q, hqdeg, hqval⟩ := rising_index (j+1)
    refine ⟨C 2 * (e+(C 2*X+C 2)*b)+q, ?_, ?_⟩
    · apply natDegree_add_le_of_degree_le _ (hqdeg.trans (by omega))
      refine (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le hedeg ?_)
      exact natDegree_mul_le.trans
        ((Nat.add_le_add (linear_nat_degree 2 2) hbdeg).trans (by omega))
    · intro k
      simp only [eval_add, eval_mul, eval_C, eval_X, heval, hbval, hqval]
      rw [oddPoly, mul_assoc, top_add, top_X_mul,
        show (X+2*(k:ℚ[X])+2) = X+C (2*(k:ℚ)+2) by simp [add_assoc, C_ofNat],
        show (2:ℚ[X]) = C 2 from (C_ofNat 2).symm, top_scale, top_linear_next]

end ShevelevCoefficients

/- The shift identity forces each odd index polynomial to vanish at the index -3/2. -/
namespace ShevelevCoefficients

open Polynomial Finset

private noncomputable def evenIndexPoly (i : ℕ) : ℚ[X] := Classical.choose (even_index i)
private noncomputable def oddIndexPoly (i : ℕ) : ℚ[X] := Classical.choose (odd_index i)

private theorem even_index_eval (i k : ℕ) :
    (evenIndexPoly i).eval (k:ℚ) = topCoeff (evenPoly ℚ k) k i :=
  (Classical.choose_spec (even_index i)).2 k

private theorem odd_index_deg (i : ℕ) : (oddIndexPoly i).natDegree ≤ 2*i+1 :=
  (Classical.choose_spec (odd_index i)).1

private theorem odd_index_eval (i k : ℕ) :
    (oddIndexPoly i).eval (k:ℚ) = topCoeff (oddPoly ℚ k) (k+1) i :=
  (Classical.choose_spec (odd_index i)).2 k

private theorem index_identity (j : ℕ) :
    (∑ i ∈ range (j+1), oddIndexPoly i * shift (shiftedChoose (j+1-i) i)) =
      (C 2*X+C 3) * ∑ i ∈ range (j+1), evenIndexPoly i * shiftedChoose (j-i) i := by
  apply rat_poly_ext
  intro k
  have hleft :
    (∑ i ∈ range (j+1), oddIndexPoly i * shift (shiftedChoose (j+1-i) i)).eval (k:ℚ) =
      ∑ i ∈ range (j+1), topCoeff (oddPoly ℚ k) (k+1) i * ((k+1-i).choose (j+1-i) : ℚ) := by
    rw [eval_finsetSum]
    apply sum_congr rfl
    intro i hi
    simp only [eval_mul, eval_shift, ← Nat.cast_succ, odd_index_eval]
    by_cases h : i ≤ k+1
    · rw [shifted_choose_eval _ _ _ h]
    · simp [topCoeff, h]
  have hright := eval_sum_products evenIndexPoly (evenPoly ℚ k) j (j+1) k
    (fun i _ => even_index_eval i k)
  have h := congrArg (fun p : ℚ[X] => topCoeff p (k+1) (j+1)) (difference_identity (R := ℚ) k)
  rw [top_sub, show (2*(k:ℚ[X])+3) = C (2*(k:ℚ)+3) by simp [C_ofNat],
    top_C_mul_next, top_shift _ (odd_deg k) (j+1), sum_range_succ,
    top_shift _ (even_deg k) j] at h
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  rw [hleft, eval_mul, hright]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  linarith [h]

private theorem root_index (j : ℕ) : (oddIndexPoly j).eval (-3/2 : ℚ) = 0 := by
  refine Nat.strong_induction_on j ?_
  intro j ih
  have h := congrArg (fun p : ℚ[X] => p.eval (-3/2 : ℚ)) (index_identity j)
  simp only [eval_finsetSum, eval_mul, eval_add, eval_C, eval_X, eval_shift] at h
  have hc : (2:ℚ)*(-3/2)+3 = 0 := by norm_num
  rw [hc, zero_mul, sum_range_succ] at h
  have hs : (∑ i ∈ range j, (oddIndexPoly i).eval (-3/2 : ℚ) *
        (shiftedChoose (j+1-i) i).eval ((-3/2 : ℚ)+1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [ih i (mem_range.mp hi), zero_mul]
  rw [hs, zero_add, show j+1-j = 1 by omega] at h
  have hlin : (shiftedChoose 1 j).eval ((-3/2 : ℚ)+1) = -1/2 - (j:ℚ) := by
    simp [shiftedChoose, choosePoly, descPochhammer_one, eval_comp]
    <;> ring
  rw [hlin] at h
  exact (mul_eq_zero.mp h).resolve_right (by linarith [Nat.cast_nonneg (α := ℚ) j])

end ShevelevCoefficients

/- Clear the Newton denominators and use the resulting integer polynomial modulo a prime divisor. -/
namespace ShevelevCoefficients

open Polynomial Finset

private theorem cleared_index_poly (f : ℚ[X]) (d : ℕ) (hd : f.natDegree ≤ d)
    (hf : ∀ k : ℕ, ∃ z : ℤ, f.eval (k : ℚ) = (z : ℚ)) :
    ∃ r : ℤ[X], ∀ n : ℤ, ((r.eval n : ℤ) : ℚ) =
      2^d * (d.factorial : ℚ) * f.eval (((n : ℚ)-3)/2) := by
  choose z hz using integral_newton f hf
  let weight (i : ℕ) : ℤ := z i * 2^(d-i) * (d.factorial / i.factorial : ℕ)
  let r : ℤ[X] := ∑ i ∈ range (d+1), C (weight i) *
    ∏ j ∈ range i, (X - C (3+2*(j:ℤ)))
  refine ⟨r, fun n => ?_⟩
  let x : ℚ := ((n:ℚ)-3)/2
  change ((r.eval n : ℤ) : ℚ) = 2^d * (d.factorial : ℚ) * f.eval x
  have hnew := congrArg (fun q : ℚ[X] => q.eval x) (newton_degree f hd)
  simp only [eval_finsetSum, eval_mul, eval_C] at hnew
  rw [hnew, mul_sum]
  simp only [r, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X,
    Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_sub, Int.cast_add, Int.cast_ofNat,
    Int.cast_natCast]
  apply sum_congr rfl
  intro i hi
  have hid : i ≤ d := by have := mem_range.mp hi; omega
  have hprod : (∏ j ∈ range i, ((n:ℚ)-(3+2*(j:ℚ)))) =
      2^i * (descPochhammer ℚ i).eval x := by
    rw [descPochhammer_eval_eq_prod_range]
    have heq : (∏ j ∈ range i, ((n:ℚ)-(3+2*(j:ℚ)))) =
        ∏ j ∈ range i, ((2:ℚ) * (x-(j:ℚ))) := by
      apply prod_congr rfl
      intro j _
      dsimp [x]
      ring
    rw [heq, prod_mul_distrib]
    simp
  rw [hprod, hz]
  simp only [weight, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, choosePoly,
    eval_mul, eval_C]
  have hfact : ((d.factorial / i.factorial : ℕ) : ℚ) * (i.factorial : ℚ) =
      (d.factorial : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hid)
  have hpower : (2:ℚ)^(d-i) * 2^i = 2^d := by rw [← pow_add, Nat.sub_add_cancel hid]
  have hfac0 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  field_simp [hfac0]
  linear_combination
    (z i : ℚ) * (2:ℚ)^(d-i) * 2^i * (descPochhammer ℚ i).eval x * hfact +
    (z i : ℚ) * (d.factorial : ℚ) * (descPochhammer ℚ i).eval x * hpower

private theorem odd_index_integral (i k : ℕ) :
    ∃ z : ℤ, (oddIndexPoly i).eval (k:ℚ) = (z:ℚ) := by
  rw [odd_index_eval]
  by_cases h : i ≤ k+1
  · refine ⟨(oddPoly ℤ k).coeff (k+1-i), ?_⟩
    rw [topCoeff, if_pos h, ← map_odd (Int.castRingHom ℚ), coeff_map]
    rfl
  · exact ⟨0, by simp [topCoeff, h]⟩

private theorem odd_composite_coeff (k : ℕ) (hn : ¬ Nat.Prime (2*k+3)) :
    ∃ j : ℕ, 1 ≤ j ∧ ¬ ∃ z : ℤ, (oddPoly ℚ k).coeff j = ((2*k+3 : ℕ):ℚ)*z := by
  let n := 2*k+3
  change ¬ Nat.Prime n at hn
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (n := n) (by dsimp [n]; omega)
  have hlt : p < n := by
    have hle := Nat.le_of_dvd (show 0 < n by dsimp [n]; omega) hpn
    exact lt_of_le_of_ne hle (fun he => hn (he ▸ hp))
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hpn
    exact (show ¬ 2 ∣ n by dsimp [n]; omega) hpn
  obtain ⟨h, hh⟩ := hp.eq_two_or_odd'.resolve_left hp2
  have hpodd : p = 2*h+1 := hh
  have hh0 : 1 ≤ h := by have := hp.two_le; omega
  have hhk : h ≤ k := by dsimp [n] at hlt; omega
  let f := oddIndexPoly h
  have hdeg : f.natDegree ≤ p := by simpa [f, hpodd] using odd_index_deg h
  obtain ⟨r, hr⟩ := cleared_index_poly f p hdeg (odd_index_integral h)
  have hr0 : r.eval 0 = 0 := by
    have hv := hr 0
    have hf0 : f.eval (-3/2:ℚ) = 0 := root_index h
    rw [show (((0:ℤ):ℚ)-3)/2 = -3/2 by norm_num, hf0, mul_zero] at hv
    exact_mod_cast hv
  have hdiv : (X : ℤ[X]) ∣ r := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    exact hr0
  obtain ⟨s, hs⟩ := hdiv
  have hsval (m : ℤ) : (m:ℚ) * ((s.eval m : ℤ) : ℚ) =
      2^p * (p.factorial:ℚ) * f.eval (((m:ℚ)-3)/2) := by
    simpa [hs] using hr m
  let u : ℕ := 2^p * (p-1).factorial * 4^h * h.factorial
  have hsp : s.eval (p:ℤ) = (u:ℤ) := by
    have hv := hsval (p:ℤ)
    have harg : ((p:ℚ)-3)/2 = ((h-1:ℕ):ℚ) := by
      rw [Nat.cast_sub hh0, hpodd]
      push_cast
      ring
    have hnext : h-1+1 = h := by omega
    have hvalue : f.eval ((h-1:ℕ):ℚ) = 4^h * (h.factorial:ℚ) := by
      change (oddIndexPoly h).eval ((h-1:ℕ):ℚ) = _
      rw [odd_index_eval, hnext, topCoeff, if_pos le_rfl, Nat.sub_self, odd_constant, hnext]
    rw [Int.cast_natCast, harg, hvalue] at hv
    have hfac : (p.factorial:ℚ) = (p:ℚ) * ((p-1).factorial : ℚ) := by
      have he : p-1+1 = p := by have := hp.pos; omega
      exact_mod_cast (show p.factorial = p * (p-1).factorial from
        calc p.factorial = (p-1+1).factorial := congrArg Nat.factorial he.symm
             _ = p * (p-1).factorial := by rw [Nat.factorial_succ, he])
    rw [hfac] at hv
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_natCast]
    apply mul_left_cancel₀ (show (p:ℚ) ≠ 0 by exact_mod_cast hp.ne_zero)
    convert hv using 1 <;> simp [u, Nat.cast_mul, Nat.cast_pow] <;> ring
  have hunit : ¬ p ∣ u := by
    have h2 : ¬ p ∣ 2 := fun hd => hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
    have h4 : ¬ p ∣ 4 := by
      rw [show (4:ℕ)=2*2 by decide, hp.dvd_mul]
      exact fun h => h.elim h2 h2
    have hph : h < p := by omega
    have hpred : p-1 < p := by have := hp.pos; omega
    simp only [u, hp.dvd_mul, hp.dvd_factorial]
    exact fun hh' => hh'.elim (fun hv => hv.elim
      (fun hw => hw.elim (fun ha => h2 (hp.dvd_of_dvd_pow ha)) (Nat.not_le.mpr hpred))
      (fun ha => h4 (hp.dvd_of_dvd_pow ha))) (Nat.not_le.mpr hph)
  refine ⟨k+1-h, by omega, ?_⟩
  rintro ⟨z, hz⟩
  have hv := hsval (n:ℤ)
  dsimp only [f] at hv
  rw [Int.cast_natCast, show ((n:ℚ)-3)/2 = (k:ℚ) by dsimp [n]; push_cast; ring,
    odd_index_eval, topCoeff, if_pos (by omega : h ≤ k+1), hz] at hv
  have hsn : s.eval (n:ℤ) = ((2^p * p.factorial : ℕ):ℤ) * z := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    apply mul_left_cancel₀ (show (n:ℚ) ≠ 0 by exact_mod_cast (show n ≠ 0 by dsimp [n]; omega))
    convert hv using 1 <;> ring
  have hsd : (p:ℤ) ∣ s.eval (n:ℤ) := by
    rw [hsn]
    have hd : p ∣ 2^p * p.factorial := dvd_mul_of_dvd_right (hp.dvd_factorial.mpr le_rfl) _
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _
  have hd : (p:ℤ) ∣ (n:ℤ) - (p:ℤ) :=
    dvd_sub (Int.natCast_dvd_natCast.mpr hpn) dvd_rfl
  have he := hd.trans (sub_dvd_eval_sub (n:ℤ) (p:ℤ) s)
  have hsp' := (dvd_iff_dvd_of_dvd_sub he).mp hsd
  rw [hsp] at hsp'
  exact hunit (Int.natCast_dvd_natCast.mp hsp')

end ShevelevCoefficients

namespace ShevelevCoefficients

open Polynomial OMA.S_oeis_a174531

private theorem registered_comparison (n : ℕ) (he : Even n) (hn : 2 ≤ n) (j : ℕ)
    (hj : j ≤ (n-2)/2) :
    (P n).coeff j ≤ (P (n-1)).coeff j ∧
      ((P n).coeff j = (P (n-1)).coeff j ↔ j=0) := by
  obtain ⟨m, hm⟩ := he
  by_cases h2 : n=2
  · have h0 : j=0 := by omega
    rw [h2, h0]
    norm_num [P]
  · let k := m-2
    have heven : n = 2*(k+1)+2 := by dsimp [k]; omega
    have hodd : n-1 = 2*k+3 := by omega
    rw [hodd, heven, (exact_match (k+1)).1, (exact_match k).2]
    exact comparison_at k j (by omega)

private theorem registered_prime (n : ℕ) (hn : 2 ≤ n) :
    (∀ j : ℕ, 1 ≤ j → ∃ z : ℤ, (P n).coeff j = (n : ℚ)*z) ↔ n.Prime := by
  by_cases he : n % 2 = 0
  · let k := n/2-1
    have hn2 : n=2*k+2 := by dsimp [k]; omega
    rw [hn2, (exact_match k).1]
    by_cases hk : k=0
    · rw [hk]
      norm_num [evenPoly]
      intro j hj
      exact ⟨0, by simp [coeff_one, show j ≠ 0 by omega]⟩
    · have hr : ¬ Nat.Prime (2*k+2) := by
        intro h
        rcases h.eq_two_or_odd with hh | hh <;> omega
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      exact iff_of_false (even_not_multiple k (by omega)) hr
  · let k := n/2-1
    have hn2 : n=2*k+3 := by dsimp [k]; omega
    rw [hn2, (exact_match k).2]
    constructor
    · intro h
      by_contra hp
      obtain ⟨j, hj, hbad⟩ := odd_composite_coeff k hp
      exact hbad (h j hj)
    · intro hp j hj
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using odd_prime_coeff k hp j hj

end ShevelevCoefficients

theorem OMA.solution : type_of% @OMA.S_oeis_a174531.main :=
  ⟨ShevelevCoefficients.registered_comparison, ShevelevCoefficients.registered_prime⟩
