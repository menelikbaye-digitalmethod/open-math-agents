import OMAStatements.S_oeis_a087547

/-!
The integral and the factorial sum satisfy the same first-order recurrence.
The integral uses the derivative of x / (1+x²)^(n+1). The factorial sum
uses telescoping in the summation index. The conjecture is due to Peter Bala
and was proved by Sela Fried and Toufik Mansour.
-/

namespace BalaIntegral
open OMA.S_oeis_a087547 Finset MeasureTheory

private noncomputable def integrand (n : ℕ) (x : ℝ) : ℝ := 1 / (1+x^2)^(n+1)

private noncomputable def J (n : ℕ) : ℝ := ∫ x : ℝ in (0 : ℝ)..1, integrand n x

private theorem int_rec (n : ℕ) :
    (2*(n : ℝ)+2)*J (n+1) - (2*n+1)*J n = 1/(2:ℝ)^(n+1) := by
  let f (x : ℝ) := x / (1+x^2)^(n+1)
  let g (x : ℝ) := (2*(n : ℝ)+2) * integrand (n+1) x - (2*n+1)*integrand n x
  have hp (x : ℝ) : 0 < 1+x^2 := by positivity
  have hderiv (x : ℝ) : HasDerivAt f (g x) x := by
    have hb : HasDerivAt (fun y : ℝ => 1+y^2) (2*x) x := by
      simpa using (hasDerivAt_id x).pow 2 |>.const_add (1:ℝ)
    have hh := (hasDerivAt_id x).div (hb.pow (n+1)) (pow_ne_zero _ (hp x).ne')
    have hval : g x =
        (1 * (1+x^2)^(n+1) - x * ((n+1 : ℕ) * (1+x^2)^n * (2*x))) /
          ((1+x^2)^(n+1))^2 := by
      dsimp [g, integrand]
      push_cast
      simp only [pow_succ]
      have hd : (1+x^2)^n ≠ 0 := pow_ne_zero _ (hp x).ne'
      field_simp
      ring
    have hfun : (id / (fun y : ℝ => 1+y^2)^(n+1)) = f := rfl
    rw [hfun] at hh
    simp only [id_eq, one_mul, Nat.add_sub_cancel] at hh
    rw [hval, one_mul]
    exact hh
  have hc (j : ℕ) : Continuous (integrand j) :=
    continuous_const.div ((continuous_const.add (continuous_id.pow 2)).pow _) (fun x => pow_ne_zero _ (hp x).ne')
  have hgc : Continuous g :=
    ((hc (n+1)).const_mul _).sub ((hc n).const_mul _)
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hgc.intervalIntegrable (μ := volume) (0:ℝ) 1)
  change (∫ x : ℝ in (0 : ℝ)..1,
    (2*(n : ℝ)+2)*integrand (n+1) x - (2*n+1)*integrand n x) = f 1 - f 0 at hI
  rw [intervalIntegral.integral_sub
    (((hc (n+1)).const_mul _).intervalIntegrable _ _)
    (((hc n).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hI
  norm_num [J,f] at hI ⊢
  exact hI

private theorem a_zero' : a 0 = 0 := by
  norm_num [a, integral_one_div_one_add_sq, Real.arctan_one]
  ring

private theorem a_rec (n : ℕ) :
    a (n+1) = (2*(n:ℝ)+1)*a n + n.factorial := by
  change ((n+1).factorial : ℝ) * 2^(n+1+1) * J (n+1) -
    Real.pi * ((2*(n+1)).factorial : ℝ) / (2^(n+1+1) * (n+1).factorial) =
    (2*(n:ℝ)+1)*((n.factorial : ℝ)*2^(n+1)*J n -
      Real.pi * ((2*n).factorial : ℝ) / (2^(n+1)*n.factorial)) + n.factorial
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hd : (2:ℝ)^n ≠ 0 := by positivity
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have h := int_rec n
  have hmul := congrArg (fun r : ℝ => (n.factorial : ℝ)*2^(n+1)*r) h
  have he : 2*(n+1) = (2*n+1)+1 := by omega
  rw [he, Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n), Nat.factorial_succ n]
  push_cast
  simp only [pow_succ] at hmul ⊢
  have hbase : (n.factorial : ℝ) * ((2:ℝ)^n*2) *
      (1 / ((2:ℝ)^n*2)) = n.factorial := by field_simp
  rw [hbase] at hmul
  have hcorrect :
      Real.pi * (((2*(n:ℝ)+1)+1)*((2*(n:ℝ)+1)*((2*n).factorial : ℝ))) /
        (((2:ℝ)^n*2*2)*((n+1 : ℝ)*n.factorial)) =
      (2*(n:ℝ)+1) * (Real.pi * ((2*n).factorial : ℝ) /
        (((2:ℝ)^n*2)*n.factorial)) := by
    field_simp
    ring
  rw [hcorrect]
  linear_combination hmul

end BalaIntegral


namespace BalaIntegral
open Finset

private noncomputable def W (n k : ℕ) : ℝ :=
  2^k * k.factorial * (n+k+1).factorial / (2*k+1).factorial

private theorem W_next (n k : ℕ) : W (n+1) k = ((n:ℝ)+k+2)*W n k := by
  have h : n+1+k+1 = (n+k+1)+1 := by omega
  rw [W,W,h,Nat.factorial_succ]
  push_cast
  ring

private theorem W_shift (n k : ℕ) :
    (2*(k:ℝ)+3)*W n (k+1) = ((n:ℝ)+k+2)*W n k := by
  have h : n+(k+1)+1 = (n+k+1)+1 := by omega
  have h' : 2*(k+1)+1 = ((2*k+1)+1)+1 := by omega
  have hf : ((2*k+1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hk : (k:ℝ)+1 ≠ 0 := by positivity
  have hk' : 2*(k:ℝ)+3 ≠ 0 := by positivity
  rw [W,W,h,h',Nat.factorial_succ (n+k+1),Nat.factorial_succ k,
    Nat.factorial_succ ((2*k+1)+1),Nat.factorial_succ (2*k+1),pow_succ]
  push_cast
  field_simp
  ring

private noncomputable def V (n k : ℕ) : ℝ := (2*(k:ℝ)+1)*W n k

private noncomputable def S (n : ℕ) : ℝ := ∑ k ∈ range (n+1), W n k

private theorem S_rec (n : ℕ) : S (n+1) = (2*(n:ℝ)+3)*S n + (n+1).factorial := by
  have H (k : ℕ) : W (n+1) k = (2*(n:ℝ)+3)*W n k -
      (V n (k+1)-V n k) := by
    unfold V
    push_cast
    rw [show 2*((k:ℝ)+1)+1 = 2*(k:ℝ)+3 by ring,W_shift,W_next]
    ring
  have hbd : W (n+1) (n+1) = V n (n+1) := by
    rw [W_next,V]
    push_cast
    ring
  have h0 : V n 0 = (n+1).factorial := by simp [V,W]
  unfold S
  rw [sum_range_succ, hbd]
  have hsum : (∑ k ∈ range (n+1), W (n+1) k) =
      ∑ k ∈ range (n+1), ((2*(n:ℝ)+3)*W n k - (V n (k+1)-V n k)) :=
    sum_congr rfl (fun k _ => H k)
  rw [hsum, sum_sub_distrib, ← mul_sum, sum_range_sub (V n), h0]
  ring

end BalaIntegral

open OMA.S_oeis_a087547 BalaIntegral in
theorem OMA.solution : type_of% @OMA.S_oeis_a087547.main := by
  have h : ∀ n : ℕ, a (n+1) = S n := by
    intro n
    induction n with
    | zero => rw [a_rec 0, a_zero']; norm_num [S,W]
    | succ n ih =>
      rw [a_rec (n+1), S_rec, ih]
      push_cast
      ring
  exact h
