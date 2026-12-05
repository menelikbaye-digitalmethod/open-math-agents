import OMAStatements.S_oeis_a344502
import Mathlib

open Polynomial OMA.S_oeis_a344502
open scoped Polynomial
namespace MotzkinProof
noncomputable section

def W : ℚ[X] := 1+X+X^2
def B : ℚ[X] := W*(1+X)

lemma euler_coeff (q : ℚ[X]) (m : ℕ) :
    (X*q.derivative).coeff m = (m : ℚ)*q.coeff m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [show X*q.derivative = q.derivative*X^1 by simp [mul_comm],
      coeff_mul_X_pow, coeff_derivative]
    push_cast
    ring

lemma ballot (n k : ℕ) (hk : k≤n) :
    ((1-X^2)*W^n).coeff (n-k) =
    ((k+1 : ℕ) : ℚ) * (W^(n+1)).coeff (n-k) / (n+1 : ℕ) := by
  have id : C (n+1 : ℚ)*((1-X^2)*W^n) =
       C (n+1 : ℚ)* W^(n+1) - X*(W^(n+1)).derivative := by
    rw [derivative_pow_succ,pow_succ W n]
    have dw : W.derivative = 1+2*X := by simp [W,derivative_pow, map_ofNat]
    rw [dw]
    conv_lhs => rw [show (1-X^2 : ℚ[X])=W-X*(1+2*X) by unfold W; ring]
    ring
  have e := congrArg (fun q : ℚ[X] => q.coeff (n-k)) id
  simp only [coeff_C_mul,coeff_sub,euler_coeff,Nat.cast_sub hk] at e
  push_cast
  apply (eq_div_iff (by positivity)).2
  linear_combination e

lemma w_coeff (n m : ℕ) (hm : m≤n) :
    (W^n).coeff m = ∑ j ∈ Finset.range (m/2+1),
      (n.choose j : ℚ) * ((n-j).choose (m-2*j) : ℚ) := by
  rw [show W = X^2+(1+X) by unfold W; ring, add_pow]
  simp only [finsetSum_coeff]
  trans ∑ j ∈ Finset.range (m/2+1),
      ((X^2)^j * (1+X : ℚ[X])^(n-j) * (n.choose j : ℚ[X])).coeff m
  · symm
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_range] at *
      omega
    · intro j hj h
      have hs : ¬2*j ≤ m := by simp only [Finset.mem_range] at h; omega
      rw [←pow_mul,←C_eq_natCast,coeff_mul_C,coeff_X_pow_mul',if_neg hs]
      simp
  apply Finset.sum_congr rfl
  intro j hj
  have hs : 2*j ≤ m := by simp only [Finset.mem_range] at hj; omega
  rw [←pow_mul,←C_eq_natCast,coeff_mul_C,coeff_X_pow_mul',if_pos hs,coeff_one_add_X_pow]
  ring


lemma term_factorial (n k j : ℕ) (hk:k≤n) (hj:2*j≤n-k) :
    ((k+1 : ℕ) : ℚ) * n.factorial /
        ((j.factorial : ℚ) * (k+j+1).factorial * (n-k-2*j).factorial) =
    ((k+1 : ℕ) : ℚ)*((n+1).choose j : ℚ) *
      (((n+1-j).choose (n-k-2*j)) : ℚ) / (n+1 : ℕ) := by
  rw [Nat.cast_choose ℚ (show j≤n+1 by omega),
      Nat.cast_choose ℚ (show n-k-2*j≤n+1-j by omega),
      show n+1-j-(n-k-2*j)=k+j+1 by omega, Nat.factorial_succ n]
  push_cast
  have jpos : (j.factorial : ℚ) ≠ 0 := by positivity
  have hpos : ((k+j+1).factorial : ℚ) ≠ 0 := by positivity
  have tpos : ((n-k-2*j).factorial : ℚ) ≠ 0 := by positivity
  have upos : ((n+1-j).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma row_value (n k : ℕ) (hk : k≤n) :
    (∑ j ∈ Finset.range ((n-k)/2+1),
      ((k+1 : ℕ) : ℚ) * n.factorial /
        ((j.factorial : ℚ) * (k+j+1).factorial * (n-k-2*j).factorial)) =
    ((1-X^2)*W^n).coeff (n-k) := by
  rw [ballot n k hk, w_coeff (n+1) (n-k) (by omega),
    Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have h := term_factorial n k j hk (by simp only [Finset.mem_range] at hj; omega)
  simpa only [mul_assoc] using h

lemma a_coeff (n : ℕ) : a n = ((1-X^2)*B^n).coeff n := by
  let q : ℚ[X] := (1-X^2)*W^n
  have identity : (1-X^2)*B^n = q*(X+1)^n := by
    simp only [B,mul_pow,q]
    rw [add_comm X 1]
    ring
  rw [identity, add_pow, Finset.mul_sum, finsetSum_coeff]
  unfold a
  apply Finset.sum_congr rfl
  intro k hk
  have h : k≤n := by simpa using hk
  rw [row_value n k h]
  simp only [one_pow,mul_one,←C_eq_natCast]
  rw [←mul_assoc,coeff_mul_C,coeff_mul_X_pow',if_pos h]
  unfold q
  ring

def certificate (n : ℚ) : ℚ[X] :=
  C (n*(n*(n*(24280*n + 304644) + 1252580) + 1697244) + 77220) * X^0 +
  C (n*(n*(n*(-112852*n - 1447110) - 7102900) - 15988956) - 13746424) * X^1 +
  C (n*(n*(n*(-137132*n - 1743888) - 8501218) - 18945346) - 15401152) * X^2 +
  C (n*(n*(n*(231774*n + 3172362) + 15873828) + 34422688) + 29086108) * X^3 +
  C (n*(n*(n*(505697*n + 6955322) + 35760531) + 81423374) + 71510600) * X^4 +
  C (n*(n*(n*(162526*n + 2770750) + 17894838) + 50687158) + 54455992) * X^5 +
  C (n*(n*(n*(-347445*n - 3843286) - 13618967) - 14712434) + 3708932) * X^6 +
  C (n*(n*(n*(-431402*n - 5352823) - 23850459) - 45032594) - 29801008) * X^7 +
  C (n*(n*(n*(-130380*n - 1867762) - 10243220) - 25699774) - 24779136) * X^8 +
  C (n*(n*(n*(137814*n + 1496873) + 4999631) + 3682578) - 4696308) * X^9 +
  C (n*(n*(n*(84980*n + 975204) + 3699900) + 4688252) + 212784) * X^10 +
  C (n*(n*(n*(12140*n + 140182) + 534668) + 680442) + 30888) * X^11

def residuePoly (n : ℚ) : ℚ[X] :=
  (1-X^2)*(C (p 0 (n+4))*B^4 + C (p 1 (n+4))*X*B^3 +
    C (p 2 (n+4))*X^2*B^2 + C (p 3 (n+4))*X^3*B + C (p 4 (n+4))*X^4)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma certificate_identity (n : ℚ) :
    C ((n+3)*(n+4)) * residuePoly n =
      X*B*(certificate n).derivative + (C (n+1)*X*B.derivative - C (n+4)*B)*certificate n := by
  simp only [residuePoly, p, certificate, B, W, derivative_mul, derivative_C, derivative_ofNat, C_eq_natCast,
    derivative_one, derivative_X, derivative_X_pow, map_mul, map_add, map_sub, map_neg,
    map_pow, map_ofNat, map_one, zero_mul, mul_zero, zero_add, add_zero]
  ring

def weighted (n j : ℕ) : ℚ[X] :=
  C (p j (n+4 : ℚ)) * (((1-X^2) * B^(n+(4-j))) * X^j)

lemma window (n : ℕ) :
    B^n * residuePoly n = ∑ j ∈ Finset.range 5, weighted n j := by
  simp only [residuePoly,weighted,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add, Nat.reduceSub, pow_add, pow_zero, pow_one]
  ring

lemma weighted_coeff (n j : ℕ) (hj : j≤4) :
    (weighted n j).coeff (n+4) = p j (n+4 : ℚ) * a (n+4-j) := by
  rw [weighted,coeff_C_mul,coeff_mul_X_pow',if_pos (by omega),a_coeff,
      show n+4-j = n+(4-j) by omega]

lemma finishes (n : ℕ) : ∑ j ∈ Finset.range 5, p j (n+4 : ℚ) * a (n+4-j) = 0 := by
  have polyId : C ((n+3 : ℚ)*(n+4)) * (∑ j ∈ Finset.range 5, weighted n j) =
      X*(certificate n * B^(n+1)).derivative -
      C (n+4 : ℚ)*(certificate n * B^(n+1)) := by
    rw [←window]
    calc C ((n+3 : ℚ)*(n+4))*(B^n*residuePoly n) =
         B^n*(C ((n+3 : ℚ)*(n+4))*residuePoly n) := by ring
      _ = _ := by rw [certificate_identity,derivative_mul,derivative_pow_succ,pow_succ B n]; ring
  have h := congrArg (fun z : ℚ[X] => z.coeff (n+4)) polyId
  simp only [coeff_C_mul,coeff_sub,finsetSum_coeff,euler_coeff,Nat.cast_add,Nat.cast_ofNat,
      sub_self] at h
  have h0 := (mul_eq_zero.mp h).resolve_left (by positivity)
  calc ∑ j ∈ Finset.range 5, p j (n+4 : ℚ) * a (n+4-j) =
       ∑ j ∈ Finset.range 5, (weighted n j).coeff (n+4) := by
           apply Finset.sum_congr rfl
           intro j hj
           exact (weighted_coeff n j (by simp only [Finset.mem_range] at hj; omega)).symm
    _ = 0 := h0

theorem all (n : ℕ) (hn:4≤n) : ∑ j ∈ Finset.range 5, p j n * a (n-j) = 0 := by
  obtain ⟨k,hk⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
  subst n
  simpa only [Nat.cast_add,Nat.cast_ofNat] using finishes k



end
end MotzkinProof

theorem OMA.solution : type_of% @OMA.S_oeis_a344502.main := MotzkinProof.all
