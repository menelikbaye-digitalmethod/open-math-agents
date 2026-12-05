import OMAStatements.S_oeis_a133135
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Euler polynomials from their defining translation identity

Twice the averaging operator sends p(x) to p(x+1)+p(x).
It preserves degree over the rationals. Its inverse on the monomials
gives the Euler polynomials, with reflection and parity obtained by
uniqueness of this identity.
-/

namespace Conjectures.EulerTriangle
open Polynomial Finset
noncomputable section

abbrev Poly := ℚ[X]
def twice (p : Poly) := p.comp (X+1)+p

theorem twice_add (p q : Poly) : twice (p+q)=twice p+twice q := by simp [twice,add_comp]; ring
theorem twice_sub (p q : Poly) : twice (p-q)=twice p-twice q := by simp [twice,sub_comp]; ring
theorem twice_scale (a : ℚ) (p : Poly) : twice (C a*p)=C a*twice p := by
  simp [twice,mul_comp,mul_add]
theorem twice_sum {ι : Type*} (s : Finset ι) (f : ι → Poly) :
    twice (∑ j∈s,f j)=∑ j∈s,twice (f j) := by simp [twice,sum_add_distrib]

theorem shift_top (p : Poly) :
    (p.comp (X+1)).coeff p.natDegree=p.leadingCoeff := by
  have a : (X+1 : Poly).natDegree=1 := by simpa using (natDegree_X_add_C (1:ℚ))
  have b : (X+1 : Poly).leadingCoeff=1 := by simpa using (monic_X_add_C (1:ℚ)).leadingCoeff
  have e := leadingCoeff_comp (p:=p) (q:=(X+1 : Poly)) (by omega : (X+1 : Poly).natDegree≠0)
  rw [b,one_pow,mul_one,←coeff_natDegree,natDegree_comp,a,mul_one] at e
  exact e

theorem twice_inj : Function.Injective twice := by
  intro p q h
  have z : twice (p-q)=0 := by rw [twice_sub,h,sub_self]
  have e := congrArg (fun r : Poly => r.coeff (p-q).natDegree) z
  change ((p-q).comp (X+1)+(p-q)).coeff _=(0:Poly).coeff _ at e
  rw [coeff_add,shift_top,coeff_natDegree,coeff_zero] at e
  exact sub_eq_zero.mp (leadingCoeff_eq_zero.mp (by linarith))

def euler (n : ℕ) : Poly :=
  X^n-C (1/2:ℚ)*∑ j : Fin n,C (n.choose j:ℚ)*euler j
termination_by n

theorem shift_power (n : ℕ) : ((X+1 : Poly)^n)=
    X^n+∑ j : Fin n,C (n.choose j:ℚ)*(X:Poly)^j.val := by
  rw [Fin.sum_univ_eq_sum_range (fun j => C (n.choose j:ℚ)*(X:Poly)^j)]
  have a := add_pow (X:Poly) 1 n
  rw [sum_range_succ] at a
  simpa [mul_comm,add_comm] using a

theorem euler_eq (n : ℕ) : twice (euler n)=2*(X:Poly)^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [euler,twice_sub,twice_scale,twice_sum]
    simp only [twice_scale,ih _ (Fin.isLt _)]
    have e : (∑ j : Fin n, C (n.choose j:ℚ)*(2*X^j.val))=
        (2:Poly)*∑ j : Fin n,C (n.choose j:ℚ)*X^j.val := by
      rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    rw [e]
    unfold twice
    rw [pow_comp,X_comp,shift_power]
    have half : (C (1/2:ℚ):Poly)*2=1 := by
      rw [show (2:Poly)=C (2:ℚ) from (C_ofNat 2).symm,←C_mul]
      norm_num
    linear_combination -(∑ j : Fin n,C (n.choose j:ℚ)*(X:Poly)^j.val)*half

theorem euler_reflect (n : ℕ) : (euler n).comp (1-X)=C ((-1:ℚ)^n)*euler n := by
  apply twice_inj
  rw [twice_scale,euler_eq]
  have e := congrArg (fun r : Poly => r.comp (-X)) (euler_eq n)
  simp only [twice,add_comp,comp_assoc,X_comp,one_comp,mul_comp,pow_comp,
    neg_comp,add_comm (-X:Poly) 1,←sub_eq_add_neg,ofNat_comp] at e
  unfold twice
  rw [comp_assoc,sub_comp,one_comp,X_comp,show (1-(X+1):Poly)= -X by ring,add_comm]
  convert e using 1
  simp only [neg_eq_neg_one_mul (X:Poly),mul_pow,map_pow,map_neg,map_one]
  ring

theorem mirror_identity (n : ℕ) :
    C ((-1:ℚ)^n)*(euler n).comp (-X)+euler n=2*(X:Poly)^n := by
  have h := congrArg (fun r : Poly => r.comp (-X)) (euler_reflect n)
  simp only [comp_assoc,sub_comp,one_comp,X_comp,sub_neg_eq_add,mul_comp,C_comp] at h
  rw [←h,add_comm (1:Poly) X]
  exact euler_eq n

end
end Conjectures.EulerTriangle

/-! # Parity and integrality for Euler polynomial coefficients

Averaging (x(x−1))ᵐ at x and x+1 gives a monic polynomial in x²
with integer coefficients. Triangular elimination in this family
constructs each even-indexed Euler polynomial over the integers.
-/

namespace Conjectures.EulerTriangle
open Polynomial Finset
noncomputable section

theorem euler_coeff_bound (n k : ℕ) (h : n<k) : (euler n).coeff k=0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [euler,coeff_sub,coeff_X_pow,if_neg (by omega),coeff_C_mul,finsetSum_coeff]
    simp only [coeff_C_mul]
    have z (j : Fin n) : (euler j.val).coeff k=0 := ih j.val j.isLt (by omega)
    simp [z]

theorem coeff_parity (n k : ℕ) (h : n%2=k%2) :
    (euler n).coeff k=if k=n then 1 else 0 := by
  have e := congrArg (fun p : Poly => p.coeff k) (mirror_identity n)
  have neg : (-X:Poly)=C (-1:ℚ)*X := by simp
  simp only [coeff_add,coeff_C_mul,neg,comp_C_mul_X_coeff] at e
  rw [show (2:Poly)=C (2:ℚ) from (C_ofNat 2).symm,coeff_C_mul,coeff_X_pow] at e
  by_cases he : Even n
  · have hk : Even k := Nat.even_iff.mpr (by have := Nat.even_iff.mp he; omega)
    rw [he.neg_one_pow,hk.neg_one_pow] at e
    split <;> split at e <;> first | omega | linarith
  · have hn : Odd n := Nat.odd_iff.mpr (by rw [Nat.even_iff] at he; omega)
    have hk : Odd k := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hn; omega)
    rw [hn.neg_one_pow,hk.neg_one_pow] at e
    split <;> split at e <;> first | omega | linarith

theorem euler_top (n : ℕ) : (euler n).coeff n=1 := by simp [coeff_parity n n rfl]

def integerPolys : Subring Poly := (mapRingHom (Int.castRingHom ℚ)).range
theorem integer_coeff {p : Poly} (h : p∈integerPolys) (k : ℕ) : ∃ z : ℤ, (z:ℚ)=p.coeff k := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨q.coeff k,by simp⟩

private def term (n j : ℕ) : Poly :=
  if Even (n-j) then C (n.choose j:ℚ)*X^(n+j) else 0
private def quad (n : ℕ) : Poly := (X*(X-1))^n

private theorem binom (n : ℕ) (c : ℚ) : ((X+C c:Poly)^n)=
    ∑ j∈range (n+1), C ((n.choose j:ℚ)*c^(n-j))*X^j := by
  rw [add_pow]
  apply sum_congr rfl
  intro j _
  simp only [map_mul,map_pow,C_eq_natCast]
  ring

private theorem quad_twice (n : ℕ) :
    twice (quad n)=2*((X:Poly)^(2*n)+∑ j : Fin n,term n j) := by
  have eq : twice (quad n)=X^n*((X+C (1:ℚ))^n+(X+C (-1:ℚ))^n) := by
    change (((X*(X-1):Poly)^n).comp (X+1)+(X*(X-1))^n)=_
    rw [pow_comp,mul_comp,X_comp,sub_comp,X_comp,one_comp,add_sub_cancel_right]
    simp only [C_1,map_neg,mul_pow,sub_eq_add_neg]
    ring
  rw [eq,binom,binom,←sum_add_distrib,mul_sum]
  have single (j : ℕ) :
      X^n*(C ((n.choose j:ℚ)*1^(n-j))*X^j+C ((n.choose j:ℚ)*(-1)^(n-j))*X^j)=2*term n j := by
    by_cases h : Even (n-j)
    · simp only [h.neg_one_pow,one_pow,mul_one,term,h,if_true,pow_add]; ring
    · have o : Odd (n-j) := Nat.odd_iff.mpr (by rw [Nat.even_iff] at h; omega)
      simp only [o.neg_one_pow,one_pow,mul_one,mul_neg_one,map_neg,term,h,if_false]; ring
  simp_rw [single]
  rw [←mul_sum,sum_range_succ,Fin.sum_univ_eq_sum_range]
  simp [term,two_mul,add_comm]

theorem even_integral (n : ℕ) : euler (2*n)∈integerPolys := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let correction := ∑ j : Fin n, (if Even (n-j.val) then
      C (n.choose j.val:ℚ)*euler (n+j.val) else 0)
    have hc : ∀ j : Fin n, (if Even (n-j.val) then C (n.choose j.val:ℚ)*euler (n+j.val) else 0)∈integerPolys := by
      intro j
      split
      next he =>
        apply integerPolys.mul_mem
        · exact ⟨C (n.choose j:ℤ),by simp⟩
        · have par := Nat.even_iff.mp he
          have hj := j.isLt
          have e : n+j.val=2*((n+j.val)/2) := by omega
          rw [e]
          exact ih ((n+j.val)/2) (by omega)
      next => exact integerPolys.zero_mem
    have hcor : twice correction=2*∑ j : Fin n,term n j.val := by
      rw [show twice correction=∑ j : Fin n,twice (if Even (n-j.val) then C (n.choose j.val:ℚ)*euler (n+j.val) else 0) from twice_sum _ _,mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases h : Even (n-j.val)
      · rw [if_pos h,twice_scale,euler_eq,term,if_pos h]; ring
      · simp [h,term,twice]
    have eq : euler (2*n)=quad n-correction := by
      apply twice_inj
      rw [euler_eq,twice_sub,quad_twice,hcor]; ring
    rw [eq]
    apply integerPolys.sub_mem
    · exact ⟨(X*(X-1):ℤ[X])^n,by simp [quad]⟩
    · exact integerPolys.sum_mem (fun j _ => hc j)

end
end Conjectures.EulerTriangle

/-! # Inverting the triangle of polynomial coefficients

The source polynomials Pₙ are the images of the monomials under a
linear change of basis. The inverse rows satisfy Q₀ = 1 and
Qₙ₊₁ + Qₙ = x Eₙ(x). Truncating at any finite size gives an ordinary
square matrix with both inverse identities.
-/

namespace Conjectures.EulerTriangle
open Polynomial Finset Matrix
open scoped BigOperators
noncomputable section

def original : ℕ → Poly
  | 0 => 1
  | n+1 => C (1/2:ℚ)*(1+X)*((1+X)^n+X^n)

def row : ℕ → Poly
  | 0 => 1
  | n+1 => X*euler n-row n

def transform (p : Poly) : Poly := C (p.coeff 0)+C (1/2:ℚ)*(1+X)*twice (divX p)
def transHom : Poly →+ Poly where
  toFun := transform
  map_zero' := by simp [transform,twice]
  map_add' p q := by simp [transform,divX_add,twice,add_comp,mul_add]; ring

theorem transform_scale (c : ℚ) (p : Poly) : transform (C c*p)=C c*transform p := by
  simp only [transform,coeff_C_mul,map_mul,divX_C_mul,twice_scale]; ring

theorem transform_power (n : ℕ) : transform (X^n)=original n := by
  cases n with
  | zero => simp [transform,original,twice]
  | succ n => simp [transform,original,coeff_X_pow,divX_X_pow,twice,pow_comp,add_comm X (1:Poly)]

theorem inverse_row (n : ℕ) : transform (row n)=X^n := by
  induction n with
  | zero => simpa [row,original] using transform_power 0
  | succ n ih =>
    rw [row,show transform (X*euler n-row n)=transform (X*euler n)-transform (row n)
      from map_sub transHom _ _,ih]
    have div : divX (X*euler n)=euler n := by ext j; simp
    simp only [transform,coeff_X_mul_zero,C_0,zero_add,div,euler_eq]
    have h : (C (1/2:ℚ):Poly)*2=1 := by rw [←C_ofNat,←C_mul]; norm_num
    rw [show C (1/2:ℚ)*(1+X)*(2*X^n)=(C (1/2:ℚ)*2)*((1+X)*X^n) by ring,h,one_mul,pow_succ]
    ring

theorem row_bound {n k : ℕ} (h : n<k) : (row n).coeff k=0 := by
  induction n generalizing k with
  | zero => simp [row,coeff_one,show k≠0 by omega]
  | succ n ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
    rw [row,coeff_sub,coeff_X_mul,euler_coeff_bound n j (by omega),ih (by omega),sub_zero]

theorem row_top (n : ℕ) : (row n).coeff n=1 := by
  cases n with
  | zero => simp [row]
  | succ n => rw [row,coeff_sub,coeff_X_mul,euler_top,row_bound (by omega),sub_zero]

theorem row_degree (n : ℕ) : (row n).natDegree≤n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k h => row_bound h

def origMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := fun i j => (original i).coeff j
def invMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := fun i j => (row i).coeff j

theorem both_products (N : ℕ) : invMatrix N*origMatrix N=1 ∧ origMatrix N*invMatrix N=1 := by
  have eq : invMatrix N*origMatrix N=1 := by
    ext i j
    have exp := (row i).as_sum_range_C_mul_X_pow' (lt_of_le_of_lt (row_degree _) i.isLt)
    have h := congrArg transHom exp
    rw [map_sum] at h
    change transform (row i)=∑ k∈range N, transform (C ((row i).coeff k)*X^k) at h
    simp only [inverse_row,transform_scale,transform_power] at h
    have e := congrArg (fun p : Poly => p.coeff j) h.symm
    simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow] at e
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ k : Fin N,(row i.val).coeff k.val*(original k.val).coeff j.val)=_
    rw [Fin.sum_univ_eq_sum_range (fun k => (row i.val).coeff k*(original k).coeff j.val)]
    simpa only [Fin.ext_iff,eq_comm] using e
  exact ⟨eq,mul_eq_one_comm.mp eq⟩

theorem matrix_inverse (N : ℕ) : (origMatrix N)⁻¹=invMatrix N := Matrix.inv_eq_left_inv (both_products N).1

end
end Conjectures.EulerTriangle

/-! # Paired entries, integer columns, and paired row sums -/

namespace Conjectures.EulerTriangle
open Polynomial Finset Matrix
noncomputable section

theorem row_pair {n k : ℕ} (hk : k≤n) (h : n%2≠k%2) :
    (row (n+1)).coeff k= -(row n).coeff k := by
  rw [row,coeff_sub]
  cases k with
  | zero => simp
  | succ j =>
    rw [coeff_X_mul,coeff_parity n j (by omega),if_neg (by omega),zero_sub]

theorem even_column (n j : ℕ) : ∃ z : ℤ, (z:ℚ)=(row n).coeff (2*j) := by
  induction n with
  | zero =>
    exact integer_coeff (p:=row 0) (show (1:Poly)∈integerPolys from integerPolys.one_mem) _
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    have h : ∃ b : ℤ, (b:ℚ)=(X*euler n).coeff (2*j) := by
      obtain ⟨m,hm⟩|⟨m,hm⟩ := Nat.even_or_odd n
      · rw [show n=2*m by omega]
        apply integer_coeff (integerPolys.mul_mem _ (even_integral m))
        exact ⟨X,by simp⟩
      · cases j with
        | zero => exact ⟨0,by simp⟩
        | succ j =>
          rw [show 2*(j+1)=2*j+1+1 by omega,coeff_X_mul,coeff_parity n (2*j+1) (by omega)]
          split
          · exact ⟨1,by norm_num⟩
          · exact ⟨0,by norm_num⟩
    obtain ⟨b,hb⟩ := h
    exact ⟨b-a,by rw [Int.cast_sub,ha,hb,row,coeff_sub]⟩

theorem euler_subdiagonal (n : ℕ) : (euler (n+1)).coeff n= -((n+1:ℕ):ℚ)/2 := by
  rw [euler,coeff_sub,coeff_X_pow,if_neg (by omega),coeff_C_mul,finsetSum_coeff]
  simp only [coeff_C_mul]
  rw [Finset.sum_eq_single (⟨n,by omega⟩ : Fin (n+1))]
  · simp [euler_top,Nat.choose_succ_self_right]; ring
  · intro j _ hj
    have h : j.val<n := by
      have := j.isLt
      have ne : j.val≠n := fun e => hj (Fin.ext e)
      omega
    rw [euler_coeff_bound _ _ h,mul_zero]
  · simp

theorem next_row_entry (k : ℕ) : (row (k+2)).coeff (k+1)= -((k:ℚ)+3)/2 := by
  rw [row,coeff_sub,coeff_X_mul,euler_subdiagonal,row_top]
  push_cast; ring

theorem odd_has_fraction (j : ℕ) : ¬∃ z : ℤ, (z:ℚ)=(row (2*j+2)).coeff (2*j+1) := by
  rintro ⟨z,h⟩
  rw [next_row_entry] at h
  have e : 2*(z:ℚ)= -((2*j:ℕ):ℚ)-3 := by linarith
  have e' : 2*z= -((2*j:ℕ):ℤ)-3 := by exact_mod_cast e
  omega

theorem sum_pair (j : ℕ) (hj : 0<j) : (row (2*j+1)).eval 1= -(row (2*j)).eval 1 := by
  rw [row,eval_sub,eval_mul,eval_X,one_mul]
  have e := congrArg (Polynomial.eval (0:ℚ)) (euler_reflect (2*j))
  have ev : Even (2*j) := ⟨j,by omega⟩
  simp only [eval_comp,eval_sub,eval_one,eval_X,sub_zero,eval_mul,eval_C,ev.neg_one_pow,
    one_mul,eval_zero] at e
  rw [e,←coeff_zero_eq_eval_zero,coeff_parity (2*j) 0 (by omega),if_neg (by omega),zero_sub]

theorem eval_row_sum {n N : ℕ} (h : n<N) :
    (∑ j : Fin N,(row n).coeff j.val)=(row n).eval 1 := by
  have e := congrArg (Polynomial.eval (1:ℚ))
    ((row n).as_sum_range_C_mul_X_pow' (lt_of_le_of_lt (row_degree n) h))
  rw [Fin.sum_univ_eq_sum_range]
  simpa [eval_finsetSum] using e.symm

end
end Conjectures.EulerTriangle

/-! # Exact entries witnessing the two indexing and integrality exceptions

The scalar recurrence evaluates coefficients of the very same inverse
polynomials. Small rational certificates thus avoid inverting a
matrix with noncomputable polynomial operations inside the kernel.
-/

namespace Conjectures.EulerTriangle
open Polynomial Finset

def scalarE (n k : ℕ) : ℚ :=
  (if k=n then 1 else 0)-(1/2:ℚ)*∑ j : Fin n, (n.choose j:ℚ)*scalarE j k
termination_by n

theorem scalar_eq (n k : ℕ) : scalarE n k=(euler n).coeff k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [scalarE,euler,coeff_sub,coeff_X_pow,coeff_C_mul,finsetSum_coeff]
    simp only [coeff_C_mul,ih _ (Fin.isLt _)]

def entry : ℕ → ℕ → ℚ
  | 0,k => if k=0 then 1 else 0
  | n+1,0 => -entry n 0
  | n+1,k+1 => scalarE n k-entry n (k+1)

theorem entry_eq (n k : ℕ) : entry n k=(row n).coeff k := by
  induction n generalizing k with
  | zero => simp [entry,row,coeff_one]
  | succ n ih =>
    cases k <;> simp [entry,row,coeff_sub,scalar_eq,ih]

set_option maxRecDepth 8000 in
theorem explicit_values : (row 10).coeff 3=66 ∧ (row 2).coeff 2=1 ∧ (row 3).coeff 2= -2 := by
  rw [←entry_eq,←entry_eq,←entry_eq]
  decide +kernel

end Conjectures.EulerTriangle

/-! # Inverting the even Euler coefficient triangle

Compress p by adding its coefficients in positions 2k and 2k+1.
For an even Euler polynomial this retains the odd coefficients below
its leading term, exactly the row of A060083. Multiplication by x(x−1)
makes the compressed coefficients telescope. The resulting inverse
is the entire even-row, even-column submatrix of the Curtz inverse.
-/

namespace Conjectures.EulerTriangle
open Polynomial Finset Matrix
noncomputable section

def compressed (p : Poly) (k : ℕ) := p.coeff (2*k)+p.coeff (2*k+1)
def step (j : ℕ) : Poly := X*(X-1)*euler (2*j)
def delta (j : ℕ) : Poly := X^(2*j+2)+X^(2*j+1)-X*euler (2*j)
def H (n : ℕ) : Poly := 1+∑ j∈range n,step j
def D (n : ℕ) : Poly := 1+∑ j∈range n,delta j

theorem twice_step (j : ℕ) : twice (step j)=2*delta j := by
  have h := euler_eq (2*j)
  unfold twice at h
  simp only [twice,step,mul_comp,X_comp,sub_comp,one_comp,add_sub_cancel_right,delta,
    pow_add,pow_one]
  linear_combination (X*(X+1))*h

theorem twice_H (n : ℕ) : twice (H n)=2*D n := by
  unfold H D
  rw [twice_add,twice_sum]
  simp only [twice_step,←mul_sum]
  simp [twice,mul_add]; ring

theorem delta_odd (j k : ℕ) : (delta j).coeff (2*k+1)=0 := by
  simp only [delta,coeff_sub,coeff_add,coeff_X_pow,coeff_X_mul,coeff_parity (2*j) (2*k) (by omega)]
  split_ifs <;> first | contradiction | omega | ring

theorem delta_even (j k : ℕ) : (delta j).coeff (2*k)=
    (row (2*j+2)).coeff (2*k)-(row (2*j)).coeff (2*k) := by
  simp only [row,delta,coeff_sub,coeff_add]
  cases k with
  | zero => simp [coeff_X_pow,show 2*j+1≠0 by omega,show 2*j+2≠0 by omega]
  | succ k =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    simp only [coeff_X_mul,coeff_X_pow,coeff_parity (2*j+1) (2*k+1) (by omega)]
    split_ifs <;> first | contradiction | omega | ring

theorem D_even (n k : ℕ) : (D n).coeff (2*k)=(row (2*n)).coeff (2*k) := by
  induction n with
  | zero => simp [D,row]
  | succ n ih =>
    rw [show D (n+1)=D n+delta n by simp [D,sum_range_succ,add_assoc],coeff_add,ih,delta_even,
      show 2*(n+1)=2*n+2 by omega]
    ring

theorem D_odd (n k : ℕ) : (D n).coeff (2*k+1)=0 := by
  simp [D,coeff_add,finsetSum_coeff,delta_odd,coeff_one,show 2*k+1≠0 by omega]

theorem D_expand (n N : ℕ) (hn : n<N) :
    D n=∑ j : Fin N,C ((row (2*n)).coeff (2*j.val))*X^(2*j.val) := by
  ext i
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  obtain ⟨k,hk⟩|⟨k,hk⟩ := Nat.even_or_odd i
  · rw [show i=2*k by omega,D_even]
    by_cases h : k<N
    · rw [Finset.sum_eq_single (⟨k,h⟩ : Fin N)]
      · simp
      · intro j _ hj
        have ne : j.val≠k := fun eq => hj (Fin.ext eq)
        rw [if_neg (by omega),mul_zero]
      · simp
    · rw [row_bound (by omega)]
      symm
      apply sum_eq_zero; intro j _
      have := j.isLt
      rw [if_neg (by omega),mul_zero]
  · rw [show i=2*k+1 by omega,D_odd]
    symm
    apply sum_eq_zero; intro j _
    rw [if_neg (by omega),mul_zero]

theorem H_expand (n N : ℕ) (hn : n<N) :
    H n=∑ j : Fin N,C ((row (2*n)).coeff (2*j.val))*euler (2*j.val) := by
  apply twice_inj
  rw [twice_H,D_expand n N hn,mul_sum,twice_sum]
  apply sum_congr rfl
  intro j _
  rw [twice_scale,euler_eq]
  ring

theorem comp_step (j k : ℕ) : compressed (step j) k=
    (if k=j+1 then 1 else 0)-(if k=j then 1 else 0) := by
  have eq : step j = X*(X*euler (2*j))-X*euler (2*j) := by unfold step; ring
  cases k with
  | zero =>
    simp only [compressed,eq,mul_zero,zero_add,coeff_sub,coeff_X_mul_zero,sub_self,coeff_X_mul]
    rw [coeff_parity (2*j) 0 (by omega)]
    split_ifs <;> first | contradiction | omega | ring
  | succ k =>
    simp only [compressed,eq,show 2*(k+1)=2*k+1+1 by omega,coeff_sub,coeff_X_mul]
    rw [coeff_parity (2*j) (2*k) (by omega),coeff_parity (2*j) (2*k+1+1) (by omega)]
    split_ifs <;> first | contradiction | omega | ring

theorem comp_H (n k : ℕ) : compressed (H n) k=if n=k then 1 else 0 := by
  induction n with
  | zero => simp [H,compressed,coeff_one]; split_ifs <;> first | contradiction | omega | ring
  | succ n ih =>
    have h : H (n+1)=H n+step n := by simp [H,sum_range_succ,add_assoc]
    rw [h,show compressed (H n+step n) k=compressed (H n) k+compressed (step n) k by
      simp only [compressed,coeff_add]; ring,ih,comp_step]
    split_ifs <;> first | contradiction | omega | ring

def eulerMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := fun i k => compressed (euler (2*i.val)) k
def evenMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℚ := fun i k => (row (2*i.val)).coeff (2*k.val)

theorem compressed_inverse (N : ℕ) : (eulerMatrix N)⁻¹=evenMatrix N := by
  apply Matrix.inv_eq_left_inv
  ext i k
  have h := comp_H i.val k.val
  rw [H_expand i.val N i.isLt] at h
  simp only [compressed,finsetSum_coeff,coeff_C_mul,←sum_add_distrib,←mul_add] at h
  rw [Matrix.mul_apply,Matrix.one_apply]
  simpa only [eulerMatrix,evenMatrix,compressed,Fin.ext_iff] using h

end
end Conjectures.EulerTriangle

open Conjectures.EulerTriangle Polynomial Finset Matrix
private theorem same_P (n : ℕ) : OMA.S_oeis_a133135.P n=original n := by cases n <;> rfl
private theorem same_M (N : ℕ) : OMA.S_oeis_a133135.M N=origMatrix N := by ext i j; exact congrArg (fun p : Poly => p.coeff j) (same_P i)
private theorem b_eq (n k : ℕ) : OMA.S_oeis_a133135.b n k=(row n).coeff k := by
  unfold OMA.S_oeis_a133135.b
  split
  next => rw [same_M,matrix_inverse]; rfl
  next h => exact (row_bound (by omega)).symm
private theorem same_E (n : ℕ) : OMA.S_oeis_a133135.E n=euler n := by
  induction n using Nat.strong_induction_on with
  | h n ih => rw [OMA.S_oeis_a133135.E,euler]; simp only [ih _ (Fin.isLt _)]
private theorem same_T (N : ℕ) : OMA.S_oeis_a133135.T N=eulerMatrix N := by
  ext i k
  change (if i=k then 1 else (OMA.S_oeis_a133135.E (2*i.val)).coeff (2*k.val+1))=compressed (euler (2*i.val)) k.val
  rw [same_E,compressed,coeff_parity (2*i.val) (2*k.val) (by omega)]
  by_cases e : i=k
  · subst k
    rw [if_pos rfl,if_pos rfl,euler_coeff_bound _ _ (by omega),add_zero]
  · have h : 2*k.val≠2*i.val := fun hh => e (Fin.ext (by omega))
    rw [if_neg e,if_neg h,zero_add]
private theorem sums_eq (n : ℕ) : OMA.S_oeis_a133135.sums n=(row n).eval 1 := by
  unfold OMA.S_oeis_a133135.sums
  simp only [b_eq]
  rw [←Fin.sum_univ_eq_sum_range (fun j => (row n).coeff j)]
  exact eval_row_sum (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a133135.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro N
    rw [same_M,matrix_inverse]
    exact ⟨(both_products N).2,fun i j => (b_eq i j).symm⟩
  · intro n k h e
    simpa only [b_eq] using row_pair h e
  · intro n j
    rw [b_eq]
    exact even_column n j
  · intro j
    rw [b_eq]
    exact odd_has_fraction j
  · rw [b_eq]
    exact explicit_values.1
  · intro j h
    simpa only [sums_eq] using sum_pair j h
  · intro n
    rw [same_E]
    exact euler_eq n
  · intro N i k
    rw [same_T,compressed_inverse,b_eq]
    rfl
  · intro n
    constructor
    · unfold OMA.S_oeis_a133135.a OMA.S_oeis_a133135.twin
      rw [b_eq,same_T,compressed_inverse]
      change (Conjectures.EulerTriangle.row (2*n+2)).coeff 2=(Conjectures.EulerTriangle.row (2*(n+1))).coeff (2*1)
      rw [show 2*(n+1)=2*n+2 by omega]
    · unfold OMA.S_oeis_a133135.a
      rw [b_eq,b_eq]
      have h := row_pair (n:=2*n+1+2) (k:=2) (by omega) (by omega)
      rw [show 2*n+2+2=2*n+1+2+1 by omega,h,neg_neg]
  · change OMA.S_oeis_a133135.b 3 2≠ -OMA.S_oeis_a133135.b 2 2
    rw [b_eq,b_eq,explicit_values.2.1,explicit_values.2.2]
    norm_num
