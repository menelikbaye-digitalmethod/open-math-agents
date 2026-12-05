import OMAStatements.S_mo_335694
import Mathlib

/-! The final two derivative orders force an affine first-order relation. Its
highest coefficient, first for f and then for its difference from a shifted
power, gives the classification. -/
open Polynomial
namespace N0
variable {K : Type*} [Field K] [CharZero K]
noncomputable section

def op (a b z : K) (f : K[X]) : K[X] :=
  C b * ((X - C a) * derivative f) - C z * f

lemma Q5 (a b z : K) (f : K[X]) :
    (op a b z f).coeff f.natDegree = (b * (f.natDegree:K) - z) * f.leadingCoeff := by
  have h : (X * derivative f).coeff f.natDegree = f.leadingCoeff * (f.natDegree:K) := by
    generalize hn : f.natDegree = n
    cases n with
    | zero => simp
    | succ n => rw [coeff_X_mul,coeff_derivative,← hn,coeff_natDegree]; simp [hn]
  have hd : (derivative f).coeff f.natDegree = 0 := by
    rw [coeff_derivative,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),zero_mul]
  simp only [op,sub_mul,coeff_sub,coeff_C_mul,h,hd,coeff_natDegree]
  ring

lemma Q2 {a b z : K} {f : K[X]} {m : ℕ} (hm : 0 < m) (hf : m ≤ f.natDegree)
    (hr : (op a b z f).natDegree < m) : b*(f.natDegree:K) = z := by
  have h := coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hr hf)
  rw [Q5] at h
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp h).resolve_right (leadingCoeff_ne_zero.mpr (by
    intro he; simp [he] at hf; omega))

lemma Q3 (a b c : K) (d : ℕ) :
    op a b (b*d) (C c * (X-C a)^d) = 0 := by
  cases d with
  | zero => simp [op]
  | succ d =>
    rw [op,derivative_mul,derivative_C,zero_mul,zero_add,derivative_pow_succ]
    simp only [derivative_C,
      derivative_sub,derivative_X,sub_zero,mul_one,Nat.cast_succ,map_mul,pow_succ]
    ring

lemma Q1 {a b z : K} {f : K[X]} {m : ℕ}
    (hm : 0 < m) (hd : m ≤ f.natDegree) (hb : b≠0) (hr : (op a b z f).natDegree < m) :
    ∃ (c:K) (r:K[X]), c≠0 ∧ r.natDegree < m ∧ f = C c * (X-C a)^f.natDegree+r := by
  have fn : f ≠ 0 := by intro h; simp [h] at hd; omega
  have hz := Q2 hm hd hr
  subst z
  let g := C f.leadingCoeff * (X-C a)^f.natDegree
  let r := f-g
  have lc := leadingCoeff_ne_zero.mpr fn
  have dg : g.natDegree = f.natDegree := by simp [g, natDegree_C_mul lc, natDegree_pow]
  have cg : g.leadingCoeff = f.leadingCoeff := by simp [g,leadingCoeff_mul,leadingCoeff_pow]
  have dr : r.natDegree < f.natDegree := by
    have bound : r.natDegree ≤ f.natDegree := (natDegree_sub_le _ _).trans (by simp [dg])
    apply lt_of_le_of_ne bound
    intro eqd
    have rz : r ≠ 0 := by intro h; simp [h] at eqd; omega
    apply (leadingCoeff_ne_zero.mpr rz)
    rw [← coeff_natDegree,eqd]
    change (f-g).coeff f.natDegree = 0
    rw [coeff_sub,coeff_natDegree,← dg,coeff_natDegree,cg,sub_self]
  have oper : op a b (b*f.natDegree) r = op a b (b*f.natDegree) f := by
    have zero := Q3 a b f.leadingCoeff f.natDegree
    change op a b (b*f.natDegree) g = 0 at zero
    calc
      _ = op a b (b*f.natDegree) f - op a b (b*f.natDegree) g := by
        simp only [r,op,map_sub]; ring
      _ = _ := by rw [zero,sub_zero]
  refine ⟨_,r,lc,?_,by simp [r,g]⟩
  by_contra! bad
  have same := Q2 hm bad (oper ▸ hr)
  have hn : (r.natDegree:K) = (f.natDegree:K) := mul_left_cancel₀ hb same
  exact dr.ne (by exact_mod_cast hn)

end
end N0

open Polynomial
namespace N0
variable {K : Type*} [Field K] [CharZero K]
noncomputable section

lemma Q4 (g : K[X]) (k : ℕ) : (derivative^[k] g).natDegree = g.natDegree-k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',natDegree_derivative,ih]; omega

lemma Q0 {D f P R : K[X]} {m : ℕ} (fn : f ≠ 0) (fd : m ≤ f.natDegree)
    (dd : m ≤ D.natDegree) (eqn : D = P*f+R) (hr : R.natDegree < m) :
    D.natDegree = P.natDegree + f.natDegree := by
  have pn : P ≠ 0 := by
    intro h
    simp [h] at eqn
    rw [eqn] at dd
    omega
  rw [eqn,natDegree_add_eq_left_of_natDegree_lt, natDegree_mul pn fn]
  rw [natDegree_mul pn fn]; omega

lemma Q7 {f Q : K[X]} {m : ℕ} (hm : 0 < m) (fd : m ≤ f.natDegree)
    (hq : 0 < Q.natDegree) (hyp : ∀ k : ℕ, 1 ≤ k → k ≤ Q.natDegree →
      ∃ P R : K[X], (derivative^[k]) (Q*f) = P*f+R ∧ R.natDegree < m) :
    ∃ a b z : K, b ≠ 0 ∧ (C b * ((X-C a) * derivative f) - C z * f).natDegree < m := by
  have fn : f ≠ 0 := by intro h; simp [h] at fd; omega
  have qn : Q ≠ 0 := by intro h; simp [h] at hq
  obtain ⟨s,hs⟩ : ∃ s, Q.natDegree = s+1 := ⟨Q.natDegree-1,by omega⟩
  have ds (t : ℕ) : (derivative^[t] (Q*f)).natDegree = s+1+f.natDegree-t := by
    rw [Q4,natDegree_mul qn fn,hs]
  obtain ⟨P,R,e,r⟩ : ∃ P R : K[X], (derivative^[s]) (Q*f) = P*f+R ∧ R.natDegree < m := by
    by_cases sz : s=0
    · subst s; exact ⟨Q,0,by simp,by simpa using hm⟩
    · exact hyp s (by omega) (by omega)
  obtain ⟨P',R',e',r'⟩ := hyp (s+1) (by omega) hs.ge
  have dP := Q0 fn fd (D:=derivative^[s] (Q*f)) (by rw [ds]; omega) e r
  have dP' := Q0 fn fd (D:=derivative^[s+1] (Q*f)) (by rw [ds]; omega) e' r'
  rw [ds] at dP dP'
  have pd : P.natDegree = 1 := by omega
  have pd' : P'.natDegree = 0 := by omega
  obtain ⟨b,v,pform⟩ := exists_eq_X_add_C_of_natDegree_le_one pd.le
  have hn : b ≠ 0 := by intro h; simp [pform,h] at pd
  let a := -v/b
  have bv : C b * C a = -(C v : K[X]) := by
    rw [← map_mul,← map_neg]
    congr 1
    dsimp [a]; field_simp
  have pf : P = C b * (X - C a) := by rw [mul_sub,bv,sub_neg_eq_add,pform]
  have dp : derivative P = C b := by simp [pform,derivative_mul]
  have E := congrArg (fun p : K[X] => derivative p) e
  change derivative (derivative^[s] (Q*f)) = derivative (P*f+R) at E
  rw [Function.iterate_succ_apply'] at e'
  rw [e',map_add,derivative_mul,dp,pf,
    eq_C_of_natDegree_eq_zero pd'] at E
  refine ⟨a,b,P'.coeff 0 - b,hn,?_⟩
  have iden : C b * ((X-C a) * derivative f) - C (P'.coeff 0-b)*f = R'-derivative R := by
    rw [map_sub]; linear_combination -E
  rw [iden]
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  exact max_lt r' ((natDegree_derivative_le _).trans_lt (by omega))

end
end N0

open Polynomial
namespace N0
variable {K : Type*} [Field K] [CharZero K]
noncomputable section

lemma Q6 {f r : K[X]} {m : ℕ} (a c : K) (d : ℕ) (hm : 2 ≤ m)
    (hr : r.natDegree < m) (hf : f = C c * (X-C a)^d + r) :
    ∃ Q : K[X], 0 < Q.natDegree ∧ ∀ k : ℕ, 1 ≤ k → k ≤ Q.natDegree →
      ∃ P R : K[X], (derivative^[k]) (Q*f) = P*f+R ∧ R.natDegree < m := by
  refine ⟨X-C a,by simp,?_⟩
  intro k hk hQ
  rw [natDegree_X_sub_C] at hQ
  obtain rfl : k = 1 := by omega
  refine ⟨1+C (d:K),op a 1 d r,?_,?_⟩
  · have h := Q3 a (1:K) c d
    simp only [op,one_mul,map_one] at h
    rw [Function.iterate_one,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,hf]
    simp only [map_add,op,map_one,one_mul]
    linear_combination h
  · simp only [op,map_one,one_mul]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt _ ((natDegree_C_mul_le _ _).trans_lt hr)
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_X_sub_C,natDegree_derivative]
    omega

lemma Q8 (f : K[X]) (m : ℕ) (hm : 2 ≤ m) (hd : 2*m ≤ f.natDegree) :
    ((∃ Q : K[X], 0 < Q.natDegree ∧ ∀ k : ℕ, 1 ≤ k → k ≤ Q.natDegree →
      ∃ P R : K[X], (derivative^[k]) (Q*f) = P*f+R ∧ R.natDegree < m) ↔
    ∃ (a c : K) (r : K[X]), c ≠ 0 ∧ r.natDegree < m ∧
      f = C c * (X-C a)^f.natDegree + r) := by
  constructor
  · rintro ⟨Q,hq,h⟩
    obtain ⟨a,b,z,hb,hr⟩ := Q7 (by omega) (by omega) hq h
    exact ⟨a,Q1 (a:=a) (b:=b) (z:=z) (f:=f) (by omega) (by omega) hb hr⟩
  · rintro ⟨a,c,r,_,hr,hf⟩
    exact Q6 a c _ hm hr hf

end
end N0

open Polynomial
namespace N0
variable {K : Type*} [Field K] [CharZero K]
noncomputable section

end
end N0

theorem OMA.solution : type_of% @OMA.S_mo_335694.main := @N0.Q8
