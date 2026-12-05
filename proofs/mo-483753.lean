import OMAStatements.S_mo_483753

/-!
# Proof of Kurkov's generalized Stirling identity

Source: https://mathoverflow.net/questions/483753 (Mikhail Kurkov).
The two triangles are OEIS A358612 and A373183.

We work in the integral falling-factorial basis. For E_j=(X)_j, the
identities X E_j=E_{j+1}+j E_j and X E_j(X-1)=E_{j+1} give the two
operators needed to recover the coefficients. For an even binary row,
multiply the shifted-polynomial recurrence by X-1 before comparing
coefficients. This both recovers the integer quotient in the question
and proves that its denominator divides its numerator exactly.
-/

namespace OMA.S_mo_483753
open Polynomial Finset
noncomputable section

def Q7 : Polynomial.Sequence ℤ :=
  ⟨descPochhammer ℤ,fun k => (degree_eq_natDegree (monic_descPochhammer ℤ k).ne_zero).trans
    (by rw [descPochhammer_natDegree])⟩

def Q1 : Module.Basis ℕ ℤ ℤ[X] := Q7.basis
  (fun k => by change IsUnit (descPochhammer ℤ k).leadingCoeff; rw [(monic_descPochhammer ℤ k).leadingCoeff];exact isUnit_one)

@[simp] lemma Q4 (k : ℕ) : Q1 k=descPochhammer ℤ k :=
  Q7.basis_eq_self _ _

def nc (P : ℤ[X]) (k : ℕ) : ℤ := Q1.repr P k

@[simp] lemma Q3 (j k : ℕ) : nc (descPochhammer ℤ j) k = if j=k then 1 else 0 := by
  rw [nc,←Q4,Module.Basis.repr_self_apply]

@[simp] lemma Q26 (k : ℕ) : nc 0 k=0 := by simp [nc]
@[simp] lemma Q20 (p q : ℤ[X]) (k : ℕ) : nc (p+q) k=nc p k+nc q k := by simp [nc]
@[simp] lemma Q25 (p q : ℤ[X]) (k : ℕ) : nc (p-q) k=nc p k-nc q k := by simp [nc]
@[simp] lemma Q8 (z : ℤ) (p : ℤ[X]) (k : ℕ) : nc (z • p) k=z*nc p k := by
  unfold nc
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul]
@[simp] lemma Q24 (z : ℤ) (p : ℤ[X]) (k : ℕ) : nc (C z*p) k=z*nc p k := by
  rw [←smul_eq_C_mul,Q8]

def prev (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => v k

lemma Q2 (P : ℤ[X]) (k : ℕ) :
    nc (X*P) k = (k:ℤ)*nc P k + prev (nc P) k ∧
    nc (X*P.comp (X-1)) k = prev (nc P) k := by
  have hp := Q1.mem_span P
  induction hp using Submodule.span_induction with
  | mem Q h =>
    obtain ⟨j,rfl⟩ := h
    have hmul : X*descPochhammer ℤ j =
        descPochhammer ℤ (j+1) + C (j:ℤ) * descPochhammer ℤ j := by
      rw [descPochhammer_succ_right, map_natCast]
      ring
    rw [Q4,hmul,←descPochhammer_succ_left]
    cases k with
    | zero =>
      simp only [Q20,Q24,Q3,prev,Nat.succ_ne_zero,if_false,Nat.cast_zero,zero_mul,add_zero,zero_add]
      split_ifs <;> simp_all
    | succ k =>
      simp only [prev,Q3,Q20,Q24]
      split_ifs <;> simp_all
  | zero => cases k <;> simp [prev]
  | add x y hx hy ih ih' =>
    cases k <;> simp_all [prev,mul_add,add_comp]; ring
  | smul z x hx ih =>
    have e₁ : X*(z • x)=z • (X*x) := by simp only [smul_eq_C_mul];ring
    have e₂ : X*(z • x).comp (X-1)=z • (X*x.comp (X-1)) := by
      simp only [smul_eq_C_mul,mul_comp,C_comp];ring
    rw [e₁,e₂,Q8,Q8,Q8,ih.1,ih.2]
    cases k with
    | zero => simp [prev]
    | succ k =>
      change z*((k+1:ℕ)*nc x (k+1)+nc x k) = (k+1:ℕ)*(z*nc x (k+1))+nc (z • x) k ∧
        z*nc x k=nc (z • x) k
      rw [Q8]; exact ⟨by ring,rfl⟩

lemma Q21 (P : ℤ[X]) : nc P 0=P.eval 0 ∧ nc P 1=P.eval 1-P.eval 0 := by
  have hp := Q1.mem_span P
  induction hp using Submodule.span_induction with
  | mem Q h =>
    obtain ⟨j,rfl⟩ := h
    rw [Q4]; cases j with
    | zero =>
      rw [Q3,Q3];norm_num
    | succ j =>
      simp only [Q3,descPochhammer_eval_zero]
      cases j with
      | zero => simp
      | succ j => simp [descPochhammer_succ_left]
  | zero => simp
  | add x y hx hy ih ih' => simp_all [eval_add];ring
  | smul z x hx ih =>
    constructor
    · rw [Q8,ih.1,smul_eq_C_mul,eval_mul,eval_C]
    · rw [Q8,ih.2,smul_eq_C_mul,eval_mul,eval_mul,eval_C,eval_C];ring

lemma Q14 (P : ℤ[X]) (d : ℕ) (h : P.natDegree ≤ d) :
    (∑ i ∈ range (d+1), C (nc P i)*descPochhammer ℤ i) = P := by
  have hspan : P ∈ Submodule.span ℤ (Q1 '' Set.Iic d) := by
    change P ∈ Submodule.span ℤ ((fun i => Q1 i) '' Set.Iic d)
    simp only [Q4]
    change P ∈ Submodule.span ℤ (Q7 '' Set.Iic d)
    rw [Q7.span_degreeLE (fun i _ => by
      change IsUnit (descPochhammer ℤ i).leadingCoeff
      rw [(monic_descPochhammer ℤ i).leadingCoeff]
      exact isUnit_one),mem_degreeLE]
    exact (degree_le_natDegree.trans (by exact_mod_cast h))
  have hsup := Q1.repr_support_subset_of_mem_span _ hspan
  calc
    _ = ∑ i ∈ (Q1.repr P).support, C (nc P i)*descPochhammer ℤ i := by
      symm
      apply sum_subset_zero_on_sdiff
      · intro i hi; exact mem_range.mpr (Nat.lt_succ_of_le (hsup hi))
      · intro i hi
        have hv : nc P i=0 := Finsupp.notMem_support_iff.mp (mem_sdiff.mp hi).2
        simp [hv]
      · intros; rfl
    _ = P := by
      simpa [Finsupp.linearCombination_apply,Finsupp.sum,nc,smul_eq_C_mul] using Q1.linearCombination_repr P
end
end OMA.S_mo_483753

namespace OMA.S_mo_483753
open Polynomial
noncomputable section

def Q0 (n : ℕ) : ℤ[X] := C ((-1:ℤ)^(weight n+1))*X*(row n).comp (-X)

lemma Q9 (b : Bool) (n : ℕ) (h : n=0 → b=true) :
    weight (n.bit b) = weight n + (if b then 1 else 0) := by
  unfold weight
  rw [Nat.bits_append_bit _ _ h]
  cases b <;> simp

lemma Q11 (b : Bool) (n : ℕ) (h : n=0 → b=true) :
    row (n.bit b) = if b then X*row n else X*((row n).comp (X+1)-row n) := by
  unfold row
  rw [Nat.binaryRec_eq _ _ (Or.inr h)]

lemma Q5 (b : Bool) (n : ℕ) (h : n=0 → b=true) :
    entries (n.bit b) = if b then fun (k : ℕ) => (k:ℤ)*entries n k + entries n (k-1) else evenRow (entries n) := by
  unfold entries
  rw [Nat.binaryRec_eq _ _ (Or.inr h)]

lemma Q22 (n : ℕ) : Q0 (n.bit true)=X*Q0 n := by
  simp only [Q0,Q11 _ _ (fun _ => rfl),Q9 _ _ (fun _ => rfl),
    ↓reduceIte,mul_comp,X_comp,pow_succ,map_mul,map_neg,map_one]
  ring

lemma Q18 (n : ℕ) (h : n ≠ 0) :
    (X-1)*Q0 (n.bit false) =
    (X-1)*(X*Q0 n) - X*(X*(Q0 n).comp (X-1)) := by
  have hc : (X + 1 : ℤ[X]).comp (-X) = (-X).comp (X-1) := by
    simp [add_comp,neg_comp];ring
  simp only [Q0,Q11 _ _ (fun h' => (h h').elim),
    Q9 _ _ (fun h' => (h h').elim),Bool.false_eq_true,↓reduceIte,
    add_zero,mul_comp,X_comp,sub_comp,comp_assoc,C_comp,hc]
  ring

lemma Q16 (n : ℕ) : (row n).eval 0=0 ∧ (row n).eval (-1)=(-1:ℤ)^(weight n+1) := by
  induction n using Nat.binaryRec' with
  | zero => simp [row,weight]
  | bit b n h ih =>
    rw [Q11 _ _ h,Q9 _ _ h]
    cases b <;> simp [eval_mul,eval_sub,eval_comp,eval_add,ih.1,ih.2,pow_succ]

lemma Q10 (n : ℕ) : (Q0 n).eval 0=0 ∧ (Q0 n).eval 1=1 := by
  simp only [Q0,eval_mul,eval_C,eval_X,eval_comp,eval_neg,
    mul_zero,zero_mul,mul_one,(Q16 n).2]
  rw [←mul_pow];simp

lemma Q19 (p : ℤ[X]) : (X*(p.comp (X+1)-p)).natDegree ≤ p.natDegree := by
  have he : p.comp (X+1)=taylor 1 p := by simp [taylor_apply]
  rw [he]
  by_cases hz : taylor 1 p-p=0
  · simp [hz]
  have hp : p ≠ 0 := by rintro rfl; simp at hz
  have hlt := degree_sub_lt_right (degree_taylor p 1) hp (leadingCoeff_taylor (r:=1) (f:=p))
  have h' := natDegree_lt_natDegree hz hlt
  exact natDegree_mul_le.trans (by rw [natDegree_X];omega)

lemma Q15 (n : ℕ) : (Q0 n).natDegree ≤ weight n+2 := by
  have aux (m : ℕ) : (row m).natDegree ≤ weight m+1 := by
    induction m using Nat.binaryRec' with
    | zero => simp [row,weight]
    | bit b m h ih =>
      rw [Q11 _ _ h,Q9 _ _ h]
      cases b
      · simpa using (Q19 (row m)).trans ih
      · simp only [↓reduceIte]
        exact natDegree_mul_le.trans (by rw [natDegree_X];omega)
  unfold Q0
  have hd := aux n
  calc
    _ ≤ (C ((-1:ℤ)^(weight n+1))*X).natDegree+((row n).comp (-X)).natDegree := natDegree_mul_le
    _ ≤ _ := by
      rw [natDegree_comp]
      have h := natDegree_mul_le (p:=C ((-1:ℤ)^(weight n+1))) (q:=X)
      simp at h ⊢
      omega

end
end OMA.S_mo_483753

namespace OMA.S_mo_483753
open Polynomial
noncomputable section

lemma Q12 (P : ℤ[X]) (k : ℕ) :
    nc ((X-1)*P) (k+1)=(k:ℤ)*nc P (k+1) + nc P k := by
  rw [sub_mul,one_mul,Q25,(Q2 P _).1]
  simp only [prev,Nat.cast_succ]
  ring

lemma Q6 (n k : ℕ) (h : n ≠ 0) :
    nc (Q0 (n.bit false)) (k+1)+nc (Q0 n) (k+1) =
      ((k+2:ℤ)*nc (Q0 n) (k+2) + nc (Q0 n) (k+1) -
        nc (Q0 (n.bit false)) (k+2))*(k+1:ℤ) := by
  let p := Q0 n
  let q := Q0 (n.bit false)
  have hpoly : (X-1)*q = (X-1)*(X*p) - X*(X*p.comp (X-1)) := Q18 n h
  have he := congrArg (fun P => nc P (k+2)) hpoly
  change nc ((X-1)*q) (k+2)=nc ((X-1)*(X*p)-X*(X*p.comp (X-1))) (k+2) at he
  rw [Q12,Q25,Q12,(Q2 p (k+2)).1,(Q2 p (k+1)).1,
    (Q2 (X*p.comp (X-1)) (k+2)).1] at he
  simp only [prev,(Q2 p _).2,Nat.cast_succ] at he
  change nc q (k+1)+nc p (k+1) = ((k+2:ℤ)*nc p (k+2)+nc p (k+1)-nc q (k+2))*(k+1:ℤ)
  linarith only [he]

lemma Q23 (n k : ℕ) (h : n ≠ 0) :
    nc (Q0 (n.bit false)) (k+2) =
      (k+2:ℤ)*nc (Q0 n) (k+2) + nc (Q0 n) (k+1) -
      (nc (Q0 (n.bit false)) (k+1)+nc (Q0 n) (k+1))/(k+1:ℤ) := by
  rw [Int.ediv_eq_of_eq_mul_left (by omega : (k+1:ℤ) ≠ 0) (Q6 n k h)]
  ring

lemma Q13 (n : ℕ) : ∀ k, nc (Q0 n) k=entries n k := by
  induction n using Nat.binaryRec' with
  | zero =>
    have h : Q0 0 = descPochhammer ℤ 2 + descPochhammer ℤ 1 := by
      simp [Q0,weight,row,descPochhammer_succ_right];ring
    intro k
    rw [h,Q20,Q3,Q3]
    simp only [entries,Nat.binaryRec_zero]
    split_ifs <;> omega
  | bit b n h ih =>
    cases b
    · intro k
      induction k with
      | zero =>
        rw [(Q21 _).1,(Q10 _).1,Q5 _ _ h];rfl
      | succ k ihk =>
        cases k with
        | zero =>
          rw [(Q21 _).2,(Q10 _).1,(Q10 _).2,Q5 _ _ h];rfl
        | succ k =>
          simp only [Q5 false n h,Bool.false_eq_true,↓reduceIte] at ihk ⊢
          rw [evenRow,←ihk,←ih _,←ih _]
          exact Q23 n k (fun hn => by simpa using h hn)
    · intro k
      rw [Q22,Q5 _ _ h,(Q2 _ _).1]
      cases k with
      | zero => simp [prev,←ih,(Q21 _).1,(Q10 _).1]
      | succ k => simp [prev,ih]

/-- The divisions in the displayed recurrence for the integer array A358612 are exact. -/
lemma Q17 (n k : ℕ) (h : n ≠ 0) :
    (k+1:ℤ) ∣ entries (n.bit false) (k+1)+entries n (k+1) := by
  simp only [←Q13]
  exact ⟨_,(Q6 n k h).trans (mul_comm _ _)⟩

lemma extended_stirling_formula (n : ℕ) :
    (∑ k ∈ Finset.range (weight n+3), C (entries n k)*descPochhammer ℤ k)=Q0 n := by
  simpa only [Q13] using Q14 (Q0 n) (weight n+2) (Q15 n)

end
end OMA.S_mo_483753

theorem OMA.solution : type_of% @OMA.S_mo_483753.main := OMA.S_mo_483753.extended_stirling_formula

