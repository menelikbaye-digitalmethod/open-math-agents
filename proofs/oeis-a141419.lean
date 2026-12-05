import OMAStatements.S_oeis_a141419
namespace Jeffery
open OMA.S_oeis_a141419 Finset Real Polynomial.Chebyshev Matrix

private lemma angle_sin (n m : ℕ) (hm : m<n) : 0<sin (angle n m) := by
  apply sin_pos_of_pos_of_lt_pi
  · dsimp [angle]; positivity
  · dsimp [angle]; apply (div_lt_iff₀ (by positivity)).2
    have E : (m:ℝ)<n := by exact_mod_cast hm
    nlinarith [mul_pos (show 0<(n:ℝ)-m by linarith) pi_pos]

private lemma u_sin (x : ℝ) (j : ℕ) :
    u j x*sin x=sin (((j:ℝ)+1)*x) := by simp [u]

private lemma u0 (x : ℝ) : u 0 x=1 := by simp [u]
private lemma u1 (x : ℝ) : u 1 x=2*cos x := by simp [u]
private lemma ur (x : ℝ) (j : ℕ) :
    u (j+2) x=2*cos x*u (j+1) x-u j x := by
  simp only [u,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,U_add_two,Polynomial.eval_sub,
    Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]

private lemma sum_cos (n j : ℕ) (hj : 0<j) (hl : j≤2*n) :
    (∑ m ∈ range n, 2*cos ((j:ℝ)*angle n m))= -(-1:ℝ)^j := by
  let x := (j:ℝ)*π/(2*n+1)
  have hp : 0<x := by dsimp [x]; positivity
  have hu : x<π := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*n+1)).mpr
    have H : (j:ℝ)≤2*n := by exact_mod_cast hl
    nlinarith [mul_nonneg (show 0≤2*(n:ℝ)-j by linarith) pi_pos.le,pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi hp hu
  have angle_eq (m : ℕ) : (j:ℝ)*angle n m=(2*(m:ℝ)+1)*x := by dsimp [x,angle]; ring
  have tel (v : ℕ) : (∑ m ∈ range v, 2*cos ((2*(m:ℝ)+1)*x))*sin x = sin (2*(v:ℝ)*x) := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [sum_range_succ,add_mul,ih]
      push_cast
      have H (b : ℝ) : sin (b-x)+2*cos b*sin x=sin (b+x) := by rw [sin_sub,sin_add]; ring
      convert H ((2*(v:ℝ)+1)*x) using 1 <;> congr 2 <;> ring
  simp only [angle_eq]
  apply mul_right_cancel₀ hs.ne'
  rw [tel,show 2*(n:ℝ)*x=j*π-x by dsimp [x]; field_simp; ring,sin_nat_mul_pi_sub]
  ring

private lemma u_diff (x : ℝ) (j : ℕ) :
    u (j+2) x=2*cos (((j:ℝ)+2)*x)+u j x := by
  simp only [u,Nat.cast_add,Nat.cast_ofNat,U_eq_two_mul_T_add_U,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_ofNat,T_real_cos,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]

private noncomputable def trace (n j : ℕ) : ℝ := ∑ m ∈ range n, u j (angle n m)

private lemma trace_step (n j : ℕ) (hj : j+2≤2*n) :
    trace n (j+2)=trace n j-(-1:ℝ)^(j+2) := by
  simp only [trace,u_diff,sum_add_distrib]
  have H := sum_cos n (j+2) (by omega) hj
  push_cast at H
  linarith

private lemma trace_even (n l : ℕ) (hl : l≤n) :
    trace n (2*l)=(n:ℝ)-l := by
  induction l with
  | zero => simp [trace,u0]
  | succ l ih =>
    have H := trace_step n (2*l) (by omega)
    rw [show 2*(l+1)=2*l+2 by omega,H,ih (by omega)]
    rw [show 2*l+2=2*(l+1) by omega,pow_mul]; norm_num; ring

private lemma trace_odd (n l : ℕ) (hl : 2*l+1≤2*n) :
    trace n (2*l+1)=(l:ℝ)+1 := by
  induction l with
  | zero =>
    have H := sum_cos n 1 (by decide) (by omega)
    simpa [trace,u1] using H
  | succ l ih =>
    have H := trace_step n (2*l+1) (by omega)
    rw [show 2*(l+1)+1=2*l+1+2 by omega,H,ih (by omega)]
    rw [show 2*l+1+2=2*(l+1)+1 by omega,pow_succ,pow_mul]; norm_num

private lemma trace_spiral (n j : ℕ) (hj : j<n) : trace n j=(spiral n j:ℝ) := by
  by_cases e : j%2=0
  · obtain ⟨l,hl⟩ : ∃ l, j=2*l := ⟨j/2,by omega⟩
    subst j; rw [trace_even n l (by omega)]
    simp [spiral,Nat.cast_sub (by omega : l≤n)]
  · obtain ⟨l,hl⟩ : ∃ l, j=2*l+1 := ⟨j/2,by omega⟩
    subst j; rw [trace_odd n l (by omega)]
    simp [spiral,show (2*l+1+1)/2=l+1 by omega]


private lemma trig_sq (a b : ℝ) : sin (a+b)*sin (a-b)=sin a^2-sin b^2 := by
  rw [sin_add,sin_sub]
  linear_combination (sin a)^2*sin_sq_add_cos_sq b-(sin b)^2*sin_sq_add_cos_sq a

private lemma sq_diff (x : ℝ) (hx : sin x≠0) (j : ℕ) :
    u (j+1) x^2-u j x^2=u (2*j+2) x := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hx)
  have E := trig_sq (((j:ℝ)+2)*x) (((j:ℝ)+1)*x)
  rw [show ((j:ℝ)+2)*x+((j:ℝ)+1)*x=(2*j+2+1)*x by ring,
    show ((j:ℝ)+2)*x-((j:ℝ)+1)*x=x by ring] at E
  have h0 := u_sin x j
  have h1 := u_sin x (j+1)
  have h2 := u_sin x (2*j+2)
  push_cast at h1 h2
  rw [show (j:ℝ)+1+1=j+2 by ring] at h1
  rw [←h0,←h1,←h2] at E
  linear_combination -E

private lemma square_sum (n j : ℕ) (hj : j<n) :
    (∑ m ∈ range n, u j (angle n m)^2)=(tri n (j+1):ℝ) := by
  induction j with
  | zero => simp [tri,u0]
  | succ j ih =>
    have he (m : ℕ) (hm : m∈range n) :
        u (j+1) (angle n m)^2=u j (angle n m)^2+u (2*(j+1)) (angle n m) := by
      have H := sq_diff (angle n m) (angle_sin n m (mem_range.mp hm)).ne' j
      rw [show 2*(j+1)=2*j+2 by omega]; linarith
    rw [sum_congr rfl he,sum_add_distrib,ih (by omega)]
    change _+trace n (2*(j+1))=_
    rw [trace_even n (j+1) (by omega)]
    simp only [tri,sum_range_succ,Nat.cast_add,Nat.cast_sub (by omega : j+1≤n)]

private theorem gram_diag (n : ℕ) (j : Fin n) : gram n j j=(tri n (j.val+1):ℝ) := by
  rw [OMA.S_oeis_a141419.gram,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,OMA.S_oeis_a141419.S,←sq]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ u j (angle n m)^2) n]; exact square_sum n j j.isLt

private lemma residue (n : ℕ) : (∃ k, 1≤k ∧ k≤n ∧ (tri n k).gcd k≠1) ↔ 3≤n := by
  constructor
  · rintro ⟨k,hk,hn,H⟩; by_contra! F
    have h : n≤2 := by omega
    interval_cases n <;> interval_cases k <;> norm_num [tri,sum_range_succ] at *
  · intro hn
    refine ⟨3,by decide,hn,?_⟩
    have H : tri n 3=(n-1)*3 := by simp [tri,sum_range_succ]; omega
    rw [H,Nat.gcd_mul_left_left]; decide


private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private lemma Jsym (n : ℕ) : (OMA.S_oeis_a141419.J n).transpose=OMA.S_oeis_a141419.J n := by
  ext i j
  simp only [transpose_apply,OMA.S_oeis_a141419.J,Fin.ext_iff,next,prev]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs <;> norm_num <;> exfalso <;> omega

private lemma colJ {n : ℕ} (A : M n) (i j : Fin n) :
    (A*OMA.S_oeis_a141419.J n) i j=A i (next j)+(if j.val=0 then 0 else A i (prev j)) := by
  rw [mul_apply]
  simp only [OMA.S_oeis_a141419.J,mul_add,sum_add_distrib]
  by_cases h : j.val=0 <;> simp [h,mul_ite]

private noncomputable def eig (n : ℕ) : M n :=
  diagonal (fun i : Fin n ↦ 2*cos (angle n i))

private lemma boundary (n m : ℕ) (hm : m<n) :
    u n (angle n m)=u (n-1) (angle n m) := by
  let x := angle n m
  apply mul_right_cancel₀ (angle_sin n m hm).ne'
  rw [u_sin,u_sin,Nat.cast_sub (by omega : 1≤n)]
  rw [Nat.cast_one]
  change sin (((n:ℝ)+1)*x)=sin (((n:ℝ)-1+1)*x)
  have H : ((n:ℝ)+1)*x=(2*m+1:ℕ)*π-n*x := by
    dsimp [x,angle]; push_cast; field_simp; ring
  rw [H,sin_nat_mul_pi_sub,pow_succ,pow_mul]
  norm_num

private lemma spectral (n : ℕ) : OMA.S_oeis_a141419.S n*OMA.S_oeis_a141419.J n=eig n*OMA.S_oeis_a141419.S n := by
  ext i j
  rw [colJ,show (eig n*OMA.S_oeis_a141419.S n) i j=2*cos (angle n i)*u j (angle n i) by
    simp [eig,Matrix.diagonal_mul,OMA.S_oeis_a141419.S]]
  simp only [OMA.S_oeis_a141419.S]
  have hj := j.isLt
  have nx : u (next j).val (angle n i) = u (j.val+1) (angle n i) := by
    by_cases h : j.val+1<n
    · simp [next,min_eq_left (by omega : j.val+1≤n-1)]
    · simp [next,
        show j.val+1=n by omega,boundary n i i.isLt]
  rw [nx]
  rcases j with ⟨j,hj⟩
  cases j with
  | zero => simp [u0,u1]
  | succ j =>
    simp only [Nat.succ_ne_zero,if_false,prev,Nat.add_one_sub_one]
    have H := ur (angle n i) j
    linarith

private lemma comm_gram (n : ℕ) : gram n*OMA.S_oeis_a141419.J n=OMA.S_oeis_a141419.J n*gram n := by
  let S := OMA.S_oeis_a141419.S n
  have h : S*OMA.S_oeis_a141419.J n=eig n*S := spectral n
  have ht := congrArg Matrix.transpose h
  simp only [transpose_mul,Jsym,eig,diagonal_transpose] at ht
  change OMA.S_oeis_a141419.J n*S.transpose=S.transpose*eig n at ht
  change (S.transpose*S)*OMA.S_oeis_a141419.J n=OMA.S_oeis_a141419.J n*(S.transpose*S)
  rw [Matrix.mul_assoc,h,←Matrix.mul_assoc,←ht,Matrix.mul_assoc]

private lemma comm_poly {n : ℕ} {A : M n} (H : A*OMA.S_oeis_a141419.J n=OMA.S_oeis_a141419.J n*A) (j : ℕ) :
    A*danzer n j=danzer n j*A := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [danzer]
    | 1 => exact H
    | j+2 =>
      rw [danzer,mul_sub,sub_mul,←Matrix.mul_assoc,H,Matrix.mul_assoc,ih (j+1) (by omega),
        ←Matrix.mul_assoc,ih j (by omega)]

private lemma basecol (n : ℕ) (hn : 0<n) (j : ℕ) (hj : j<n) (i : Fin n) :
    danzer n j i ⟨0,hn⟩=if i.val=j then 1 else 0 := by
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    match j with
    | 0 => simp [danzer,Matrix.one_apply,Fin.ext_iff]
    | 1 => simp [danzer,OMA.S_oeis_a141419.J,next,min_eq_left (by omega : 1≤n-1),Fin.ext_iff]
    | j+2 =>
      let t : Fin n := ⟨j+1,by omega⟩
      rw [danzer,Matrix.sub_apply,Matrix.mul_apply]
      have H (v : Fin n) : danzer n (j+1) v ⟨0,hn⟩= if v=t then 1 else 0 := by
        simpa [t,Fin.ext_iff] using ih (j+1) (by omega) (by omega) v
      simp only [H,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
      rw [ih j (by omega) (by omega)]
      simp only [OMA.S_oeis_a141419.J,t,Fin.ext_iff,next,prev,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,
        min_eq_left (by omega : j+1+1≤n-1)]
      ring

private noncomputable def G (n : ℕ) : M n := ∑ j : Fin n, (spiral n j:ℝ) • danzer n j

private lemma first_cols {n : ℕ} (hn : 0<n) (i : Fin n) :
    gram n i ⟨0,hn⟩=G n i ⟨0,hn⟩ := by
  have hL : gram n i ⟨0,hn⟩=trace n i := by
    rw [OMA.S_oeis_a141419.gram,mul_apply]; simp only [transpose_apply,OMA.S_oeis_a141419.S,u0,mul_one]
    exact Fin.sum_univ_eq_sum_range (fun m ↦ u i (angle n m)) n
  rw [hL,trace_spiral n i i.isLt]
  simp only [G,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,basecol n hn _ (Fin.isLt _)]
  simp [←Fin.ext_iff,mul_ite]

private lemma comm_G (n : ℕ) : G n*OMA.S_oeis_a141419.J n=OMA.S_oeis_a141419.J n*G n := by
  rw [G,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl; intro j _
  rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm]
  exact congrArg _ (comm_poly (A:=OMA.S_oeis_a141419.J n) rfl j).symm

private theorem decomposition (n : ℕ) : gram n=G n := by
  ext i j
  let o : Fin n := ⟨0,by have := i.isLt; omega⟩
  let d := danzer n j
  have unitcol (v : Fin n) : d v o=if v=j then 1 else 0 := by
    simpa [d,o,Fin.ext_iff] using basecol n (show 0<n by have := i.isLt; omega) j j.isLt v
  have Q (A : M n) : (A*d) i o=A i j := by rw [mul_apply]; simp [unitcol,mul_ite]
  rw [←Q (gram n),←Q (G n),comm_poly (comm_gram n),comm_poly (comm_G n)]
  simp only [mul_apply]
  apply sum_congr rfl; intro v _; rw [first_cols o.isLt]

theorem result : OMA.S_oeis_a141419.Statement := by
  refine ⟨gram_diag,decomposition,?_,residue⟩
  intro h
  have witness : ∃ k, 1≤k ∧ k≤3 ∧ (tri 3 k).gcd k≠1 := ⟨3,by decide,by decide,by decide⟩
  have H := (h 3 (by decide)).mpr witness
  exact H (by decide)

end Jeffery

theorem OMA.solution : type_of% @OMA.S_oeis_a141419.main := Jeffery.result
