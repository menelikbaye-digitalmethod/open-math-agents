import OMAReductions.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-! Normalization of the generalized Pell equation at the four-prime step.
The preliminary change of variables also appears in §7 of umaia1234/agentic-conjectures, OEIS A000224.
H1 is the four-prime specialization of @MrSeizy's counterexample_le, PR #9720.
The signed-seed descent bounds both seed and iterate count, making H2 a finite search. -/
namespace OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, Odd n → n.primeFactors.card=4 →
    n^2 ≡ 1 [MOD OeisA224.a n*(OeisA224.a n-1)] →
    n ≤ (fun b : ℕ => 64*27^4*b^8)^[9] 1

def H2 : Prop := ∀ k : ℕ, 16 < k → k < 256 → ¬IsSquare k →
    ∃ u v : ℤ, 1 < u ∧ 0 < v ∧ u^2=(k:ℤ)*v^2+1 ∧
    ((k:ℤ)-4)*(u+1) < 2*(k:ℤ)*1098878434^2 ∧ ∀ X Y : ℤ, ∀ j : ℕ,
    0 < Y → X^2+(k:ℤ)-4=(k:ℤ)*Y^2 → 2*(k:ℤ)*Y^2 ≤ ((k:ℤ)-4)*(u+1) →
    u^j ≤ u*((((fun b : ℕ => 64*27^4*b^8)^[9] 1):ℕ):ℤ) →
    let z := (fun z : ℤ × ℤ => (u*z.1+(k:ℤ)*v*z.2,v*z.1+u*z.2))^[j] (X,Y)
    let n := z.1.toNat / 2
    z.1=2*(n:ℤ) → Odd n → n.primeFactors.card=4 →
    (∃ p ∈ n.primeFactors, p < 65536) → z.2 ≠ 2*(OeisA224.a n:ℤ)-1

theorem seed_bound {k u v x y : ℤ} (kpos : 4 < k) (ub : 1 < u)
    (uv : u^2=k*v^2+1) (norm : x^2+k-4=k*y^2) (h : (v*x)^2 ≤ ((u-1)*y)^2) :
    2*k*y^2 ≤ (k-4)*(u+1) := by
  have eq : k*((v*x)^2-((u-1)*y)^2)=(u-1)*(2*k*y^2-(k-4)*(u+1)) := by
    calc
      _ = (k*v^2)*x^2-k*((u-1)*y)^2 := by ring
      _ = (u^2-1)*(k*y^2-(k-4))-k*((u-1)*y)^2 := by
        rw [show k*v^2=u^2-1 by omega,show x^2=k*y^2-(k-4) by omega]
      _ = _ := by ring
  have l := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ k by omega) (sub_nonpos.mpr h)
  rw [eq] at l
  by_contra! gt
  exact (not_lt_of_ge l) (mul_pos (by omega) (by omega))

/-- Reduce a positive solution by the inverse Pell unit. The last inverse step may
produce a negative first coordinate, which is why the seed is signed. -/
theorem reduced_orbit {k u v x y : ℤ} (hk : 4 < k) (hu : 1 < u) (hv : 0 < v)
    (unit : u^2=k*v^2+1) (hx : 0 ≤ x) (hy : 0 < y) (norm : x^2+k-4=k*y^2) :
    ∃ X Y : ℤ, ∃ j : ℕ, 0 < Y ∧ X^2+k-4=k*Y^2 ∧ 2*k*Y^2 ≤ (k-4)*(u+1) ∧ u^j ≤ u*y ∧
      (fun z : ℤ × ℤ => (u*z.1+k*v*z.2,v*z.1+u*z.2))^[j] (X,Y)=(x,y) := by
  by_cases stop : v*x ≤ (u-1)*y
  · exact ⟨x,y,0,hy,norm,seed_bound hk hu unit norm (pow_le_pow_left₀ (by positivity) stop 2),by rw [pow_zero]; exact one_le_mul_of_one_le_of_one_le (by omega) (by omega),rfl⟩
  let a := u*x-k*v*y
  let b := u*y-v*x
  have backx : u*a+k*v*b=x := by
    dsimp [a,b]; linear_combination x*unit
  have backy : v*a+u*b=y := by
    dsimp [a,b]; linear_combination y*unit
  have newnorm : a^2+k-4=k*b^2 := by
    calc
      _ = (u^2-k*v^2)*x^2+k*u^2*y^2-k*(2*u*y*v*x)+k*v^2*x^2
        -k*(u^2-k*v^2)*y^2+k-4 := by dsimp [a]; ring
      _ = _ := by rw [show u^2-k*v^2=1 by omega]; dsimp [b]; nlinarith only [norm]
  have bp : 0 < b := by
    have eq : b*(u*y+v*x)=y^2+(k-4)*v^2 := by
      dsimp [b]
      calc
        _ = u^2*y^2-v^2*x^2 := by ring
        _ = _ := by rw [unit,show x^2=k*y^2-(k-4) by omega];ring
    have hpos : 0 < y^2+(k-4)*v^2 :=
      add_pos (by positivity) (mul_pos (by omega) (by positivity))
    by_contra! bad
    have s := mul_nonpos_of_nonpos_of_nonneg bad (show 0 ≤ u*y+v*x by positivity)
    omega
  have lt : b < y := by dsimp [b]; nlinarith only [stop]
  by_cases ha : 0 ≤ a
  · obtain ⟨X,Y,j,Yp,nn,seed,speed,repr⟩ := reduced_orbit hk hu hv unit ha bp newnorm
    have growth : u*b ≤ y := by
      have va := mul_nonneg hv.le ha
      omega
    refine ⟨X,Y,j+1,Yp,nn,seed,?_,?_⟩
    · rw [pow_succ,mul_comm (u^j)]
      exact mul_le_mul_of_nonneg_left (speed.trans growth) (by omega)
    · rw [Function.iterate_succ_apply',repr]
      exact Prod.ext backx backy
  · have ab : v*(-a) ≤ (u-1)*b := by nlinarith only [backy,lt]
    have nb : (-a)^2+k-4=k*b^2 := by simpa only [neg_sq] using newnorm
    have small := seed_bound hk hu unit nb (pow_le_pow_left₀ (mul_nonneg hv.le (by omega)) ab 2)
    exact ⟨a,b,1,bp,newnorm,small,by simpa using mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) (show 0 ≤ u by omega),Prod.ext backx backy⟩
termination_by y.toNat
decreasing_by omega

lemma nonsquare {n k x y : ℤ} (nn : 64 ≤ n) (kk : 4 < k) (cap : k < 256)
    (xx : x=2*n) (yy : 0 < y) (norm : x^2+k-4=k*y^2)
    {t : ℤ} (tp : 0 ≤ t) (sq : k=t^2) : False := by
  let B := t*y
  have eq : B^2=x^2+(k-4) := by dsimp [B]; rw [mul_pow,←sq]; omega
  have xp : 0 ≤ x := by omega
  have bp : 0 ≤ B := mul_nonneg tp yy.le
  have gt : x < B := by
    by_contra! h
    have hsq := pow_le_pow_left₀ bp h 2
    omega
  have factor : (B-x)*(B+x)=k-4 := by nlinarith only [eq]
  have one : 1 ≤ B-x := by omega
  have cmp := mul_le_mul_of_nonneg_right one (show 0 ≤ B+x by omega)
  rw [one_mul,factor] at cmp
  omega

theorem main : H1 → H2 → OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro cutoff search n k odd card small lo hi eq
  have nb : 64 ≤ n := by
    by_contra! h
    have tab : ∀ i : Fin 64, i.val.primeFactors.card ≠ 4 := by decide +kernel
    exact tab ⟨n,h⟩ card
  let A := OeisA224.a n
  have ap : 1 ≤ A := by
    by_contra! no
    have az : OeisA224.a n=0 := show A=0 by omega
    simp [az] at eq
    nlinarith only [eq,nb]
  have eqZ : (n:ℤ)^2=(k:ℤ)*(A:ℤ)*((A:ℤ)-1)+1 := by
    have hsub : ((A-1:ℕ):ℤ)=(A:ℤ)-1 := by rw [Nat.cast_sub ap,Nat.cast_one]
    rw [←hsub]
    exact_mod_cast eq
  let x := 2*(n:ℤ)
  let y := 2*(A:ℤ)-1
  have xp : 0 ≤ x := by dsimp [x]; positivity
  have ypos : 0 < y := by dsimp [y]; omega
  have norm : x^2+(k:ℤ)-4=(k:ℤ)*y^2 := by dsimp [x,y]; nlinarith only [eqZ]
  have kn : ¬IsSquare k := by
    rintro ⟨t,tq⟩
    exact nonsquare (by exact_mod_cast nb) (by omega) (by exact_mod_cast hi) rfl ypos norm
      (t:=(t:ℤ)) (by positivity) (by exact_mod_cast (show k=t^2 by simpa [pow_two] using tq))
  obtain ⟨u,v,ub,vb,unit,_,test⟩ := search k lo hi kn
  obtain ⟨X,Y,j,yp,ns,seed,speed,rep⟩ := reduced_orbit (k:=(k:ℤ)) (by omega) ub vb unit xp ypos norm
  have yb : y ≤ (n:ℤ) := by
    have a0 : 0 ≤ (A:ℤ)*((A:ℤ)-1) := mul_nonneg (by positivity) (by omega)
    have gap := mul_nonneg (show 0 ≤ (k:ℤ)-4 by omega) a0
    by_contra! bad
    have comp := Int.add_one_le_iff.mpr bad
    have pw := pow_le_pow_left₀ (show 0 ≤ (n:ℤ)+1 by positivity) comp 2
    dsimp [y] at pw
    nlinarith only [gap,eqZ,pw,Nat.cast_nonneg (α:=ℤ) n]
  have cong : n^2 ≡ 1 [MOD OeisA224.a n*(OeisA224.a n-1)] := by
    rw [eq, mul_assoc, Nat.ModEq]
    simp
  have bound := cutoff n odd card cong
  have upper : y ≤ ((((fun b : ℕ => 64*27^4*b^8)^[9] 1):ℕ):ℤ) := yb.trans (by exact_mod_cast bound)
  have done := test X Y j yp ns seed (speed.trans (mul_le_mul_of_nonneg_left upper (by omega)))
  rw [rep] at done
  dsimp only at done
  have recover : x.toNat/2=n := by dsimp [x]; omega
  rw [recover] at done
  have sp : ∃ p ∈ n.primeFactors, p < 65536 := by simpa [card] using small
  exact done rfl odd card sp rfl

end OMA.R_OeisA224_conjecture_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
