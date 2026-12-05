import OMAStatements.S_mo_503713
import Mathlib

/-!
# An unsigned polynomial-square test for pretzel parameters

Yury Belousov asks whether every rank n > 2 admits 2n+1 odd integers,
each different from 1, with prescribed even elementary symmetric functions.

Fix candidate magnitudes bᵢ. The theorem proves that distinct odd bᵢ > 1
admit a valid signing precisely when Z(Z−1)^(2n) + ∏ᵢ (bᵢ²−Z) is the
square of an integer polynomial of degree at most n. Evaluating a square
root at bᵢ² determines the sign of each parameter. The resulting monic
polynomial is identified with the product of its linear factors at all
2n+1 distinct roots. Changing the square root's global sign changes every
parameter's sign together. The companion H1 file proves reconstruction. H2 asks for unsigned
magnitudes passing the square test at each rank above two.

The odd-polynomial formulation is in the MathOverflow discussion by Belousov
and Fedor Petrov. On the project board @thejaytang already proved the finer
ordered sign pattern. This reduction uses direct algebraic reconstruction.
Existence in rank above two remains open. Source: https://mathoverflow.net/questions/503713
-/

namespace PretzelSigns
open Polynomial Finset OMA.S_mo_503713

theorem odd_coefficients (n : ℕ) (x : Fin (2*n+1) → ℤ)
    (h : ∀ k, 1≤k → k≤n → esymm x (2*k)=(-1)^k*(n.choose k:ℤ))
    (j : ℕ) :
    (∏ i, (X+C (x i))).coeff (2*j+1) = (X*(X^2-1)^n : ℤ[X]).coeff (2*j+1) := by
  let p : ℤ[X] := ∏ i, (X+C (x i))
  have cap : p.natDegree ≤ 2*n+1 := calc
    _ ≤ ∑ i, ((X+C (x i)):ℤ[X]).natDegree := natDegree_prod_le _ _
    _ = ∑ _i : Fin (2*n+1), 1 := sum_congr rfl (fun i _ => natDegree_X_add_C (x i))
    _ = _ := by simp
  have shape : (X*(X^2-1)^n : ℤ[X])=X*expand ℤ 2 ((X+C (-1:ℤ))^n) := by simp [sub_eq_add_neg]
  rw [shape,coeff_X_mul,coeff_expand_mul' (by decide),coeff_X_add_C_pow]
  by_cases le : j≤n
  · have eq : esymm x (2*(n-j))=(-1)^(n-j)*(n.choose (n-j):ℤ) := by
      by_cases same : j=n
      · subst j;simp [esymm]
      · exact h _ (by omega) (by omega)
    rw [←Nat.choose_symm le, ←eq]
    have b : 2*j+1 ≤ (univ : Finset (Fin (2*n+1))).card := by simp;omega
    simpa only [esymm,card_univ,Fintype.card_fin,show 2*n+1-(2*j+1)=2*(n-j) by omega]
      using univ.prod_X_add_C_coeff x b
  · change p.coeff _ = _
    rw [coeff_eq_zero_of_natDegree_lt (by omega),Nat.choose_eq_zero_of_lt (by omega : n<j)]
    simp

theorem square_profile_of_equations (n : ℕ) (x : Fin (2*n+1) → ℤ)
    (h : ∀ k, 1≤k → k≤n → esymm x (2*k)=(-1)^k*(n.choose k:ℤ)) :
    ∃ Q : ℤ[X], Q.natDegree ≤ n ∧
      (∏ i, (X+C (x i))) = X*(X^2-1)^n + expand ℤ 2 Q ∧
      Q^2-X*(X-1)^(2*n) = ∏ i, (C ((x i)^2)-X) := by
  classical
  let p : ℤ[X] := ∏ i, (X+C (x i))
  let m : ℤ[X] := X*(X^2-1)^n
  let Q := contract 2 (p-m)
  have expn : expand ℤ 2 Q=p-m := by
    ext d
    obtain ⟨j,eq|eq⟩ := Nat.even_or_odd' d
    · subst d
      rw [coeff_expand_mul' (by decide)]
      exact (coeff_contract (by decide) _ _).trans (by rw [Nat.mul_comm])
    · subst d
      rw [coeff_expand (by decide),if_neg (by omega),coeff_sub]
      simp only [p,m,odd_coefficients n x h j,sub_self]
  have pcap : p.natDegree ≤ 2*n+1 := calc
    _ ≤ ∑ i, ((X+C (x i)):ℤ[X]).natDegree := natDegree_prod_le _ _
    _ = ∑ _i : Fin (2*n+1), 1 := sum_congr rfl (fun i _ => natDegree_X_add_C (x i))
    _ = _ := by simp
  have b : ((X:ℤ[X])^2-1).natDegree ≤ 2 := (natDegree_sub_le ..).trans (by simp)
  have mcap : m.natDegree ≤ 2*n+1 := by
    have e := natDegree_pow_le (p:=(X:ℤ[X])^2-1) (n:=n)
    have g := natDegree_mul_le (p:=X) (q:=((X:ℤ[X])^2-1)^n)
    rw [natDegree_X] at g
    have c := Nat.mul_le_mul_left n b
    dsimp [m];omega
  have dcap := (natDegree_sub_le (p:=p) (q:=m)).trans (max_le pcap mcap)
  rw [←expn,natDegree_expand] at dcap
  have form : p=m+expand ℤ 2 Q := by rw [expn];ring
  refine ⟨Q,by omega,form,?_⟩
  have even : (expand ℤ 2 Q).comp (-X)=expand ℤ 2 Q := by
    rw [expand_eq_comp_X_pow,comp_assoc,pow_comp,X_comp,neg_sq]
  have odd : m.comp (-X) = -m := by simp [m,mul_comp,pow_comp,sub_comp]
  have flip : p.comp (-X) = -m+expand ℤ 2 Q := by rw [form,add_comp,odd,even]
  have prod : p*p.comp (-X)= ∏ i, ((C (x i))^2-X^2) := by
    dsimp [p]
    rw [Polynomial.prod_comp,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [add_comp,X_comp,C_comp]
    ring
  apply expand_injective (n:=2) (by decide)
  calc
    _ = (expand ℤ 2 Q)^2-m^2 := by
      simp only [map_sub,map_pow,map_mul,expand_X,map_one,m,mul_pow]
      rw [Nat.mul_comm 2 n,pow_mul]
    _ = p*p.comp (-X) := by rw [flip,form];ring
    _ = ∏ i, ((C (x i))^2-X^2) := prod
    _ = _ := by simp
end PretzelSigns


namespace PretzelSigns
open Polynomial Finset OMA.S_mo_503713

theorem magnitude_conditions {n : ℕ} (hn : 0<n) (x : Fin (2*n+1) → ℤ)
    (odd : ∀ i,Odd (x i)) (one : ∀ i,x i≠1)
    (h : ∀ k, 1≤k → k≤n → esymm x (2*k)=(-1)^k*(n.choose k:ℤ)) :
    (∀ i, 1 < |x i|) ∧ Function.Injective (fun i => |x i|) := by
  obtain ⟨Q,_,form,_⟩ := square_profile_of_equations n x h
  have nz (i) : x i≠0 := by obtain ⟨c,e⟩ := odd i;omega
  have anch (i) : (∏ j ∈ univ.erase i,(x i+x j))=((x i)^2-1)^n := by
    have atneg := congrArg (fun p : ℤ[X] => p.eval (-(x i))) form
    have atpos := congrArg (fun p : ℤ[X] => p.eval (x i)) form
    simp only [eval_prod,eval_add,eval_X,eval_C,eval_mul,eval_pow,eval_sub,eval_one,expand_eval,neg_sq] at atneg atpos
    have vanish : (∏ j,(-x i+x j))=0 := prod_eq_zero (mem_univ i) (neg_add_cancel _)
    rw [vanish] at atneg
    rw [←mul_prod_erase univ (fun j => x i+x j) (mem_univ i)] at atpos
    apply mul_left_cancel₀ (show x i+x i≠0 by have := nz i;omega)
    linarith only [atneg,atpos]
  have minus (i) : x i≠ -1 := by
    intro e
    have z := anch i
    rw [e] at z
    simp only [even_two.neg_pow,one_pow,sub_self,zero_pow hn.ne'] at z
    obtain ⟨j,_,eq⟩ := prod_eq_zero_iff.mp z
    exact one j (by omega)
  have large (i) : 1 < |x i| := by have := nz i; have := one i;have := minus i;rw [lt_abs];omega
  refine ⟨large,?_⟩
  intro i j same
  by_contra ne
  have dvd : x i+x j ∣ ((x i)^2-1)^n := by
    rw [←anch];exact dvd_prod_of_mem _ (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩)
  have base : IsCoprime (x i) (x i^2-1) := ⟨x i,-1,by ring⟩
  have cp : IsCoprime (x i) (x j) := IsCoprime.of_mul_add_right_right (z:=1)
    (by simpa using (base.pow_right (n:=n)).of_isCoprime_of_dvd_right dvd)
  have divides : x i ∣ x j := by
    rcases abs_eq_abs.mp same with a|a
    · rw [a]
    · rw [a];simp
  have unit := Int.isUnit_iff.mp (cp.isUnit_of_dvd divides)
  exact unit.elim (one i) (minus i)
end PretzelSigns

namespace PretzelSigns
open Polynomial Finset OMA.S_mo_503713

/-- For any fixed assignment of absolute values to indices, the two possible
signings differ by a global sign. This also follows from the sorted sign law,
but here it follows directly from uniqueness of the polynomial square root. -/
theorem signing_unique {n : ℕ} (hn : 0<n) (x y : Fin (2*n+1) → ℤ)
    (odd : ∀ i,Odd (x i)) (one : ∀ i,x i≠1) (mag : ∀ i, |x i|=|y i|)
    (hx : ∀ k, 1≤k → k≤n → esymm x (2*k)=(-1)^k*(n.choose k:ℤ))
    (hy : ∀ k, 1≤k → k≤n → esymm y (2*k)=(-1)^k*(n.choose k:ℤ)) :
    x=y ∨ x= -y := by
  obtain ⟨Q,_,fx,qx⟩ := square_profile_of_equations n x hx
  obtain ⟨R,_,fy,qy⟩ := square_profile_of_equations n y hy
  have sq (i) : (x i)^2=(y i)^2 := by rw [←sq_abs (x i),mag, sq_abs]
  simp_rw [sq] at qx
  have equal : Q^2=R^2 := sub_left_inj.mp (qx.trans qy.symm)
  have coord (z : Fin (2*n+1) → ℤ) (T : ℤ[X])
      (form : (∏ i, (X+C (z i))) = X*(X^2-1)^n + expand ℤ 2 T) (i) :
      T.eval ((z i)^2) = z i*((z i)^2-1)^n := by
    have e := congrArg (fun p : ℤ[X] => p.eval (-z i)) form
    simp only [eval_prod,eval_add,eval_X,eval_C,eval_mul,eval_pow,eval_sub,eval_one,expand_eval,neg_sq] at e
    have v : (∏ j,(-z i+z j))=0 := prod_eq_zero (mem_univ i) (neg_add_cancel _)
    rw [v] at e;linarith only [e]
  have high := (magnitude_conditions hn x odd one hx).1
  have nonzero (i) : ((y i)^2-1)^n ≠ 0 := by
    apply pow_ne_zero
    have h := high i
    rw [mag] at h
    rcases lt_abs.mp h with h|h <;> nlinarith [sq_nonneg (y i-1),sq_nonneg (y i+1)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp equal with same|neg
  · left;funext i
    apply mul_right_cancel₀ (nonzero i)
    have e := coord x Q fx i
    rw [sq,same,coord y R fy] at e
    exact e.symm
  · right;funext i
    change x i= -(y i)
    apply mul_right_cancel₀ (nonzero i)
    have e := coord x Q fx i
    rw [sq,neg,eval_neg,coord y R fy] at e
    simpa only [neg_mul] using e.symm
end PretzelSigns

namespace OMA.R_mo_503713_R1
open Polynomial Finset OMA.S_mo_503713 PretzelSigns

/-- The square test reconstructs the signs and all even symmetric coefficients. -/
def H1 : Prop := ∀ (n : ℕ) (b : Fin (2*n+1) → ℤ), (∀ i,1<b i) →
  Function.Injective b → ∀ Q : ℤ[X], Q.natDegree≤n →
  Q^2-X*(X-1)^(2*n)=(∏ i, (C ((b i)^2)-X)) →
  ∃ x : Fin (2*n+1) → ℤ, (∀ i,x i=b i ∨ x i= -b i) ∧
    ∀ k, 1≤k → k≤n → esymm x (2*k)=(-1)^k*(n.choose k:ℤ)

/-- The open step asks only for unsigned magnitudes for which the prescribed polynomial is a square. -/
def H2 : Prop := ∀ n : ℕ, 2<n → ∃ b : Fin (2*n+1) → ℤ, (∀ i,Odd (b i) ∧ 1<b i) ∧
  Function.Injective b ∧ ∃ Q : ℤ[X], Q.natDegree≤n ∧
  Q^2-X*(X-1)^(2*n)=(∏ i, (C ((b i)^2)-X))

theorem square_necessary (given : type_of% @OMA.S_mo_503713.main) : H2 := by
  intro n hn
  obtain ⟨x,odd,one,h⟩ := given n hn
  obtain ⟨pos,inj⟩ := magnitude_conditions (by omega : 0<n) x odd one h
  obtain ⟨Q,deg,_,square⟩ := square_profile_of_equations n x h
  refine ⟨fun i => |x i|,?_,inj,Q,deg,?_⟩
  · intro i
    refine ⟨?_,pos i⟩
    rcases le_or_gt 0 (x i) with p|p
    · simpa [abs_of_nonneg p] using odd i
    · simpa [abs_of_neg p] using (odd i).neg
  · simpa only [sq_abs] using square

theorem main : H1 → H2 → type_of% @OMA.S_mo_503713.main := by
  intro h1 h2 n hn
  obtain ⟨b,good,inj,Q,deg,square⟩ := h2 n hn
  obtain ⟨x,signs,h⟩ := h1 n b (fun i => (good i).2) inj Q deg square
  refine ⟨x,?_,?_,h⟩
  · intro i
    rcases signs i with p|p
    · rw [p];exact (good i).1
    · rw [p];exact (good i).1.neg
  · intro i
    have pos := (good i).2
    rcases signs i with p|p <;> omega

end OMA.R_mo_503713_R1
