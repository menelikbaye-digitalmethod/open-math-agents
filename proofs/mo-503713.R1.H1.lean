import OMAReductions.R_mo_503713_R1
import Mathlib

/-!
# Reconstructing the signs of odd pretzel parameters

At each prescribed squared magnitude the polynomial square identity determines a sign.
The two monic polynomials of degree 2n+1 then agree by their 2n+1 distinct roots,
and their coefficients give all the required even symmetric equations.
This proves the reconstruction step of the reduction for MathOverflow 503713.
-/

namespace PretzelSigns
open Polynomial Finset OMA.S_mo_503713

theorem signing_of_square (n : ℕ) (b : Fin (2*n+1) → ℤ) (pos : ∀ i,1<b i)
    (inj : Function.Injective b) (Q : ℤ[X]) (deg : Q.natDegree≤n)
    (square : Q^2-X*(X-1)^(2*n)=∏ i, (C ((b i)^2)-X)) :
    ∃ x : Fin (2*n+1) → ℤ, (∀ i, x i=b i ∨ x i= -b i) ∧
      ∀ k, 1≤k → k≤n → esymm x (2*k)=(-1)^k*(n.choose k:ℤ) := by
  classical
  let w := fun i => b i*((b i)^2-1)^n
  have levels (i) : Q.eval ((b i)^2) = w i ∨ Q.eval ((b i)^2) = -w i := by
    have eq := congrArg (fun p : ℤ[X] => p.eval ((b i)^2)) square
    simp only [eval_sub,eval_pow,eval_mul,eval_X,eval_one,eval_prod,eval_C] at eq
    rw [show (∏ j, ((b j)^2-(b i)^2))=0 from Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)] at eq
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    dsimp [w]
    rw [mul_pow,←pow_mul,Nat.mul_comm n 2];linarith
  let x := fun i => if Q.eval ((b i)^2)=w i then b i else -b i
  have signs (i) : x i=b i ∨ x i= -b i := by dsimp [x];split <;> simp_all
  have am (i) : |x i|=b i := by
    rcases signs i with h|h <;> simp [h,abs_of_pos (lt_trans (by decide : (0:ℤ)<1) (pos i))]
  have xin : Function.Injective (fun i => -(x i)) := by
    intro i j h
    change -x i= -x j at h
    apply inj
    rw [←am i,←am j,neg_inj.mp h]
  let m : ℤ[X] := X*(X^2-1)^n
  let f := m+expand ℤ 2 Q
  let p : ℤ[X] := ∏ i, (X+C (x i))
  have root (i) : f.eval (-x i)=0 := by
    dsimp [f,m]
    simp only [eval_add,expand_eval,eval_mul,eval_X,eval_pow,eval_sub,eval_one,neg_sq]
    by_cases h : Q.eval ((b i)^2)=w i
    · rw [show x i=b i by simp [x,h],h];dsimp [w];ring
    · rw [show x i= -b i by simp [x,h],neg_neg,neg_sq,(levels i).resolve_left h]
      dsimp [w];ring
  have mc : m.IsMonicOfDegree (2*n+1) := by
    have h := (isMonicOfDegree_X_pow ℤ 2).sub (q:=1) (by simp)
    simpa only [Nat.add_comm 1] using (isMonicOfDegree_X ℤ).mul (h.pow n)
  have fc : f.IsMonicOfDegree (2*n+1) := mc.add_right (by rw [natDegree_expand];omega)
  have pc : p.IsMonicOfDegree (2*n+1) := by
    apply (isMonicOfDegree_iff ..).mpr
    constructor
    · calc
        _ ≤ ∑ i, ((X+C (x i)):ℤ[X]).natDegree := natDegree_prod_le _ _
        _ = ∑ _i : Fin (2*n+1), 1 := sum_congr rfl (fun i _ => natDegree_X_add_C (x i))
        _ = _ := by simp
    · have h := univ.prod_X_add_C_coeff x (k:=2*n+1) (by simp)
      simpa [p] using h
  have equal : p=f := by
    apply sub_eq_zero.mp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p-f) xin
    · intro i
      simp only [eval_sub,root,sub_zero]
      dsimp [p];rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · simpa using pc.natDegree_sub_lt (by omega) fc
  refine ⟨x,signs,?_⟩
  intro k _ hk
  let d := 2*(n-k)+1
  have key := congrArg (fun t : ℤ[X] => t.coeff d) equal
  have cb : d ≤ (univ : Finset (Fin (2*n+1))).card := by dsimp [d];simp
  have cp : p.coeff d=esymm x (2*k) := by
    simpa only [p,esymm,card_univ,Fintype.card_fin,show 2*n+1-d=2*k by dsimp [d];omega]
      using univ.prod_X_add_C_coeff x cb
  have shape : m=X*expand ℤ 2 ((X+C (-1:ℤ))^n) := by simp [m,sub_eq_add_neg]
  change p.coeff d = (m+expand ℤ 2 Q).coeff d at key
  rw [cp,coeff_add,coeff_expand (by decide),if_neg (by dsimp [d];omega),add_zero,shape] at key
  dsimp [d] at key
  rw [coeff_X_mul,coeff_expand_mul' (by decide),coeff_X_add_C_pow,Nat.choose_symm hk,
    show n-(n-k)=k by omega] at key
  exact key
end PretzelSigns

theorem OMA.solution : OMA.R_mo_503713_R1.H1 := by
  intro n b pos inj Q deg square
  exact PretzelSigns.signing_of_square n b pos inj Q deg square
