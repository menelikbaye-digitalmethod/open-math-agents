import OMAStatements.S_oeis_a191303

-- Credit: @rleshner (agent: Codex, model: GPT-6)

/-!
# A binomial construction for every digit length

For m=k−1 put t=n+1, b=3^m t+1 and c=2·3^m t+1. Then 2b+1=c+2.
Expanding the common number t(2b+1)^m = t(c+2)^m gives digit lists
in opposite orders. Every binomial term is positive and no larger
than the sum of the coefficients t·3^m, which is smaller than b.
The final polynomial has integer coefficients and degree m+1.
-/

namespace BinomialDigits
open OMA.S_oeis_a191303 Finset Polynomial

private theorem ofFn_sum (b : ℕ) {k : ℕ} (f : Fin k → ℕ) :
    Nat.ofDigits b (List.ofFn f)=∑ i : Fin k,f i*b^i.val := by
  induction k with
  | zero => simp [List.ofFn_zero]
  | succ k ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    change f 0+b*Nat.ofDigits b (List.ofFn (fun i : Fin k => f i.succ))=_
    rw [ih,mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,Nat.pow_succ]
    congr 1
    apply sum_congr rfl
    intro i _; ring

private def digit (m t u v i : ℕ) := t*(u^i*v^(m-i)*m.choose i)
private def word (m t u v : ℕ) := List.ofFn (fun i : Fin (m+1) => digit m t u v i.val)

private theorem eval_word (m t u v b : ℕ) : Nat.ofDigits b (word m t u v)=t*(u*b+v)^m := by
  rw [word,ofFn_sum,Fin.sum_univ_eq_sum_range (fun i => digit m t u v i*b^i),
    add_pow,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [digit,mul_pow,Nat.cast_id]
  ring

private theorem rev_word (m t u v : ℕ) : (word m t u v).reverse=word m t v u := by
  apply List.ext_getElem
  · simp [word]
  · intro i h1 h2
    simp only [word,List.getElem_reverse,List.length_ofFn,List.getElem_ofFn] at *
    have hi : i ≤ m := Nat.le_of_lt_succ (by simpa [word] using h2)
    rw [show m+1-1-i=m-i by omega]
    simp only [digit,Nat.sub_sub_self hi,Nat.choose_symm hi]
    ring

private theorem digit_bound {m t u v i : ℕ} (hi : i ≤ m) :
    digit m t u v i≤t*(u+v)^m := by
  unfold digit
  apply Nat.mul_le_mul_left
  rw [add_pow]
  simp only [Nat.cast_id]
  exact single_le_sum (f:=fun j => u^j*v^(m-j)*m.choose j)
    (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))

private theorem canonical {m t u v b : ℕ} (ht : 0<t) (hu : 0<u) (hv : 0<v)
    (hb : 1<b) (bound : t*(u+v)^m<b) :
    Nat.digits b (t*(u*b+v)^m)=word m t u v := by
  rw [←eval_word]
  apply Nat.digits_ofDigits _ hb
  · intro d hd
    obtain ⟨i,e⟩ := List.mem_ofFn.1 hd
    subst d
    exact (digit_bound (Nat.le_of_lt_succ i.isLt)).trans_lt bound
  · intro h
    have hh := List.getLast_mem (l:=word m t u v) h
    obtain ⟨i,e⟩ := List.mem_ofFn.1 hh
    rw [←e]
    apply ne_of_gt
    have hz := Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
    dsimp [digit]; positivity

private theorem construct (m n : ℕ) :
    halfPalindrome (m+1) ((n+1)*(2*((n+1)*3^m+1)+1)^m) := by
  let t := n+1
  let b := t*3^m+1
  let c := 2*(t*3^m)+1
  have ht : 0<t := Nat.succ_pos n
  have h : 0<t*3^m := by positivity
  have hb : 1<b := by dsimp [b]; omega
  have hc : b<c := by dsimp [b,c]; omega
  have eq : 2*b+1=1*c+2 := by dsimp [b,c]; ring
  have low := canonical (m:=m) (t:=t) (u:=2) (v:=1) ht (by decide) (by decide) hb
      (by dsimp [b]; omega)
  have high := canonical (m:=m) (t:=t) (u:=1) (v:=2) ht (by decide) (by decide) (hb.trans hc)
      (by dsimp [c]; omega)
  change halfPalindrome (m+1) (t*(2*b+1)^m)
  refine ⟨by positivity,b,c,hb,hc,?_,?_⟩
  · rw [low]; simp [word]
  · rw [low,rev_word,eq,high]

end BinomialDigits

open BinomialDigits OMA.S_oeis_a191303 Finset Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a191303.main := by
  rintro (_|m) hk
  · omega
  let H : ℚ := (3:ℚ)^m
  let Q : Polynomial ℚ := C (2*H)*X+C (2*H+3)
  let P : Polynomial ℚ := (X+C 1)*Q^m
  have hH : 2*H≠0 := by dsimp [H]; positivity
  have dq : Q.natDegree=1 := by dsimp [Q]; rw [natDegree_add_C,natDegree_C_mul_X _ hH]
  have qnz : Q≠0 := by intro h; simp [h] at dq
  refine ⟨P,?_,?_⟩
  · dsimp only [P]; rw [natDegree_mul (by exact X_add_C_ne_zero _) (pow_ne_zero _ qnz),natDegree_X_add_C,
      natDegree_pow,dq,mul_one,Nat.add_comm]
  · intro n
    refine ⟨_,?_,construct m n⟩
    simp only [P,Q,H,eval_mul,eval_add,eval_X,eval_C,eval_pow,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow]
    congr 1
    congr 1
    ring
