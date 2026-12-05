import OMAStatements.S_oeis_a007299
import Mathlib.Algebra.BigOperators.ModEq

namespace OMA.R_oeis_a007299_R1
open Matrix Finset OMA.S_oeis_a007299
open scoped Matrix

/-- Construct all but two orthogonal sign rows. -/
def H1 : Prop := ∀ k : ℕ, ∃ A : Matrix (Fin (4*k+2)) (Fin (4*k+4)) ℤ,
  (∀ i j, A i j=1 ∨ A i j= -1) ∧ A*A.transpose=(4*(k:ℤ)+4) • 1

/-- Extend a partial Hadamard matrix of deficiency two by one sign row. -/
def H2 : Prop := ∀ (k : ℕ) (A : Matrix (Fin (4*k+2)) (Fin (4*k+4)) ℤ),
  (∀ i j, A i j=1 ∨ A i j= -1) → A*A.transpose=(4*(k:ℤ)+4) • 1 →
  ∃ v : Fin (4*k+4) → ℤ, (∀ j, v j=1 ∨ v j= -1) ∧ ∀ i, (∑ j, A i j*v j)=0

lemma adjoin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (gram : A*A.transpose=(n:ℤ) • 1) (v : Fin n → ℤ)
    (signs : ∀ j, v j=1 ∨ v j= -1) (orth : ∀ i, (∑ j, A i j*v j)=0) :
    let C : Matrix (Fin (m+1)) (Fin n) ℤ := Fin.cons v A
    C*C.transpose=(n:ℤ) • 1 := by
  intro C
  ext i l
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) l
  · have sq (j : Fin n) : v j*v j=1 := by rcases signs j with h|h <;> rw [h] <;> norm_num
    change (∑ j, v j*v j) = _
    simp [sq]
  · change (∑ j, v j*A l j) = _
    simpa [eq_comm,mul_comm] using orth l
  · change (∑ j, A i j*v j) = _
    simpa using orth i
  · change (∑ j, A i j*A l j) = _
    simpa [Matrix.mul_apply,Matrix.one_apply,Matrix.smul_apply] using congrFun (congrFun gram i) l

/-- A column of the complementary Gram matrix is a sign vector in the nullspace. -/
lemma missing_row {m : ℕ} (hm : Odd m) (A : Matrix (Fin m) (Fin (m+1)) ℤ)
    (signs : ∀ i j, A i j=1 ∨ A i j= -1)
    (gram : A*A.transpose=((m:ℤ)+1) • 1) :
    ∃ v : Fin (m+1) → ℤ, (∀ j, v j=1 ∨ v j= -1) ∧ ∀ i, (∑ j, A i j*v j)=0 := by
  let c : ℤ := m+1
  let G := A.transpose*A
  let P : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := c • 1 - G
  have ag : A*G=c • A := by dsimp [G]; rw [← Matrix.mul_assoc,gram,Matrix.smul_mul,Matrix.one_mul]
  have gg : G*G=c • G := by
    change (A.transpose*A)*G=c • (A.transpose*A)
    rw [Matrix.mul_assoc,ag,Matrix.mul_smul]
  have pp : P*P=c • P := by
    dsimp only [P]
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,Matrix.one_mul,Matrix.mul_one,gg,smul_sub]
    abel
  have ap : A*P=0 := by dsimp only [P]; rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,ag,sub_self]
  have symmP (i j : Fin (m+1)) : P i j=P j i := by
    simp only [P,G,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.mul_apply,Matrix.transpose_apply]
    simp [mul_comm,eq_comm]
  have diag (i : Fin (m+1)) : P i i=1 := by
    have sq (r : Fin m) : A r i*A r i=1 := by rcases signs r i with h|h <;> rw [h] <;> norm_num
    simp only [P,G,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,if_true,Matrix.mul_apply,Matrix.transpose_apply,sq]
    simp [c]
  have nz (i j : Fin (m+1)) : P i j ≠ 0 := by
    by_cases e : i=j
    · subst j; rw [diag]; decide
    have mod : (∑ r, A r i*A r j) ≡ (∑ _r : Fin m, (1:ℤ)) [ZMOD 2] := by
      apply Int.ModEq.sum
      intro r _
      rcases signs r i with h|h <;> rcases signs r j with t|t <;> rw [h,t] <;> decide
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at mod
    obtain ⟨b,hb⟩ := hm
    have hm' : (m:ℤ)=2*(b:ℤ)+1 := by exact_mod_cast hb
    simp only [P,G,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,if_neg e,smul_zero,zero_sub,Matrix.mul_apply,Matrix.transpose_apply,neg_ne_zero]
    unfold Int.ModEq at mod
    omega
  have psign (i j : Fin (m+1)) : P i j=1 ∨ P i j= -1 := by
    have val := congrFun (congrFun pp i) i
    change (∑ t, P i t*P t i) = c*P i i at val
    simp_rw [fun t => symmP t i] at val
    rw [diag] at val
    have nonneg (t : Fin (m+1)) : 0 ≤ P i t*P i t-1 := by
      have pos := mul_self_pos.mpr (nz i t)
      omega
    have zero : (∑ t, (P i t*P i t-1))=0 := by
      rw [sum_sub_distrib,val]
      simp [c]
    have sq := (sum_eq_zero_iff_of_nonneg (fun t _ => nonneg t)).mp zero j (mem_univ j)
    have fact : (P i j-1)*(P i j+1)=0 := by nlinarith
    rcases mul_eq_zero.mp fact with h|h <;> omega
  exact ⟨fun j => P j 0,fun j => psign j 0,fun i => congrFun (congrFun ap i) 0⟩

lemma positive_count (n : ℕ) (h : ∃ A : Matrix (Fin (4*n)) (Fin (4*n)) ℤ, IsHadamardMatrix A) :
    0 < a n := by
  let X := {H : Matrix (Fin (4*n)) (Fin (4*n)) ℤ // IsHadamardMatrix H}
  let enc (H : X) := fun i j => decide (H.val i j=1)
  have inj : Function.Injective enc := by
    intro H K eq
    apply Subtype.ext
    ext i j
    have cij := congrFun (congrFun eq i) j
    change decide (H.val i j=1)=decide (K.val i j=1) at cij
    rcases H.property.1 i j with h|h <;> rcases K.property.1 i j with g|g <;> simp_all
  obtain ⟨A,hA⟩ := h
  exact Nat.card_pos_iff.mpr ⟨⟨⟨A,hA⟩⟩,Finite.of_injective enc inj⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007299.main := by
  intro construct extend n
  apply positive_count
  cases n with
  | zero => exact ⟨0,fun i => Fin.elim0 i,by simp⟩
  | succ k =>
    obtain ⟨A,hA,gA⟩ := construct k
    obtain ⟨v,hv,ov⟩ := extend k A hA gA
    let B : Matrix (Fin (4*k+3)) (Fin (4*k+4)) ℤ := Fin.cons v A
    have sb (i j) : B i j=1 ∨ B i j= -1 := Fin.cases (hv j) (fun a => hA a j) i
    have gb : B*B.transpose=(4*(k:ℤ)+4) • 1 := by
      simpa [B] using adjoin A (by simpa using gA) v hv ov
    obtain ⟨w,hw,ow⟩ := missing_row (m := 4*k+3) ⟨2*k+1,by omega⟩ B sb (by convert gb using 2 <;> push_cast <;> ring)
    rw [show 4*(k+1)=4*k+4 by omega]
    exact ⟨Fin.cons w B,fun i j => Fin.cases (hw j) (fun t => sb t j) i,
      adjoin B (by simpa using gb) w hw ow⟩

end OMA.R_oeis_a007299_R1
