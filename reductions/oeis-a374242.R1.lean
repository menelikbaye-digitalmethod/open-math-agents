import OMAStatements.S_oeis_a374242
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Dist
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
The matrix for the identity permutation sends every integral vector onto the
whole integer lattice in dimensions divisible by four. Its second row differences
act on a vector as x(i) + x(i+2), so a two-step recurrence solves every row up
to an affine error. Two period-four vectors correct the intercept and slope.
Every even determinant is divisible by four: reversal splits its determinant into two
factors that agree modulo two. For dimension 15, cycling the last three diagonal values gives an integral
inverse. Explicit small determinants also settle dimensions 3, 5, 7, 11, and 19.
In dimension 6 the two three-by-three reversal factors give a direct check of all 120 cases.
A modular sieve over the 8! and 9! off-diagonal orders gives exact minima 5 and 9
in dimensions 9 and 10, respectively.
In odd dimensions the identity has absolute determinant 2⌊n/4⌋+1. In dimensions
n=4k+2≥6, swapping the final two diagonal values gives absolute determinant 9.
A Schur complement with upper-left entry 0 and off-diagonal entries 3 proves this bound.
In dimension 13 an integral right inverse certifies a determinant of absolute value one.
In every dimension 24r+11, rotate the last 6r+3 off-diagonals one place to the left.
Consecutive row and column differences leave a bordered sparse matrix. The middle
recurrence has period four and the two outer recurrences propagate in blocks of six.
Their boundary equations give a trivial kernel over each prime field, so the
integer determinant is a unit.
-/

open scoped BigOperators
open Finset Matrix OMA.S_oeis_a374242
namespace OMA.A374242.Natural
open Finset OMA.S_oeis_a374242

set_option maxHeartbeats 5000000 in
/-- Taking consecutive second row differences and applying the inverse of
`x i ↦ x i + x (i-2)` leaves an identity block and a two by two corner.
Four successive terms in each corner sum give the same increment. -/
private theorem natural_determinants :
    (∀ h : ℕ, (toep (n:=4*h+1) (Equiv.refl _)).det=2*(h:ℤ)+1) ∧
    (∀ h : ℕ, (toep (n:=4*h+3) (Equiv.refl _)).det= -(2*(h:ℤ)+1)) := by
  let kernel (i j : ℕ) : ℤ :=
    if i<j then 0 else if (i-j)%4=0 then 1 else if (i-j)%4=2 then -1 else 0
  let initial (r i : ℕ) : ℤ :=
    if r=0 then (if i=0 then 1 else (i:ℤ)) else (if 2 ≤ i then -1 else 0)
  let corner (n r j : ℕ) : ℤ := ∑ i ∈ range n, initial r i * kernel i j
  have kernel_diag (i : ℕ) : kernel i i=1 := by simp [kernel]
  have step_two (i j : ℕ) (h : 2 ≤ i) :
      kernel i j+kernel (i-2) j=if i=j then 1 else 0 := by
    unfold kernel
    split_ifs <;> omega
  have corner_four (h r j : ℕ) (hr : r ≤ 1) (hj : j ≤ 1) :
      corner (4*(h+1)+5) r j=corner (4*h+5) r j+
        (if r=0 then (if j=0 then 2 else -2) else 0) := by
    have hlen : 4*(h+1)+5=4*h+5+1+1+1+1 := by omega
    rw [hlen]
    simp only [corner,Finset.sum_range_succ]
    -- Expanding all four new terms leaves a constant in each of the four cells.
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;>
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      simp (disch := omega) [initial,kernel] <;> omega
  have corner_three (h r j : ℕ) (hr : r ≤ 1) (hj : j ≤ 1) :
      corner (4*(h+1)+3) r j=corner (4*h+3) r j+
        (if r=0 then (if j=0 then -2 else 2) else 0) := by
    have hlen : 4*(h+1)+3=4*h+3+1+1+1+1 := by omega
    rw [hlen]
    simp only [corner,Finset.sum_range_succ]
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;>
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      simp (disch := omega) [initial,kernel] <;> omega
  have corners_one (h : ℕ) : corner (4*h+5) 0 0 = 2*(h:ℤ)+3 ∧
      corner (4*h+5) 1 0=0 ∧ corner (4*h+5) 1 1=1 := by
    induction h with
    | zero => decide
    | succ h ih =>
      have a := corner_four h 0 0 (by decide) (by decide)
      have b := corner_four h 1 0 (by decide) (by decide)
      have c := corner_four h 1 1 (by decide) (by decide)
      simp only [↓reduceIte, Nat.one_ne_zero] at a b c
      exact ⟨by omega,by omega,by omega⟩
  have corners_three (h : ℕ) : corner (4*h+3) 0 1=2*(h:ℤ)+1 ∧
      corner (4*h+3) 1 0=1 ∧ corner (4*h+3) 1 1=0 := by
    induction h with
    | zero => decide
    | succ h ih =>
      have a := corner_three h 0 1 (by decide) (by decide)
      have b := corner_three h 1 0 (by decide) (by decide)
      have c := corner_three h 1 1 (by decide) (by decide)
      simp only [↓reduceIte,Nat.one_ne_zero] at a b c
      exact ⟨by omega,by omega,by omega⟩
  let entry (i j : ℕ) : ℤ :=
    if i=j then 1 else if i<j then (j:ℤ)-i else (i:ℤ)-j
  have entry_refl {n : ℕ} (i j : Fin n) :
      toep (Equiv.refl (Fin (n-1))) i j = entry i j := by
    change (if _ then _ else if _ : _ then _ else _) = _
    simp only [Equiv.refl_apply]
    unfold entry
    have hi := i.isLt
    have hj := j.isLt
    have habs := Int.natCast_natAbs ((i.val:ℤ)-j.val)
    by_cases h : 0 ≤ (i.val:ℤ)-j.val
    · rw [abs_of_nonneg h] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
    · rw [abs_of_neg (by omega : (i.val:ℤ)-j.val < 0)] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
  let prev {n : ℕ} (h : ℕ) (i : Fin n) : Fin n := ⟨i.val-h,by have := i.isLt; omega⟩
  let delta (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    (if j=i then 1 else 0) -
    (if j=prev 1 i then (if i.val=0 then 0 else if i.val=1 then 1 else 2) else 0) +
    (if j=prev 2 i then (if 2 ≤ i.val then 1 else 0) else 0)
  let green (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => kernel i.val j.val
  have det_green (n : ℕ) : (green n).det=1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [green,kernel_diag]
    · intro i j h
      change i.val < j.val at h
      exact if_pos h
  have det_delta (n : ℕ) : (delta n).det=1 := by
    have diag (i : Fin n) : delta n i i=1 := by
      simp only [delta,Matrix.of_apply,↓reduceIte,Fin.ext_iff,prev]
      split_ifs <;> omega
    rw [Matrix.det_of_isLowerTriangular]
    · simp [diag]
    · intro i j h
      change i.val < j.val at h
      simp only [delta,Matrix.of_apply,Fin.ext_iff,prev]
      split_ifs <;> omega
  have delta_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
      (delta n*M) i j = M i j -
        (if i.val=0 then 0 else if i.val=1 then 1 else 2) * M (prev 1 i) j +
        (if 2 ≤ i.val then 1 else 0) * M (prev 2 i) j := by
    simp [Matrix.mul_apply,delta,sub_mul,add_mul,ite_mul,
      Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have rows {n : ℕ} (i j : Fin n) :
      (delta n*toep (n:=n) (Equiv.refl _)) i j =
        if i.val<2 then initial i.val j.val
        else (if j=i then 1 else 0)+(if j=prev 2 i then 1 else 0) := by
    rw [delta_mul]
    simp only [entry_refl,Fin.ext_iff,prev]
    by_cases hi : i.val<2
    · rw [if_pos hi]
      rcases (show i.val=0 ∨ i.val=1 by omega) with h|h <;>
        simp only [h,initial,entry] <;> split_ifs <;> first | contradiction | omega
    · rw [if_neg hi,if_neg (by omega : i.val≠0),if_neg (by omega : i.val≠1),if_pos (by omega : 2 ≤ i.val),one_mul]
      have diff (a b : ℕ) : entry (a+2) b - 2*entry (a+1) b + entry a b =
          (if b=a+2 then 1 else 0)+(if b=a then 1 else 0) := by
        unfold entry
        split_ifs <;> omega
      have h := diff (i.val-2) j.val
      rwa [show i.val-2+2=i.val by omega,show i.val-2+1=i.val-1 by omega] at h
  have transformed_low {n : ℕ} (i j : Fin n) (hi : 2 ≤ i.val) :
      (delta n*toep (n:=n) (Equiv.refl _)*green n) i j = if i=j then 1 else 0 := by
    rw [Matrix.mul_apply]
    simp only [rows,if_neg (by omega : ¬i.val<2),add_mul,
      ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    simpa only [green,Matrix.of_apply,prev,Fin.ext_iff] using step_two i.val j.val hi
  have transformed_high {n : ℕ} (i j : Fin n) (hi : i.val<2) :
      (delta n*toep (n:=n) (Equiv.refl _)*green n) i j=corner n i.val j.val := by
    rw [Matrix.mul_apply]
    simp only [rows,if_pos hi,green,Matrix.of_apply,corner]
    exact Fin.sum_univ_eq_sum_range (fun z => initial i.val z * kernel z j.val) n
  have determinant_corner (n : ℕ) (hn : 2 ≤ n) :
      (toep (n:=n) (Equiv.refl _)).det =
        corner n 0 0 * corner n 1 1 - corner n 0 1 * corner n 1 0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    let A := toep (n:=2+m) (Equiv.refl _)
    let M := delta (2+m)*A*green (2+m)
    let e : Fin 2 ⊕ Fin m ≃ Fin (2+m) := finSumFinEquiv
    let X : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => corner (2+m) i.val j.val
    let Y : Matrix (Fin 2) (Fin m) ℤ := Matrix.of fun i j => M (e (.inl i)) (e (.inr j))
    have h : M.submatrix e e=Matrix.fromBlocks X Y 0 (1 : Matrix (Fin m) (Fin m) ℤ) := by
      ext (i|i) (j|j)
      · exact transformed_high _ _ (by change i.val<2; exact i.isLt)
      · rfl
      · change M (Fin.natAdd 2 i) (Fin.castAdd m j)=0
        rw [show M (Fin.natAdd 2 i) (Fin.castAdd m j)=_ from transformed_low _ _ (by simp)]
        split_ifs with eq
        · have := congrArg Fin.val eq
          simp at this
          omega
        · rfl
      · change M (Fin.natAdd 2 i) (Fin.natAdd 2 j)=(1 : Matrix (Fin m) (Fin m) ℤ) i j
        rw [show M (Fin.natAdd 2 i) (Fin.natAdd 2 j)=_ from transformed_low _ _ (by simp)]
        simp [Fin.ext_iff,Matrix.one_apply]
    have detM : M.det=A.det := by simp [M,Matrix.det_mul,det_delta,det_green]
    rw [←detM,←Matrix.det_submatrix_equiv_self e M,h,Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one,mul_one,Matrix.det_fin_two]
    rfl
  have natural_four_add_one (h : ℕ) :
      (toep (n:=4*h+1) (Equiv.refl _)).det=2*(h:ℤ)+1 := by
    cases h with
    | zero => simp [Matrix.det_unique,toep]
    | succ h =>
      have he : 4*(h+1)+1=4*h+5 := by omega
      rw [he,determinant_corner _ (by omega)]
      obtain ⟨a,b,c⟩ := corners_one h
      rw [a,b,c]; simp; omega
  have natural_four_add_three (h : ℕ) :
      (toep (n:=4*h+3) (Equiv.refl _)).det= -(2*(h:ℤ)+1) := by
    rw [determinant_corner _ (by omega)]
    obtain ⟨a,b,c⟩ := corners_three h
    rw [a,b,c]; ring
  exact ⟨natural_four_add_one,natural_four_add_three⟩

/-- In every odd dimension, the natural off-diagonal order gives the odd
absolute determinant 2⌊n/4⌋+1. -/
theorem identity_odd_formula (n : ℕ) (hn : Odd n) :
    (toep (n:=n) (Equiv.refl _)).det.natAbs=2*(n/4)+1 := by
  obtain ⟨s,hs⟩ := hn
  obtain ⟨h,hh|hh⟩ : ∃ h : ℕ, n=4*h+1 ∨ n=4*h+3 := ⟨n/4,by omega⟩
  · rw [hh]
    rw [natural_determinants.1]
    rw [show 2*(h:ℤ)+1=((2*h+1:ℕ):ℤ) by simp]
    change 2*h+1=_
    omega
  · rw [hh]
    rw [natural_determinants.2,Int.natAbs_neg]
    rw [show 2*(h:ℤ)+1=((2*h+1:ℕ):ℤ) by simp]
    change 2*h+1=_
    omega

end OMA.A374242.Natural

open Matrix
namespace OMA.S_oeis_a374242.Finite

/-- The two invariant halves of a centrosymmetric matrix give integral determinant factors. -/
theorem evenBlocks {p : Type} [Fintype p] [DecidableEq p] (C D : Matrix p p ℤ) :
    (fromBlocks C D D C).det = (C-D).det * (C+D).det := by
  let S : Matrix (p ⊕ p) (p ⊕ p) ℤ := fromBlocks (1 : Matrix p p ℤ) 1 0 1
  let L : Matrix (p ⊕ p) (p ⊕ p) ℤ := fromBlocks (C-D) 0 D (C+D)
  have hs : S.det=1 := (det_fromBlocks_zero₂₁ (1 : Matrix p p ℤ) (1 : Matrix p p ℤ) (1 : Matrix p p ℤ)).trans (by simp)
  have hm : fromBlocks C D D C * S = S*L := by
    rw [show S=fromBlocks (1 : Matrix p p ℤ) 1 0 1 from rfl,
      show L=fromBlocks (C-D) 0 D (C+D) from rfl,fromBlocks_multiply,fromBlocks_multiply]
    simp [add_comm]
  have hh := congrArg Matrix.det hm
  rw [det_mul,det_mul,hs,mul_one,one_mul] at hh
  exact hh.trans (det_fromBlocks_zero₁₂ (C-D) D (C+D))

/-- The antisymmetric and symmetric halves are 3 by 3. The 120 possible diagonal
orders either give a singular matrix or give determinant of absolute value at least 9. -/
theorem six_lower (σ : Equiv.Perm (Fin 5)) (hn : (toep (n:=6) σ).det ≠ 0) :
    9 ≤ (toep (n:=6) σ).det.natAbs := by
  let tri (a b c d e f : ℤ) := a*d*f-a*e*e-b*b*f+b*e*c+c*b*e-c*d*c
  let sixValue : List ℤ → ℤ := fun
    | [a,b,c,d,e] => tri (1-e) (a-d) (b-c) (1-c) (a-b) (1-a) *
        tri (1+e) (a+d) (b+c) (1+c) (a+b) (1+a)
    | _ => 0
  let value (i : Fin 5) : ℤ := (i.val : ℤ)+1
  let digits : List ℤ := List.ofFn (value ∘ σ)
  let standard : List ℤ := List.ofFn value
  have hd : (toep (n:=6) σ).det = sixValue digits := by
    let x (i : Fin 5) := ((σ i).val+1 : ℤ)
    let C : Matrix (Fin 3) (Fin 3) ℤ := !![1,x 0,x 1; x 0,1,x 0; x 1,x 0,1]
    let D : Matrix (Fin 3) (Fin 3) ℤ := !![x 4,x 3,x 2; x 3,x 2,x 1; x 2,x 1,x 0]
    let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
    have hm : (toep (n:=6) σ).submatrix e e = fromBlocks C D D C := by
      ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> rfl
    rw [← Matrix.det_submatrix_equiv_self e (toep (n:=6) σ),hm,evenBlocks,det_fin_three,det_fin_three]
    rfl
  let lowerBound (v : ℤ) := v == 0 || decide (9 ≤ v.natAbs)
  have all : standard.permutations'.all (fun a => lowerBound (sixValue a)) = true := by
    decide +kernel
  have hm : digits ∈ standard.permutations' := List.mem_permutations'.mpr (σ.ofFn_comp_perm value)
  have hc := List.all_eq_true.mp all digits hm
  rw [hd] at hn ⊢
  simpa [lowerBound,hn] using hc

end OMA.S_oeis_a374242.Finite

open Finset Matrix
namespace OMA.S_oeis_a374242.Finite
theorem oddBlocks {p z : Type} [Fintype p] [DecidableEq p] [Fintype z] [DecidableEq z]
    (C D : Matrix p p ℤ) (V : Matrix p z ℤ) (W : Matrix z p ℤ) :
    let M := fromBlocks C (fun i => Sum.elim (D i) (V i))
      (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i)
      (fromBlocks C V W 1)
    M.det = (C-D).det * (C+D-V*(W+W)).det := by
  intro M
  let S : Matrix (p ⊕ (p ⊕ z)) (p ⊕ (p ⊕ z)) ℤ := fromBlocks 1
    (fun i => Sum.elim ((1:Matrix p p ℤ) i) (fun _=>0)) 0 1
  let Q := fromBlocks (C+D) V (W+W) (1:Matrix z z ℤ)
  let L := fromBlocks (C-D) (0:Matrix p (p⊕z) ℤ)
      (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i) Q
  have idS : S.det=1 := by
    change (fromBlocks (1:Matrix p p ℤ) _ 0 (1:Matrix (p ⊕ z) (p ⊕ z) ℤ)).det=1
    exact (Matrix.det_fromBlocks_zero₂₁ (1:Matrix p p ℤ) _ (1:Matrix (p ⊕ z) (p ⊕ z) ℤ)).trans (by simp)
  have eq : M*S = S*L := by
    ext (i|i|i) (j|j|j) <;>
      simp [M,S,L,Q, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
    abel
  have prod : M.det=(C-D).det*Q.det := by
    have h := congrArg Matrix.det eq
    rw [Matrix.det_mul,Matrix.det_mul,idS,mul_one,one_mul] at h
    exact h.trans (Matrix.det_fromBlocks_zero₁₂ (C-D) _ Q)
  simpa only [Q,det_fromBlocks_one₂₂] using prod

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem nine_min : IsLeast {v : ℕ | ∃ σ : Equiv.Perm (Fin 8), (toep (n:=9) σ).det ≠ 0 ∧
    v = (toep (n:=9) σ).det.natAbs} 5 := by
  let digits (σ : Equiv.Perm (Fin 8)) := List.ofFn fun i => ((σ i).val + 1 : ℤ)
  let sym4 (a b c d e f g h i j : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
    !![a,b,c,d; b,e,f,g; c,f,h,i; d,g,i,j]

  let det4num (a b c d e f g h i j : ℤ) :=
    (a*e-b*b)*(h*j-i*i) - (a*f-b*c)*(f*j-i*g) + (a*g-b*d)*(f*i-h*g) +
    (b*f-e*c)*(c*j-d*i) - (b*g-e*d)*(c*i-d*h) + (c*g-f*d)*(c*g-f*d)

  let minor3 (a b c d e f g h i : ℤ) := a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g

  have det4num_ok (a b c d e f g h i j : ℤ) :
      (sym4 a b c d e f g h i j).det=det4num a b c d e f g h i j := by
    rw [det_succ_row_zero,Fin.sum_univ_four]
    simp only [det_fin_three]
    change (-1:ℤ)^0*a*(minor3 e f g f h i g i j) + (-1:ℤ)^1*b*(minor3 b f g c h i d i j) + (-1:ℤ)^2*c*(minor3 b e g c f i d g j) + (-1:ℤ)^3*d*(minor3 b e f c f h d g i) = _
    unfold minor3 det4num
    ring

  let adj (a u v : ℤ) := a-u*(v+v)
  have adj_comm (a u v : ℤ) : adj a u v=adj a v u := by unfold adj; ring
  let nineMinus : List ℤ → ℤ := fun
    | [a,b,c,d,e,f,g,h] => det4num (1-h) (a-g) (b-f) (c-e) (1-f) (a-e) (b-d) (1-d) (a-c) (1-b)
    | _ => 0
  let ninePlus : List ℤ → ℤ := fun
    | [a,b,c,d,e,f,g,h] => det4num (adj (1+h) d d) (adj (a+g) d c) (adj (b+f) d b) (adj (c+e) d a) (adj (1+f) c c) (adj (a+e) c b) (adj (b+d) c a) (adj (1+d) b b) (adj (a+c) b a) (adj (1+b) a a)
    | _ => 0
  let nineValue (ds : List ℤ) : ℤ := nineMinus ds*ninePlus ds

  have nine_det (σ : Equiv.Perm (Fin 8)) : (toep (n:=9) σ).det = nineValue (digits σ) := by
    let x (i : Fin 8) := ((σ i).val+1 : ℤ)
    let C := sym4 1 (x 0) (x 1) (x 2) 1 (x 0) (x 1) 1 (x 0) 1
    let D := sym4 (x 7) (x 6) (x 5) (x 4) (x 5) (x 4) (x 3) (x 3) (x 2) (x 1)
    let V : Matrix (Fin 4) (Fin 1) ℤ := fun i _ => ![x 3,x 2,x 1,x 0] i
    let W := V.transpose
    let U : (Fin 4 ⊕ Fin 1) ≃ Fin 5 := (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
    let E : (Fin 4 ⊕ (Fin 4 ⊕ Fin 1)) ≃ Fin 9 := (Equiv.sumCongr (Equiv.refl _) U).trans finSumFinEquiv
    have hm : (toep (n:=9) σ).submatrix E E = fromBlocks C (fun i => Sum.elim (D i) (V i))
        (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i) (fromBlocks C V W 1) := by
      ext (i|i|i) (j|j|j) <;> fin_cases i <;> fin_cases j <;> rfl
    have hm1 : C-D = sym4 (1-(x 7)) ((x 0)-(x 6)) ((x 1)-(x 5)) ((x 2)-(x 4)) (1-(x 5)) ((x 0)-(x 4)) ((x 1)-(x 3)) (1-(x 3)) ((x 0)-(x 2)) (1-(x 1)) := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hm2 : C+D-V*(W+W) = sym4 (adj (1+(x 7)) (x 3) (x 3)) (adj ((x 0)+(x 6)) (x 3) (x 2)) (adj ((x 1)+(x 5)) (x 3) (x 1)) (adj ((x 2)+(x 4)) (x 3) (x 0)) (adj (1+(x 5)) (x 2) (x 2)) (adj ((x 0)+(x 4)) (x 2) (x 1)) (adj ((x 1)+(x 3)) (x 2) (x 0)) (adj (1+(x 3)) (x 1) (x 1)) (adj ((x 0)+(x 2)) (x 1) (x 0)) (adj (1+(x 1)) (x 0) (x 0)) := by
      ext i j
      simp only [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique,Matrix.add_apply]
      fin_cases i <;> fin_cases j <;> first | rfl | exact adj_comm _ _ _
    rw [← Matrix.det_submatrix_equiv_self E (toep (n:=9) σ), hm,oddBlocks,hm1,hm2,det4num_ok,det4num_ok]
    rfl

  have modEq_det4num {modulus a b c d e f g h i j a' b' c' d' e' f' g' h' i' j' : ℤ}
      (ha : Int.ModEq modulus a a')
      (hb : Int.ModEq modulus b b')
      (hc : Int.ModEq modulus c c')
      (hd : Int.ModEq modulus d d')
      (he : Int.ModEq modulus e e')
      (hf : Int.ModEq modulus f f')
      (hg : Int.ModEq modulus g g')
      (hh : Int.ModEq modulus h h')
      (hi : Int.ModEq modulus i i')
      (hj : Int.ModEq modulus j j')
      : Int.ModEq modulus (det4num a b c d e f g h i j) (det4num a' b' c' d' e' f' g' h' i' j') := by
    unfold det4num
    all_goals repeat' first | assumption | apply Int.ModEq.refl | apply Int.ModEq.mul | apply Int.ModEq.sub | apply Int.ModEq.add

  have modEq_nineMinus {modulus a b c d e f g h a' b' c' d' e' f' g' h' : ℤ}
      (ha : Int.ModEq modulus a a')
      (hb : Int.ModEq modulus b b')
      (hc : Int.ModEq modulus c c')
      (hd : Int.ModEq modulus d d')
      (he : Int.ModEq modulus e e')
      (hf : Int.ModEq modulus f f')
      (hg : Int.ModEq modulus g g')
      (hh : Int.ModEq modulus h h')
      : Int.ModEq modulus (nineMinus [a,b,c,d,e,f,g,h]) (nineMinus [a',b',c',d',e',f',g',h']) := by
    unfold nineMinus
    apply modEq_det4num
    all_goals repeat' first | assumption | apply Int.ModEq.refl | apply Int.ModEq.mul | apply Int.ModEq.sub

  let lowerPair (q : ℕ) (a b : ℤ) : Bool :=
    if q ≤ a.natAbs then true else if a=0 then true else b == 0 || decide (q ≤ a.natAbs*b.natAbs)

  have lowerPair_sound (q : ℕ) (a b : ℤ) (h : lowerPair q a b = true) (hn : a*b ≠ 0) :
      q ≤ (a*b).natAbs := by
    have ha : a ≠ 0 := left_ne_zero_of_mul hn
    have hb : b ≠ 0 := right_ne_zero_of_mul hn
    rw [Int.natAbs_mul]
    by_cases hq : q ≤ a.natAbs
    · exact hq.trans (Nat.le_mul_of_pos_right a.natAbs (Int.natAbs_pos.mpr hb))
    · simpa [lowerPair,hq,ha,hb] using h

  let prime : Fin 24 → ℤ := ![65537,65539,65543,65551,65557,65563,65579,65581,65587,65599,65609,65617,65629,65633,65647,65651,65657,65677,65687,65699,65701,65707,65713,65717]
  let order : Fin 24 → Fin 4 → Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]]
  let coeff : Fin 4 → Fin 4 → ℤ := ![![23908427761661974537444857215370747103745905358444749668424444992470568350041848897173044061935242837759433222164880,11814472200893850893307267559827162265956978537187291980814873826474834177297303588144647903280085198675439057451701,32038079875558167065955994653651586558168366731323126880279228273272841626071680552271507647036682805549234204375953,13626374772980890123221155201030727121580412515463160125256446665533023830235457533533735497939302344595509856189285],![35990303324977839910022663118539543564813005086175894693719630826177007632348914846337180406949262732203130031824438,28420152476759643528332311325623912285741105370967599268645812655536609347109253423216579220973782345985489925536275,34586486202017725744232476400600388390352664807712256875153806032986185827149768018233286606249582942406066829022788,23084089912887114747306461100056490333270719448771742144643241121927099168861499568897356431114341759274737723889227],![12053809615738101366209262485358896170163872240795803190412384718615933911109068770265230579161569295751638939895334,38721731658860595932732210555604643942345045150658703062575689173186780095464606279445577712284432443021039750448710,20842887456191426065356037107033794233610746080047122896929050494346518932736394850793785849536755913024511005501686,9768925880304759255631764481882888703331999670916699504857869371602035044336220670618340969208555534782426644336089],![9434813908716966806252491810611036210728880457001881102218533220487758090146458057347480062145238320865414146297167,2430998274580792265557485188824504555408534083604734342738618102553044363775127280316130273653013198897647606745133,34613578382875005054349403783534565392045717094544986329800405836021355589511592435385822562463948118889612471372301,34907964044922118493769893846910116891268531507266726880017436598689109940213112798073502211929113547926942115767218]]

  let encode (j : Fin 4) (f g h i : ℤ) : ℤ := coeff j 0*f+coeff j 1*g+coeff j 2*h+coeff j 3*i

  let suffix (r : Fin 24) (f g h i : ℤ) : List ℤ :=
    let pick := ![f,g,h,i]
    [pick (order r 0), pick (order r 1), pick (order r 2), pick (order r 3)]

  let safe (p value : ℤ) : Bool :=
    let rem := value%p
    rem == 0 || decide (9 ≤ rem ∧ rem ≤ p-9)

  let small (ds : List ℤ) : Bool := lowerPair 5 (nineMinus ds) (ninePlus ds)

  let batch : List ℤ → List ℤ → Bool := fun
    | [a,b,c,d], [f,g,h,i] =>
      let value := nineMinus [a,b,c,d,encode 0 f g h i,encode 1 f g h i,encode 2 f g h i,encode 3 f g h i]
      (List.finRange 24).all fun r => safe (prime r) value || small ([a,b,c,d] ++ suffix r f g h i)
    | _, _ => false

  let walk : ℕ → List ℤ → List ℤ → Bool := Nat.rec batch fun _ visit pre pool =>
    pool.all fun x => visit (pre++[x]) (pool.erase x)
  have coeff_ok : ∀ (r : Fin 24) (j k : Fin 4),
      Int.ModEq (prime r) (coeff j k) (if order r j = k then 1 else 0) := by decide +kernel

  have size_ok : ∀ r : Fin 24, 18 ≤ prime r := by decide +kernel

  have decoded (r : Fin 24) (j : Fin 4) (f g h i : ℤ) :
      Int.ModEq (prime r) (encode j f g h i) (![f,g,h,i] (order r j)) := by
    have eq := ((((coeff_ok r j 0).mul (Int.ModEq.refl f)).add ((coeff_ok r j 1).mul (Int.ModEq.refl g))).add
      ((coeff_ok r j 2).mul (Int.ModEq.refl h))).add ((coeff_ok r j 3).mul (Int.ModEq.refl i))
    generalize ht : order r j = t at eq ⊢
    fin_cases t <;> simpa [encode] using eq

  have safe_lower {p z a : ℤ} (hp : 18 ≤ p) (hs : safe p z = true) (hr : Int.ModEq p z a) :
      a = 0 ∨ 9 ≤ a.natAbs := by
    change z%p = a%p at hr
    simp only [safe,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
    rw [hr] at hs
    by_contra he
    have lo : -9<a := by rcases Int.natAbs_eq a with q|q <;> omega
    have hi : a<9 := by rcases Int.natAbs_eq a with q|q <;> omega
    by_cases hz : 0 ≤ a
    · rw [Int.emod_eq_of_lt hz (by omega)] at hs
      omega
    · have h : a%p = a+p := (Int.add_emod_right a p).symm.trans (Int.emod_eq_of_lt (by omega) (by omega))
      rw [h] at hs
      omega

  let keys (r : Fin 24) : List (Fin 4) := [order r 0,order r 1,order r 2,order r 3]

  have allOrders : ([0,1,2,3] : List (Fin 4)).permutations'.all
      (fun l => (List.finRange 24).any fun r => keys r == l) = true := by decide +kernel

  have cover (f g h i : ℤ) {s : List ℤ} (hle : s.Perm [f,g,h,i]) : ∃ r : Fin 24, s = suffix r f g h i := by
    let pick : Fin 4 → ℤ := ![f,g,h,i]
    have hm : s ∈ (([0,1,2,3] : List (Fin 4)).map pick).permutations' := List.mem_permutations'.mpr hle
    rw [← List.map_permutations'] at hm
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    obtain ⟨r,_,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp allOrders l hl)
    have hh : keys r = l := beq_iff_eq.mp he
    exact ⟨r,congrArg (List.map pick) hh.symm⟩

  have batch_sound (pre pool s : List ℤ) (hm : s.Perm pool) (hc : batch pre pool = true) : small (pre++s) = true := by
    unfold batch at hc
    split at hc
    next a b c d f g h i =>
      obtain ⟨r,rfl⟩ := cover f g h i hm
      have hrow := List.all_eq_true.mp hc r (List.mem_finRange r)
      simp only [Bool.or_eq_true] at hrow
      rcases hrow with hs|hg
      · have hr := modEq_nineMinus (modulus:=prime r) (Int.ModEq.refl a) (Int.ModEq.refl b) (Int.ModEq.refl c)
          (Int.ModEq.refl d) (decoded r 0 f g h i) (decoded r 1 f g h i) (decoded r 2 f g h i) (decoded r 3 f g h i)
        obtain hz|hl := safe_lower (size_ok r) hs hr
        · change lowerPair 5 _ _=true
          change nineMinus ([a,b,c,d]++suffix r f g h i)=0 at hz
          simp only [List.cons_append,List.nil_append] at hz
          simp [lowerPair,hz]
        · change lowerPair 5 _ _=true
          change 9 ≤ (nineMinus ([a,b,c,d]++suffix r f g h i)).natAbs at hl
          simp only [List.cons_append,List.nil_append] at hl
          have five : 5 ≤ (nineMinus ([a,b,c,d]++suffix r f g h i)).natAbs := (by decide : 5 ≤ 9).trans hl
          simp only [List.cons_append,List.nil_append] at five
          simp [lowerPair,five]
      · exact hg
    next => contradiction

  have walk_sound (n : ℕ) (pre pool s : List ℤ) (hle : s.Perm pool) (hlen : s.length = n+4)
      (hc : walk n pre pool = true) : small (pre++s) = true := by
    induction n generalizing pre pool s with
    | zero => exact batch_sound pre pool s hle hc
    | succ n ih =>
      cases s with
      | nil => simp at hlen
      | cons x xs =>
        obtain ⟨hx,hxs⟩ := List.cons_perm_iff_perm_erase.mp hle
        have ht := List.all_eq_true.mp hc x hx
        have hl : xs.length = n+4 := by simp at hlen; omega
        simpa [List.append_assoc] using ih (pre++[x]) (pool.erase x) xs hxs hl ht

  have all7 {f : ℤ → Bool} {a b c d e g h : ℤ} (ha : f a=true) (hb : f b=true) (hc : f c=true)
      (hd : f d=true) (he : f e=true) (hg : f g=true) (hh : f h=true) : [a,b,c,d,e,g,h].all f=true := by
    simp [ha,hb,hc,hd,he,hg,hh]
  have all8 {f : ℤ → Bool} {a b c d e g h i : ℤ} (ha : f a=true) (hb : f b=true) (hc : f c=true)
      (hd : f d=true) (he : f e=true) (hg : f g=true) (hh : f h=true) (hi : f i=true) : [a,b,c,d,e,g,h,i].all f=true := by
    simp [ha,hb,hc,hd,he,hg,hh,hi]
  have fan {n : ℕ} {pre pool : List ℤ}
      (h : pool.all (fun a => walk n (pre++[a]) (pool.erase a))=true) : walk (n+1) pre pool=true := h
  have cert : walk 4 [] [1,2,3,4,5,6,7,8]=true := by
    apply fan (n:=3) (pre:=[]) (pool:=[1,2,3,4,5,6,7,8])
    apply all8 <;> apply fan (n:=2) <;> apply all7
    all_goals decide +kernel
  have lower (σ : Equiv.Perm (Fin 8)) (hn : (toep (n:=9) σ).det ≠ 0) :
      5 ≤ (toep (n:=9) σ).det.natAbs := by
    have hp : (digits σ).Perm [1,2,3,4,5,6,7,8] := σ.ofFn_comp_perm (fun i : Fin 8 => (i.val+1 : ℤ))
    have hl : (digits σ).length=8 := by simp [digits]
    have hc := walk_sound 4 [] _ _ hp hl cert
    rw [nine_det] at hn ⊢
    exact lowerPair_sound 5 _ _ hc hn
  constructor
  · refine ⟨Equiv.refl _,?_⟩
    rw [nine_det]
    decide +kernel
  · intro v hv
    obtain ⟨σ,hn,he⟩ := hv
    exact (lower σ hn).trans_eq he.symm

end OMA.S_oeis_a374242.Finite

open Matrix
namespace OMA.S_oeis_a374242.Finite

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
/-- Reversal factors the determinant into two integral five-dimensional determinants.
For fixed first five diagonals, one integer calculation gives the first determinant at
24 separate moduli, one for each order of the remaining four diagonals. Residues exclude
nonzero magnitudes below nine. The few ambiguous residues are checked directly using
both factors. Transposing the last two diagonal values attains determinant minus nine. -/
theorem ten_min : IsLeast {v : ℕ | ∃ σ : Equiv.Perm (Fin 9), (toep (n:=10) σ).det ≠ 0 ∧
    v = (toep (n:=10) σ).det.natAbs} 9 := by
  let digits (σ : Equiv.Perm (Fin 9)) := List.ofFn fun i => ((σ i).val + 1 : ℤ)
  let det5num (a b c d e f g h i j k l m n o : ℤ) : ℤ :=
    let q01 := d * i - h * e
    let q02 := d * l - k * e
    let q03 := d * n - m * e
    let q04 := d * o - n * e
    let q12 := h * l - k * i
    let q13 := h * n - m * i
    let q14 := h * o - n * i
    let q23 := k * n - m * l
    let q24 := k * o - n * l
    let q34 := m * o - n * n
    (a * f - b * b) * (j * q34 - k * q24 + l * q23)
    - (a * g - c * b) * (g * q34 - k * q14 + l * q13)
    + (a * h - d * b) * (g * q24 - j * q14 + l * q12)
    - (a * i - e * b) * (g * q23 - j * q13 + k * q12)
    + (b * g - c * f) * (c * q34 - k * q04 + l * q03)
    - (b * h - d * f) * (c * q24 - j * q04 + l * q02)
    + (b * i - e * f) * (c * q23 - j * q03 + k * q02)
    + (c * h - d * g) * (c * q14 - g * q04 + l * q01)
    - (c * i - e * g) * (c * q13 - g * q03 + k * q01)
    + (d * i - e * h) * (c * q12 - g * q02 + j * q01)

  let tenMinus : List ℤ → ℤ := fun
    | [a, b, c, d, e, f, g, h, i] =>
        det5num (1 - i) (a - h) (b - g) (c - f) (d - e)
          (1 - g) (a - f) (b - e) (c - d) (1 - e)
          (a - d) (b - c) (1 - c) (a - b) (1 - a)
    | _ => 0

  let tenPlus : List ℤ → ℤ := fun
    | [a, b, c, d, e, f, g, h, i] =>
        det5num (1 + i) (a + h) (b + g) (c + f) (d + e)
          (1 + g) (a + f) (b + e) (c + d) (1 + e)
          (a + d) (b + c) (1 + c) (a + b) (1 + a)
    | _ => 0
  let sym5 (a b c d e f g h i j k l m n o : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
    !![a, b, c, d, e; b, f, g, h, i; c, g, j, k, l; d, h, k, m, n; e, i, l, n, o]

  let det3row (a b c d e f g h i : ℤ) : ℤ :=
    a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g

  let det4row (a b c d e f g h i j k l m n o p : ℤ) : ℤ :=
    a * det3row f g h j k l n o p - b * det3row e g h i k l m o p +
    c * det3row e f h i j l m n p - d * det3row e f g i j k m n o

  have det4row_ok (M : Matrix (Fin 4) (Fin 4) ℤ) :
      M.det = det4row
        (M 0 0) (M 0 1) (M 0 2) (M 0 3)
        (M 1 0) (M 1 1) (M 1 2) (M 1 3)
        (M 2 0) (M 2 1) (M 2 2) (M 2 3)
        (M 3 0) (M 3 1) (M 3 2) (M 3 3) := by
    rw [det_succ_row_zero, Fin.sum_univ_four]
    simp only [det_fin_three]
    change (-1 : ℤ) ^ 0 * (M 0 0) * (det3row (M 1 1) (M 1 2) (M 1 3) (M 2 1) (M 2 2) (M 2 3) (M 3 1) (M 3 2) (M 3 3)) +
      (-1 : ℤ) ^ 1 * (M 0 1) * (det3row (M 1 0) (M 1 2) (M 1 3) (M 2 0) (M 2 2) (M 2 3) (M 3 0) (M 3 2) (M 3 3)) +
      (-1 : ℤ) ^ 2 * (M 0 2) * (det3row (M 1 0) (M 1 1) (M 1 3) (M 2 0) (M 2 1) (M 2 3) (M 3 0) (M 3 1) (M 3 3)) +
      (-1 : ℤ) ^ 3 * (M 0 3) * (det3row (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (M 3 0) (M 3 1) (M 3 2)) = _
    unfold det4row
    ring

  have det5num_ok (a b c d e f g h i j k l m n o : ℤ) :
      (sym5 a b c d e f g h i j k l m n o).det = det5num a b c d e f g h i j k l m n o := by
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_four]
    simp only [det4row_ok]
    change (-1 : ℤ) ^ 0 * a * (det4row f g h i g j k l h k m n i l n o) + (
      (-1 : ℤ) ^ 1 * b * (det4row b g h i c j k l d k m n e l n o) +
      (-1 : ℤ) ^ 2 * c * (det4row b f h i c g k l d h m n e i n o) +
      (-1 : ℤ) ^ 3 * d * (det4row b f g i c g j l d h k n e i l o) +
      (-1 : ℤ) ^ 4 * e * (det4row b f g h c g j k d h k m e i l n)) = _
    unfold det4row det3row det5num
    ring

  have ten_det (σ : Equiv.Perm (Fin 9)) :
      (toep (n := 10) σ).det = tenMinus (digits σ) * tenPlus (digits σ) := by
    let x (i : Fin 9) := ((σ i).val + 1 : ℤ)
    let C := sym5 1 (x 0) (x 1) (x 2) (x 3)
          1 (x 0) (x 1) (x 2) 1
          (x 0) (x 1) 1 (x 0) 1
    let D := sym5 (x 8) (x 7) (x 6) (x 5) (x 4)
          (x 6) (x 5) (x 4) (x 3) (x 4)
          (x 3) (x 2) (x 2) (x 1) (x 0)
    let E : Fin 5 ⊕ Fin 5 ≃ Fin 10 :=
      (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
    have hblocks : (toep (n := 10) σ).submatrix E E = fromBlocks C D D C := by
      ext (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;> rfl
    have hminus : C - D = sym5 (1 - (x 8)) ((x 0) - (x 7)) ((x 1) - (x 6)) ((x 2) - (x 5)) ((x 3) - (x 4))
          (1 - (x 6)) ((x 0) - (x 5)) ((x 1) - (x 4)) ((x 2) - (x 3)) (1 - (x 4))
          ((x 0) - (x 3)) ((x 1) - (x 2)) (1 - (x 2)) ((x 0) - (x 1)) (1 - (x 0)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hplus : C + D = sym5 (1 + (x 8)) ((x 0) + (x 7)) ((x 1) + (x 6)) ((x 2) + (x 5)) ((x 3) + (x 4))
          (1 + (x 6)) ((x 0) + (x 5)) ((x 1) + (x 4)) ((x 2) + (x 3)) (1 + (x 4))
          ((x 0) + (x 3)) ((x 1) + (x 2)) (1 + (x 2)) ((x 0) + (x 1)) (1 + (x 0)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [← Matrix.det_submatrix_equiv_self E (toep (n := 10) σ), hblocks, evenBlocks,
        hminus, hplus, det5num_ok, det5num_ok]
    rfl
  have modEq_det5num {modulus a b c d e f g h i j k l m n o a' b' c' d' e' f' g' h' i' j' k' l' m' n' o' : ℤ}
      (ha : Int.ModEq modulus a a')
      (hb : Int.ModEq modulus b b')
      (hc : Int.ModEq modulus c c')
      (hd : Int.ModEq modulus d d')
      (he : Int.ModEq modulus e e')
      (hf : Int.ModEq modulus f f')
      (hg : Int.ModEq modulus g g')
      (hh : Int.ModEq modulus h h')
      (hi : Int.ModEq modulus i i')
      (hj : Int.ModEq modulus j j')
      (hk : Int.ModEq modulus k k')
      (hl : Int.ModEq modulus l l')
      (hm : Int.ModEq modulus m m')
      (hn : Int.ModEq modulus n n')
      (ho : Int.ModEq modulus o o')
      : Int.ModEq modulus (det5num a b c d e f g h i j k l m n o) (det5num a' b' c' d' e' f' g' h' i' j' k' l' m' n' o') := by
    unfold det5num
    all_goals repeat' first | assumption | apply Int.ModEq.refl | apply Int.ModEq.mul | apply Int.ModEq.sub | apply Int.ModEq.add
  have modEq_tenMinus {modulus a b c d e f g h i a' b' c' d' e' f' g' h' i' : ℤ}
      (ha : Int.ModEq modulus a a')
      (hb : Int.ModEq modulus b b')
      (hc : Int.ModEq modulus c c')
      (hd : Int.ModEq modulus d d')
      (he : Int.ModEq modulus e e')
      (hf : Int.ModEq modulus f f')
      (hg : Int.ModEq modulus g g')
      (hh : Int.ModEq modulus h h')
      (hi : Int.ModEq modulus i i')
      : Int.ModEq modulus (tenMinus [a,b,c,d,e,f,g,h,i]) (tenMinus [a',b',c',d',e',f',g',h',i']) := by
    unfold tenMinus
    apply modEq_det5num
    all_goals repeat' first | assumption | apply Int.ModEq.refl | apply Int.ModEq.mul | apply Int.ModEq.sub
  let lowerPair (q : ℕ) (a b : ℤ) : Bool :=
    if q ≤ a.natAbs then true else if a=0 then true else b == 0 || decide (q ≤ a.natAbs*b.natAbs)

  have lowerPair_sound (q : ℕ) (a b : ℤ) (h : lowerPair q a b = true) (hn : a*b ≠ 0) :
      q ≤ (a*b).natAbs := by
    have ha : a ≠ 0 := left_ne_zero_of_mul hn
    have hb : b ≠ 0 := right_ne_zero_of_mul hn
    rw [Int.natAbs_mul]
    by_cases hq : q ≤ a.natAbs
    · exact hq.trans (Nat.le_mul_of_pos_right a.natAbs (Int.natAbs_pos.mpr hb))
    · simpa [lowerPair,hq,ha,hb] using h
  let prime : Fin 24 → ℤ := ![65537,65539,65543,65551,65557,65563,65579,65581,65587,65599,65609,65617,65629,65633,65647,65651,65657,65677,65687,65699,65701,65707,65713,65717]
  let order : Fin 24 → Fin 4 → Fin 4 := ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]]
  let coeff : Fin 4 → Fin 4 → ℤ := ![![23908427761661974537444857215370747103745905358444749668424444992470568350041848897173044061935242837759433222164880,11814472200893850893307267559827162265956978537187291980814873826474834177297303588144647903280085198675439057451701,32038079875558167065955994653651586558168366731323126880279228273272841626071680552271507647036682805549234204375953,13626374772980890123221155201030727121580412515463160125256446665533023830235457533533735497939302344595509856189285],![35990303324977839910022663118539543564813005086175894693719630826177007632348914846337180406949262732203130031824438,28420152476759643528332311325623912285741105370967599268645812655536609347109253423216579220973782345985489925536275,34586486202017725744232476400600388390352664807712256875153806032986185827149768018233286606249582942406066829022788,23084089912887114747306461100056490333270719448771742144643241121927099168861499568897356431114341759274737723889227],![12053809615738101366209262485358896170163872240795803190412384718615933911109068770265230579161569295751638939895334,38721731658860595932732210555604643942345045150658703062575689173186780095464606279445577712284432443021039750448710,20842887456191426065356037107033794233610746080047122896929050494346518932736394850793785849536755913024511005501686,9768925880304759255631764481882888703331999670916699504857869371602035044336220670618340969208555534782426644336089],![9434813908716966806252491810611036210728880457001881102218533220487758090146458057347480062145238320865414146297167,2430998274580792265557485188824504555408534083604734342738618102553044363775127280316130273653013198897647606745133,34613578382875005054349403783534565392045717094544986329800405836021355589511592435385822562463948118889612471372301,34907964044922118493769893846910116891268531507266726880017436598689109940213112798073502211929113547926942115767218]]

  let encode (j : Fin 4) (f g h i : ℤ) : ℤ := coeff j 0*f+coeff j 1*g+coeff j 2*h+coeff j 3*i

  let suffix (r : Fin 24) (f g h i : ℤ) : List ℤ :=
    let pick := ![f,g,h,i]
    [pick (order r 0), pick (order r 1), pick (order r 2), pick (order r 3)]

  let safe (p value : ℤ) : Bool :=
    let rem := value%p
    rem == 0 || decide (9 ≤ rem ∧ rem ≤ p-9)

  let small (ds : List ℤ) : Bool := lowerPair 9 (tenMinus ds) (tenPlus ds)

  let batch : List ℤ → List ℤ → Bool := fun
    | [a,b,c,d,e], [f,g,h,i] =>
      let value := tenMinus [a,b,c,d,e,encode 0 f g h i,encode 1 f g h i,encode 2 f g h i,encode 3 f g h i]
      (List.finRange 24).all fun r => safe (prime r) value || small ([a,b,c,d,e] ++ suffix r f g h i)
    | _, _ => false
  let walk : ℕ → List ℤ → List ℤ → Bool := Nat.rec batch fun _ visit pre pool =>
    pool.all fun x => visit (pre++[x]) (pool.erase x)
  have coeff_ok : ∀ (r : Fin 24) (j k : Fin 4),
      Int.ModEq (prime r) (coeff j k) (if order r j = k then 1 else 0) := by decide +kernel

  have size_ok : ∀ r : Fin 24, 18 ≤ prime r := by decide +kernel

  have decoded (r : Fin 24) (j : Fin 4) (f g h i : ℤ) :
      Int.ModEq (prime r) (encode j f g h i) (![f,g,h,i] (order r j)) := by
    have eq := ((((coeff_ok r j 0).mul (Int.ModEq.refl f)).add ((coeff_ok r j 1).mul (Int.ModEq.refl g))).add
      ((coeff_ok r j 2).mul (Int.ModEq.refl h))).add ((coeff_ok r j 3).mul (Int.ModEq.refl i))
    generalize ht : order r j = t at eq ⊢
    fin_cases t <;> simpa [encode] using eq

  have safe_lower {p z a : ℤ} (hp : 18 ≤ p) (hs : safe p z = true) (hr : Int.ModEq p z a) :
      a = 0 ∨ 9 ≤ a.natAbs := by
    change z%p = a%p at hr
    simp only [safe,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
    rw [hr] at hs
    by_contra he
    have lo : -9<a := by rcases Int.natAbs_eq a with q|q <;> omega
    have hi : a<9 := by rcases Int.natAbs_eq a with q|q <;> omega
    by_cases hz : 0 ≤ a
    · rw [Int.emod_eq_of_lt hz (by omega)] at hs
      omega
    · have h : a%p = a+p := (Int.add_emod_right a p).symm.trans (Int.emod_eq_of_lt (by omega) (by omega))
      rw [h] at hs
      omega

  let keys (r : Fin 24) : List (Fin 4) := [order r 0,order r 1,order r 2,order r 3]

  have allOrders : ([0,1,2,3] : List (Fin 4)).permutations'.all
      (fun l => (List.finRange 24).any fun r => keys r == l) = true := by decide +kernel

  have cover (f g h i : ℤ) {s : List ℤ} (hle : s.Perm [f,g,h,i]) : ∃ r : Fin 24, s = suffix r f g h i := by
    let pick : Fin 4 → ℤ := ![f,g,h,i]
    have hm : s ∈ (([0,1,2,3] : List (Fin 4)).map pick).permutations' := List.mem_permutations'.mpr hle
    rw [← List.map_permutations'] at hm
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    obtain ⟨r,_,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp allOrders l hl)
    have hh : keys r = l := beq_iff_eq.mp he
    exact ⟨r,congrArg (List.map pick) hh.symm⟩

  have batch_sound (pre pool s : List ℤ) (hm : s.Perm pool) (hc : batch pre pool = true) : small (pre++s) = true := by
    unfold batch at hc
    split at hc
    next a b c d e f g h i =>
      obtain ⟨r,rfl⟩ := cover f g h i hm
      have hrow := List.all_eq_true.mp hc r (List.mem_finRange r)
      simp only [Bool.or_eq_true] at hrow
      rcases hrow with hs|hg
      · have hr := modEq_tenMinus (modulus:=prime r) (Int.ModEq.refl a) (Int.ModEq.refl b) (Int.ModEq.refl c)
          (Int.ModEq.refl d) (Int.ModEq.refl e) (decoded r 0 f g h i) (decoded r 1 f g h i) (decoded r 2 f g h i) (decoded r 3 f g h i)
        obtain hz|hl := safe_lower (size_ok r) hs hr
        · change lowerPair 9 _ _=true
          change tenMinus ([a,b,c,d,e]++suffix r f g h i)=0 at hz
          simp only [List.cons_append,List.nil_append] at hz
          simp [lowerPair,hz]
        · change lowerPair 9 _ _=true
          change 9 ≤ (tenMinus ([a,b,c,d,e]++suffix r f g h i)).natAbs at hl
          simp only [List.cons_append,List.nil_append] at hl
          simp [lowerPair,hl]
      · exact hg
    next => contradiction

  have walk_sound (n : ℕ) (pre pool s : List ℤ) (hle : s.Perm pool) (hlen : s.length = n+4)
      (hc : walk n pre pool = true) : small (pre++s) = true := by
    induction n generalizing pre pool s with
    | zero => exact batch_sound pre pool s hle hc
    | succ n ih =>
      cases s with
      | nil => simp at hlen
      | cons x xs =>
        obtain ⟨hx,hxs⟩ := List.cons_perm_iff_perm_erase.mp hle
        have ht := List.all_eq_true.mp hc x hx
        have hl : xs.length = n+4 := by simp at hlen; omega
        simpa [List.append_assoc] using ih (pre++[x]) (pool.erase x) xs hxs hl ht
  have all7 {f : ℤ→Bool} {x0 x1 x2 x3 x4 x5 x6: ℤ} (h0 : f x0=true) (h1 : f x1=true) (h2 : f x2=true) (h3 : f x3=true) (h4 : f x4=true) (h5 : f x5=true) (h6 : f x6=true) : [x0,x1,x2,x3,x4,x5,x6].all f=true := by
    simp [h0,h1,h2,h3,h4,h5,h6]
  have all8 {f : ℤ→Bool} {x0 x1 x2 x3 x4 x5 x6 x7: ℤ} (h0 : f x0=true) (h1 : f x1=true) (h2 : f x2=true) (h3 : f x3=true) (h4 : f x4=true) (h5 : f x5=true) (h6 : f x6=true) (h7 : f x7=true) : [x0,x1,x2,x3,x4,x5,x6,x7].all f=true := by
    simp [h0,h1,h2,h3,h4,h5,h6,h7]
  have all9 {f : ℤ→Bool} {x0 x1 x2 x3 x4 x5 x6 x7 x8: ℤ} (h0 : f x0=true) (h1 : f x1=true) (h2 : f x2=true) (h3 : f x3=true) (h4 : f x4=true) (h5 : f x5=true) (h6 : f x6=true) (h7 : f x7=true) (h8 : f x8=true) : [x0,x1,x2,x3,x4,x5,x6,x7,x8].all f=true := by
    simp [h0,h1,h2,h3,h4,h5,h6,h7,h8]
  have fan {n : ℕ} {pre pool : List ℤ} (h : pool.all (fun x => walk n (pre++[x]) (pool.erase x))=true) :
      walk (n+1) pre pool=true := h
  have cert : walk 5 [] [1,2,3,4,5,6,7,8,9]=true := by
    apply fan (n:=4) (pre:=[]) (pool:=[1,2,3,4,5,6,7,8,9])
    apply all9 <;> apply fan (n:=3) <;> apply all8
    all_goals
      apply fan (n:=2)
      apply all7 <;> decide +kernel
  have lower (σ : Equiv.Perm (Fin 9)) (hn : (toep (n:=10) σ).det ≠ 0) : 9 ≤ (toep (n:=10) σ).det.natAbs := by
    have hm : (digits σ).Perm [1,2,3,4,5,6,7,8,9] := σ.ofFn_comp_perm (fun i : Fin 9 => (i.val+1 : ℤ))
    have hl : (digits σ).length=9 := by simp [digits]
    have hc := walk_sound 5 [] _ _ hm hl cert
    rw [ten_det] at hn ⊢
    exact lowerPair_sound 9 _ _ hc hn
  constructor
  · refine ⟨Equiv.swap (7 : Fin 9) 8, ?_⟩
    rw [ten_det]
    decide +kernel
  · intro w hw
    obtain ⟨σ,hn,he⟩ := hw
    exact (lower σ hn).trans_eq he.symm
end OMA.S_oeis_a374242.Finite


namespace OMA.S_oeis_a374242.Finite
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem unit13 : ∃ σ : Equiv.Perm (Fin (13-1)), (toep (n:=13) σ).det.natAbs = 1 := by
  let v : Fin 12 → Fin 12 := ![9,3,11,2,7,1,8,5,6,4,0,10]
  let w : Fin 12 → Fin 12 := ![10,5,3,1,9,7,8,4,6,0,11,2]
  let σ : Equiv.Perm (Fin (13-1)) := ⟨v,w,by decide +kernel,by decide +kernel⟩
  let N : Matrix (Fin 13) (Fin 13) ℤ := Matrix.of ![
    ![99,-109,-306,298,-99,-188,603,-189,-100,297,-307,-108,100],
    ![-109,118,337,-324,107,209,-661,202,111,-327,334,121,-108],
    ![-306,337,946,-919,306,579,-1861,581,306,-915,947,334,-307],
    ![298,-324,-919,891,-296,-570,1808,-560,-303,893,-915,-327,297],
    ![-99,107,306,-296,99,192,-606,188,104,-303,306,111,-100],
    ![-188,209,579,-570,192,355,-1144,362,188,-560,581,202,-189],
    ![603,-661,-1861,1808,-606,-1144,3667,-1144,-606,1808,-1861,-661,603],
    ![-189,202,581,-560,188,362,-1144,355,192,-570,579,209,-188],
    ![-100,111,306,-303,104,188,-606,192,99,-296,306,107,-99],
    ![297,-327,-915,893,-303,-560,1808,-570,-296,891,-919,-324,298],
    ![-307,334,947,-915,306,581,-1861,579,306,-919,946,337,-306],
    ![-108,121,334,-327,111,202,-661,209,107,-324,337,118,-109],
    ![100,-108,-307,297,-100,-189,603,-188,-99,298,-306,-109,99]]
  have h : toep (n:=13) σ * N = 1 := by decide +kernel
  have hu : IsUnit (toep (n:=13) σ).det :=
    IsUnit.of_mul_eq_one N.det (by rw [← Matrix.det_mul,h,Matrix.det_one])
  exact ⟨σ,Int.isUnit_iff_natAbs_eq.mp hu⟩
end OMA.S_oeis_a374242.Finite

section
open Finset Function
namespace OMA.S_oeis_a374242.Ladder
theorem ladder_zero {R : Type*} [CommRing R] (r : ℕ) (d : ℕ) (hd : d=6*r+3)
    (w : R) (L Y : ℕ → R)
    (hiL : L 2 = 2*w-L d-L 1-Y 1+(d:R)*Y d)
    (hiY : Y 2 = 2*w-L d-L 1)
    (hL : ∀ i, 2 ≤ i → i < d → L (i+1) = 2*w-Y (i-1)-Y i-L i)
    (hY : ∀ i, 2 ≤ i → i < d → Y (i+1) = w-Y (i-1)-L i+L (i-1))
    (hl : w-L (d-1)-Y 1-Y d=0)
    (hy : (1-(d:R))*w+(d:R)*L 1-Y (d-1)-L d+L (d-1)=0)
    (hf : (d:R)*w+(∑ j ∈ range d, (L (j+1)+Y (j+1)))-L 1+Y 1-(d:R)*Y d=0) :
    w=0 ∧ ∀ i, 1 ≤ i → i ≤ d → L i=0 ∧ Y i=0 := by
  let advance (s : (R × R × R × R × R × R)) : (R × R × R × R × R × R) :=
    let l := 2*s.2.2.2.2.1 - s.2.2.2.1 - s.2.1 - s.1
    let y := s.2.2.2.2.1 - s.2.2.2.1 - s.1 + s.2.2.1
    (l,y,s.1,s.2.1,s.2.2.2.2.1,s.2.2.2.2.2 + (l+y))

  let jump (q : R) (s : (R × R × R × R × R × R)) : (R × R × R × R × R × R) :=
    let g := 4*q*(s.1+s.2.2.2.1-s.2.2.2.2.1)
    ⟨s.1+g,s.2.1+g,s.2.2.1-g,s.2.2.2.1-g,s.2.2.2.2.1,
      s.2.2.2.2.2+q*(4*s.1+4*s.2.2.2.1+2*s.2.2.2.2.1)⟩

  have six_steps (s : (R × R × R × R × R × R)) :
      advance^[6] s = jump 1 s := by
    change advance (advance (advance (advance (advance (advance s))))) = _
    rcases s with ⟨l,y,pl,py,bo,total⟩
    simp only [advance,jump,Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_,True.intro,?_⟩ <;> ring

  have jumps_add (p q : R) (s : (R × R × R × R × R × R)) :
      jump p (jump q s) = jump (p+q) s := by
    rcases s with ⟨l,y,pl,py,bo,total⟩
    simp only [jump,Prod.mk.injEq]
    refine ⟨?_,?_,?_,?_,True.intro,?_⟩ <;> ring

  have advance_blocks (r : ℕ) (s : (R × R × R × R × R × R)) :
      advance^[6*r] s = jump (r:R) s := by
    induction r with
    | zero => rcases s with ⟨l,y,pl,py,bo,total⟩; simp [jump]
    | succ r ih =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply,six_steps,ih,jumps_add]
      simp [add_comm]

  let start (d a b c e w : R) : (R × R × R × R × R × R) :=
    let l := 2*w-c-a-b+d*e
    let y := 2*w-c-a
    ⟨l,y,a,b,w,a+b+(l+y)⟩

  have end_zero (q a b c e w : R)
      (s : (R × R × R × R × R × R)) (hs : s = advance (jump q (start (6*q+3) a b c e w)))
      (hc : s.1 = c) (he : s.2.1 = e) (hl : w-s.2.2.1-b-e = 0)
      (hy : (1-(6*q+3))*w+(6*q+3)*a-s.2.2.2.1-c+s.2.2.1 = 0)
      (hf : (6*q+3)*w+s.2.2.2.2.2-a+b-(6*q+3)*e = 0) :
      a=0 ∧ b=0 ∧ c=0 ∧ e=0 ∧ w=0 := by
    subst s
    simp only [advance,jump,start] at hc he hl hy hf
    refine ⟨?_,?_,?_,?_,?_⟩
    · linear_combination (1) * he + (-1) * hl
    · linear_combination (144*q^3 + 156*q^2 + 66*q + 11) * hc + (-3*(2*q + 1)*(48*q^2 + 40*q + 9)) * he + (3*(2*q + 1)^2*(12*q + 5)) * hl + (3*(2*q + 1)*(4*q + 1)) * hy + (2*(12*q^2 + 9*q + 2)) * hf
    · linear_combination (-144*q^3 - 180*q^2 - 74*q - 11) * hc + ((2*q + 1)*(12*q + 5)*(12*q + 7)) * he + (-(2*q + 1)*(72*q^2 + 78*q + 23)) * hl + (-(2*q + 1)*(12*q + 5)) * hy + (-(2*q + 1)*(12*q + 5)) * hf
    · linear_combination (-2*(3*q + 1)*(4*q + 1)) * hc + ((4*q + 1)*(12*q + 7)) * he + (-(2*q + 1)*(12*q + 5)) * hl + (-4*q - 1) * hy + (-4*q - 1) * hf
    · linear_combination (-24*q^2 - 14*q - 3) * hc + (8*(2*q + 1)*(3*q + 1)) * he + (-(2*q + 1)*(12*q + 5)) * hl + (-4*q - 1) * hy + (-4*q - 1) * hf

  let state (j : ℕ) : (R × R × R × R × R × R) :=
    ⟨L (j+2),Y (j+2),L (j+1),Y (j+1),w,
      ∑ i ∈ range (j+2), (L (i+1)+Y (i+1))⟩
  have hs0 : state 0 = start (d:R) (L 1) (Y 1) (L d) (Y d) w := by
    dsimp [state,start]
    simp only [sum_range_succ,sum_range_zero,zero_add]
    rw [hiL,hiY]
  have step (j : ℕ) (hj : j+2 < d) : state (j+1) = advance (state j) := by
    have hl' := hL (j+2) (by omega) hj
    have hy' := hY (j+2) (by omega) hj
    have hsum := sum_range_succ (fun i => L (i+1)+Y (i+1)) (j+2)
    dsimp [state,advance]
    have hj' : j+2-1=j+1 := by omega
    rw [hj'] at hl' hy'
    rw [hsum,hl',hy']
  have track (j : ℕ) (hj : j+2 ≤ d) : state j = advance^[j] (state 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [step j (by omega),ih (by omega),Function.iterate_succ_apply']
  let j := 6*r+1
  have hj : j+2=d := by dsimp [j]; omega
  have hj' : j+1=d-1 := by omega
  have hdR : (d:R)=6*(r:R)+3 := by rw [hd]; push_cast; ring
  have hend : state j = advance (jump (r:R) (start (6*(r:R)+3) (L 1) (Y 1) (L d) (Y d) w)) := by
    rw [track j (by omega),hs0]
    change advance^[(6*r).succ] _ = _
    rw [Function.iterate_succ_apply',advance_blocks,hdR]
  have fin := end_zero (r:R) (L 1) (Y 1) (L d) (Y d) w (state j) hend
    (by simp [state,hj]) (by simp [state,hj]) (by simpa [state,hj'] using hl)
    (by simpa [state,hj',← hdR] using hy) (by simpa [state,hj,← hdR] using hf)
  rcases fin with ⟨h1,h2,h3,h4,hw⟩
  refine ⟨hw,?_⟩
  intro i hi hi'
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases ha : i=1
    · simpa [ha] using And.intro h1 h2
    by_cases hb : i=2
    · subst i; rw [hiL,hiY,h1,h2,h3,h4,hw]; simp
    have hp : 2 ≤ i-1 := by omega
    obtain ⟨al,ay⟩ := ih (i-1) (by omega) (by omega) (by omega)
    obtain ⟨bl,by'⟩ := ih (i-1-1) (by omega) (by omega) (by omega)
    have li := hL (i-1) hp (by omega)
    have yi := hY (i-1) hp (by omega)
    have ei : i-1+1=i := by omega
    simpa [ei,al,ay,bl,by',hw] using And.intro li yi
end OMA.S_oeis_a374242.Ladder
end

namespace OMA.S_oeis_a374242.Wider

variable {R : Type*} [CommRing R]

/-- Two applications of the middle recurrence restore the original entry. -/
theorem middle_period {m : ℕ} (M : ℕ → R) (w : R)
    (rec : ∀ j< m, M (j+2)=w-M j) (j : ℕ) (hj : j+2< m) : M (j+4)=M j := by
  have h₁ := rec j (by omega)
  have h₂ := rec (j+2) hj
  change M (j+4)=w-M (j+2) at h₂
  rw [h₂,h₁]
  ring

/-- A block of four middle entries has sum 2w. -/
theorem middle_four {m : ℕ} (M : ℕ → R) (w : R)
    (rec : ∀ j< m, M (j+2)=w-M j) (j : ℕ) (hj : j+1< m) :
    M j+M (j+1)+M (j+2)+M (j+3)=2*w := by
  rw [rec j (by omega),show M (j+3)=w-M (j+1) from rec (j+1) hj]
  ring

private theorem middle_quarters (M : ℕ → R) (w : R) (n : ℕ)
    (rec : ∀ j<4*n, M (j+2)=w-M j) :
    M (4*n)=M 0 ∧ M (4*n+1)=M 1 ∧
      (∑ j ∈ Finset.range (4*n), M (j+1)) = ((2*n:ℕ):R)*w := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h₀,h₁,hs⟩ := ih (fun j hj => rec j (by omega))
    have a := middle_period M w rec (4*n) (by omega)
    have b := middle_period M w rec (4*n+1) (by omega)
    have c := middle_four M w rec (4*n+1) (by omega)
    rw [show 4*(n+1)=4*n+4 by omega]
    refine ⟨a.trans h₀, b.trans h₁, ?_⟩
    simp only [Finset.sum_range_succ, hs, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hs
    linear_combination c

/-- For d=6r+3 the middle interval has length divisible by four. Its endpoints
determine the opposite boundary entries and its interior sum. -/
theorem middle_segment {r d m : ℕ} (hd : d=6*r+3) (hm : m=2*d-2)
    (M : ℕ → R) (w Ld Y1 : R) (rec : ∀ j< m, M (j+2)=w-M j)
    (hL : M 0=Ld) (hR : M (m+1)=Y1) :
    M 1=Y1 ∧ M m=Ld ∧ (∑ j ∈ Finset.range m, M (j+1)) = ((d-1:ℕ):R)*w := by
  have hlen : m=4*(3*r+1) := by omega
  have ha := middle_quarters M w (3*r+1) (fun j hj => rec j (by omega))
  rw [←hlen] at ha
  exact ⟨ha.2.1.symm.trans hR,ha.1.trans hL,by simpa only [show 2*(3*r+1)=d-1 by omega] using ha.2.2⟩

/-- Zero middle forcing and zero endpoint data force every middle entry to vanish. -/
theorem middle_zero {r d m : ℕ} (hd : d=6*r+3) (hm : m=2*d-2)
    (M : ℕ → R) (w Ld Y1 : R) (rec : ∀ j< m, M (j+2)=w-M j)
    (hL : M 0=Ld) (hR : M (m+1)=Y1) (hw : w=0) (hLd : Ld=0) (hY : Y1=0) :
    ∀ j, j≤ m+1 → M j=0 := by
  have h₀ := hL.trans hLd
  have h₁ := (middle_segment hd hm M w Ld Y1 rec hL hR).1.trans hY
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hz : j=0
    · simpa [hz] using h₀
    by_cases ho : j=1
    · simpa [ho] using h₁
    have hr := rec (j-2) (by omega)
    rw [show j-2+2=j by omega,hw,ih (j-2) (by omega) (by omega),sub_zero] at hr
    exact hr

end OMA.S_oeis_a374242.Wider

section
open Matrix Finset
namespace OMA.S_oeis_a374242.Wider
variable {R : Type*} [CommRing R]

theorem bordered_kernel_zero (r d N : ℕ) (hd : d=6*r+3) (hN : N=4*d-2)
    (A : Matrix (Fin (N+1)) (Fin (N+1)) R) (h00 : A 0 0=1)
    (h0s : ∀ j : Fin N, A 0 j.succ=(if j.val=0 then 0 else if j.val=3*d-2 then 2 else if j.val=4*d-3 then 1-(d:R) else 1))
    (hs0 : ∀ i : Fin N, A i.succ 0=(if i.val=0 then 0 else if i.val=3*d-2 then 2 else if i.val=4*d-3 then 1-(d:R) else 1))
    (hss : ∀ i j : Fin N, A i.succ j.succ=
      -(if Nat.dist i.val j.val=1 then 1 else 0)
      -(if Nat.dist i.val j.val=3*d-2 then 1 else 0)
      +(if Nat.dist i.val j.val=3*d-1 then 1 else 0)
      +(if Nat.dist i.val j.val=4*d-3 then (d:R) else 0))
    (v : Fin (N+1) → R) (h : A.mulVec v=0) : v=0 := by
  let weight (d i : ℕ) : R :=
    if i=1 then 0 else if i=3*d-1 then 2 else if i=4*d-2 then 1-(d:R) else 1
  let pad := fun {n : ℕ} (u : Fin (n+1) → R) (i : ℕ) =>
    if hi : 1≤ i ∧ i≤ n then u ⟨i,by omega⟩ else 0
  let borderCoefficient (d j : ℕ) : R :=
    if j=0 then 0 else if j=3*d-2 then 2 else if j=4*d-3 then 1-(d:R) else 1
  have raw_zero (r d N : ℕ) (hd : d=6*r+3) (hN : N=4*d-2) (w : R) (x : ℕ → R)
      (x0 : x 0=0) (outside : ∀ k, N< k → x k=0)
      (top : w+(∑ j ∈ range N,x (j+1))-x 1+x (3*d-1)-(d:R)*x N=0)
      (row : ∀ i, 1≤ i → i≤ N →
        weight d i*w - (x (i-1)+x (i+1)) -
        (x (i-(3*d-2))+x (i+(3*d-2))) +
        (x (i-(3*d-1))+x (i+(3*d-1))) +
        (d:R)*(x (i-(4*d-3))+x (i+(4*d-3)))=0) :
      w=0 ∧ ∀ i, 1≤ i → i≤ N → x i=0 := by
    let T := 3*d-2
    let m := 2*d-2
    let M := fun i => x (d+i)
    let Y := fun i => x (T+i)
    have hd3 : 3≤ d := by omega
    have hT : T=3*d-2 := rfl
    have hm : m=2*d-2 := rfl
    have yp : T+1=3*d-1 := by omega
    have yd : T+d=N := by omega
    have mend : d+m+1=T+1 := by omega
    have mend' : M (m+1)=Y 1 := by change x (d+(m+1))=x (T+1); congr 1
    have recurM (j : ℕ) (hj : j< m) : M (j+2)=w-M j := by
      have e:=row (d+j+1) (by omega) (by omega)
      simp only [weight,if_neg (show d+j+1≠1 by omega),if_neg (show d+j+1≠3*d-1 by omega),
        if_neg (show d+j+1≠4*d-2 by omega),one_mul] at e
      have z1 : d+j+1-(3*d-2)=0 := by omega
      have z2 : d+j+1-(3*d-1)=0 := by omega
      have z3 : d+j+1-(4*d-3)=0 := by omega
      rw [z1,z2,z3,x0,outside (d+j+1+(3*d-2)) (by omega),outside (d+j+1+(3*d-1)) (by omega),
          outside (d+j+1+(4*d-3)) (by omega)] at e
      rw [show d+j+1-1=d+j by omega] at e
      change x (d+j+2)=w-x (d+j)
      linear_combination -e
    obtain ⟨first,last,midSum⟩:=middle_segment hd hm M w (x d) (Y 1) recurM (by simp [M]) mend'
    have eqL1 : -x 2-Y 1+Y 2+(d:R)*Y d=0 := by
      have e:=row 1 (by omega) (by omega)
      simp [weight] at e
      dsimp only [Y]
      rw [show 1-(3*d-2)=0 by omega,show 1-(3*d-1)=0 by omega,
        show 1-(4*d-3)=0 by omega,x0,show 1+(3*d-2)=T+1 by omega,
        show 1+(3*d-1)=T+2 by omega,show 1+(4*d-3)=T+d by omega] at e
      linear_combination e
    have eqY1 : Y 2=2*w-x d-x 1 := by
      have e:=row (T+1) (by omega) (by omega)
      simp only [weight,if_neg (show T+1≠1 by omega),if_pos yp] at e
      have h : x T=x d := by simpa only [M,show d+m=T by omega] using last
      rw [show T+1-1=T by omega,h,show T+1-(3*d-2)=1 by omega,
          show T+1-(3*d-1)=0 by omega,show T+1-(4*d-3)=0 by omega,x0,
          outside (T+1+(3*d-2)) (by omega),outside (T+1+(3*d-1)) (by omega),
          outside (T+1+(4*d-3)) (by omega)] at e
      change x (T+2)=_
      linear_combination -e
    have left (i : ℕ) (lo : 2≤ i) (hi : i< d) :
        w-x (i-1)-x (i+1)-Y i+Y (i+1)=0 := by
      have e:=row i (by omega) (by omega)
      dsimp only [Y]
      simp only [weight,if_neg (show i≠1 by omega),if_neg (show i≠3*d-1 by omega),
        if_neg (show i≠4*d-2 by omega),one_mul] at e
      rw [show i-(3*d-2)=0 by omega,show i-(3*d-1)=0 by omega,
        show i-(4*d-3)=0 by omega,x0,outside (i+(4*d-3)) (by omega),
        show i+(3*d-2)=T+i by omega,show i+(3*d-1)=T+(i+1) by omega] at e
      linear_combination e
    have right (i : ℕ) (lo : 2≤ i) (hi : i< d) :
        Y (i+1)=w-Y (i-1)-x i+x (i-1) := by
      have e:=row (T+i) (by omega) (by omega)
      dsimp only [Y]
      simp only [weight,if_neg (show T+i≠1 by omega),if_neg (show T+i≠3*d-1 by omega),
        if_neg (show T+i≠4*d-2 by omega),one_mul] at e
      rw [show T+i-(3*d-2)=i by omega,show T+i-(3*d-1)=i-1 by omega,
        show T+i-(4*d-3)=0 by omega,x0,outside (T+i+(3*d-2)) (by omega),
        outside (T+i+(3*d-1)) (by omega),outside (T+i+(4*d-3)) (by omega),
        show T+i-1=T+(i-1) by omega] at e
      linear_combination -e
    have lEnd : w-x (d-1)-Y 1-Y d=0 := by
      have e:=row d (by omega) (by omega)
      have h : x (d+1)=Y 1 := first
      rw [h] at e
      simp only [weight,if_neg (show d≠1 by omega),if_neg (show d≠3*d-1 by omega),
        if_neg (show d≠4*d-2 by omega),one_mul] at e
      rw [show d-(3*d-2)=0 by omega, show d-(3*d-1)=0 by omega,
        show d-(4*d-3)=0 by omega,x0,outside (d+(3*d-1)) (by omega),
        outside (d+(4*d-3)) (by omega), show d+(3*d-2)=T+d by omega] at e
      change w-x (d-1)-Y 1-x (T+d)=0
      linear_combination e
    have rEnd : (1-(d:R))*w+(d:R)*x 1-Y (d-1)-x d+x (d-1)=0 := by
      have e:=row N (by omega) (by omega)
      simp only [weight,if_neg (show N≠1 by omega),if_neg (show N≠3*d-1 by omega),if_pos hN] at e
      rw [outside (N+1) (by omega),outside (N+(3*d-2)) (by omega),
        outside (N+(3*d-1)) (by omega),outside (N+(4*d-3)) (by omega),
        show N-(3*d-2)=d by omega,show N-(3*d-1)=d-1 by omega,
        show N-(4*d-3)=1 by omega,show N-1=T+(d-1) by omega] at e
      dsimp [Y]
      linear_combination e
    have splitSum : (∑ j ∈ range N,x (j+1)) =
        (∑ j ∈ range d,x (j+1))+(∑ j ∈ range m, M (j+1))+(∑ j ∈ range d,Y (j+1)) := by
      rw [show N=d+m+d by omega,Finset.sum_range_add,Finset.sum_range_add]
      simp only [M,Y,show d+m=T by omega,Nat.add_assoc]
    have dc : ((d-1 : ℕ) : R)=(d:R)-1 := by rw [Nat.cast_sub (by omega : 1≤ d),Nat.cast_one]
    have finEq : (d:R)*w+(∑ j ∈ range d,(x (j+1)+Y (j+1)))-x 1+Y 1-(d:R)*Y d=0 := by
      rw [splitSum,midSum,dc,←yp,←yd] at top
      rw [Finset.sum_add_distrib]
      change _+_ -x 1+x (T+1)-(d:R)*x (T+d)=0
      linear_combination top
    obtain ⟨hw,hly⟩ := Ladder.ladder_zero r d hd w x Y (by linear_combination -eqL1 + eqY1)
      eqY1 (fun i lo hi => by linear_combination -(left i lo hi)+(right i lo hi)) right lEnd rEnd finEq
    refine ⟨hw,?_⟩
    have midZero:=middle_zero hd hm M w (x d) (Y 1) recurM (by simp [M]) mend' hw
      (hly d (by omega) (by omega)).1 (hly 1 (by omega) (by omega)).2
    intro i lo hi
    by_cases h:i≤ d
    · exact (hly i lo h).1
    by_cases h':i≤ T
    · have eq:=midZero (i-d) (by omega)
      simpa only [M,show d+(i-d)=i by omega] using eq
    · have eq:=(hly (i-T) (by omega) (by omega)).2
      simpa only [Y,show T+(i-T)=i by omega] using eq
  have pad_succ {N : ℕ} (v : Fin (N+1) → R) (j : Fin N) :
      pad v (j.val+1) = v j.succ := by
    have hj := j.isLt
    dsimp only [pad]
    rw [dif_pos (by omega)]
    rfl
  have pick_sum {N : ℕ} (v : Fin (N+1) → R) (i : ℕ) :
      (∑ j : Fin N, if j.val+1=i then v j.succ else 0) = pad v i := by
    by_cases hi : 1≤ i ∧ i≤ N
    · let t : Fin N := ⟨i-1,by omega⟩
      have h (j : Fin N) : j.val+1=i ↔ j=t := by
        have ht : t.val=i-1 := rfl
        rw [Fin.ext_iff]
        omega
      simp only [h,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      dsimp only [pad]
      rw [dif_pos hi]
      congr 1
      apply Fin.ext
      change i-1+1=i
      omega
    · have h (j : Fin N) : j.val+1≠i := by have := j.isLt; omega
      simp [h,pad,hi]
  have dist_sum {N : ℕ} (v : Fin (N+1) → R) (i : Fin N) (k : ℕ) (hk : 0< k) (c : R) :
      (∑ j : Fin N, (if Nat.dist i.val j.val=k then c else 0)*v j.succ) =
      c*(pad v (i.val+1-k)+pad v (i.val+1+k)) := by
    have part (j : Fin N) :
        (if Nat.dist i.val j.val=k then c else 0)*v j.succ=
        c*((if j.val+1=i.val+1-k then v j.succ else 0)+(if j.val+1=i.val+1+k then v j.succ else 0)) := by
      have d : Nat.dist i.val j.val=k ↔ j.val+1=i.val+1-k ∨ j.val+1=i.val+1+k := by
        unfold Nat.dist
        omega
      by_cases hl : j.val+1=i.val+1-k
      · have hr : j.val+1≠i.val+1+k := by omega
        simp [d,hl,show i.val+1-k≠i.val+1+k by omega]
      · simp [d,hl]
    simp_rw [part]
    rw [←Finset.mul_sum,Finset.sum_add_distrib,pick_sum,pick_sum]
  have sum_pad {N : ℕ} (v : Fin (N+1) → R) :
      (∑ j : Fin N, v j.succ) = ∑ j ∈ range N, pad v (j+1) := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun j _ => (pad_succ v j).symm)
  have weight_id {d : ℕ} (hd : 3≤ d) (j : ℕ) :
      borderCoefficient d j=(weight d (j+1) : R) := by
    unfold borderCoefficient weight
    split_ifs <;> first | rfl | omega
  have border_sum {d N : ℕ} (hd : 3≤ d) (hN : N=4*d-2) (v : Fin (N+1) → R) :
      (∑ j : Fin N,borderCoefficient d j.val*v j.succ)=
      (∑ j ∈ range N,pad v (j+1))-pad v 1+pad v (3*d-1)-(d:R)*pad v N := by
    have pointwise (j : Fin N) :
        borderCoefficient d j.val*v j.succ=
        v j.succ-(if j.val+1=1 then v j.succ else 0)+(if j.val+1=3*d-1 then v j.succ else 0)-
        (d:R)*(if j.val+1=N then v j.succ else 0) := by
      unfold borderCoefficient
      split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [pointwise]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
      sum_pad,pick_sum,pick_sum,pick_sum]
  change ∀ j : Fin N, A 0 j.succ=borderCoefficient d j.val at h0s
  change ∀ i : Fin N, A i.succ 0=borderCoefficient d i.val at hs0
  have hd3 : 3≤ d := by omega
  have ht : v 0+(∑ j ∈ range N,pad v (j+1))-pad v 1+pad v (3*d-1)-(d:R)*pad v N=0 := by
    have e:=congrFun h 0
    change (∑ j : Fin (N+1),A 0 j*v j)=0 at e
    rw [Fin.sum_univ_succ,h00,one_mul] at e
    simp_rw [h0s] at e
    rw [border_sum hd3 hN] at e
    linear_combination e
  have ri (i : Fin N) :
      weight d (i.val+1)*v 0 - (pad v (i.val+1-1)+pad v (i.val+1+1)) -
      (pad v (i.val+1-(3*d-2))+pad v (i.val+1+(3*d-2))) +
      (pad v (i.val+1-(3*d-1))+pad v (i.val+1+(3*d-1))) +
      (d:R)*(pad v (i.val+1-(4*d-3))+pad v (i.val+1+(4*d-3)))=0 := by
    have e:=congrFun h i.succ
    change (∑ j : Fin (N+1), A i.succ j*v j)=0 at e
    rw [Fin.sum_univ_succ,hs0,weight_id hd3] at e
    simp_rw [hss,add_mul,sub_mul,neg_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] at e
    rw [dist_sum v i 1 (by decide),dist_sum v i (3*d-2) (by omega),
      dist_sum v i (3*d-1) (by omega),dist_sum v i (4*d-3) (by omega)] at e
    linear_combination e
  have hh:=raw_zero r d N hd hN (v 0) (pad v) (by simp [pad])
    (fun k hk => by simp [pad,show ¬k≤ N by omega]) ht (by
      intro i lo hi
      let j : Fin N := ⟨i-1,by omega⟩
      have ej : j.val+1=i := by change i-1+1=i; omega
      simpa only [ej] using ri j)
  funext j
  induction j using Fin.cases with
  | zero => exact hh.1
  | succ j =>
    have := hh.2 (j.val+1) (by omega) (by have := j.isLt; omega)
    change v j.succ = 0
    exact (pad_succ v j).symm.trans this
end OMA.S_oeis_a374242.Wider
end

namespace OMA.S_oeis_a374242.Wider
/-- An integral matrix with trivial kernel over every prime field has absolute determinant one. -/
theorem unit_of_prime_kernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hinj : ∀ (p : ℕ) [Fact p.Prime] (x : Fin n → ZMod p),
      (A.map (Int.castRingHom (ZMod p))).mulVec x = 0 → x=0) : A.det.natAbs=1 := by
  by_contra h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  let _ : Fact p.Prime := ⟨hp⟩
  have hi : (p : ℤ) ∣ A.det := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
  have hz : (A.det : ZMod p)=0 := (CharP.intCast_eq_zero_iff (ZMod p) p A.det).mpr hi
  have hm : (A.map (Int.castRingHom (ZMod p))).det = 0 := by
    exact ((Int.castRingHom (ZMod p)).map_det A).symm.trans hz
  obtain ⟨x,hx,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hm
  exact hx (hinj p x h0)

/-- The first row and column take first differences and the interior takes second differences,
with the determinant preserved by the two triangular operations. -/
theorem exists_secondDifference (n : ℕ) (h : ℕ → ℤ) :
    ∃ B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      B.det = (Matrix.of (fun i j : Fin (n+1) => h (Nat.dist i.val j.val))).det ∧
      B 0 0 = h 0 ∧
      (∀ j : Fin n, B 0 j.succ = h (j.val+1)-h j.val) ∧
      (∀ i : Fin n, B i.succ 0 = h (i.val+1)-h i.val) ∧
      ∀ i j : Fin n, B i.succ j.succ = 2*h (Nat.dist i.val j.val) -
        h (Nat.dist (i.val+1) j.val) - h (Nat.dist i.val (j.val+1)) := by
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := fun i =>
    Fin.cases (fun j => if j=0 then 1 else 0)
      (fun k j => (if j=k.succ then 1 else 0) - (if j=k.castSucc then 1 else 0)) i
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of fun i j => h (Nat.dist i.val j.val)
  have dz (j : Fin (n+1)) : D 0 j=(if j=0 then 1 else 0) := rfl
  have ds (i : Fin n) (j : Fin (n+1)) : D i.succ j =
      (if j=i.succ then 1 else 0)-(if j=i.castSucc then 1 else 0) := rfl
  have left0 (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (j : Fin (n+1)) : (D*M) 0 j=M 0 j := by
    simp [Matrix.mul_apply,dz,ite_mul]
  have left1 (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i : Fin n) (j : Fin (n+1)) :
      (D*M) i.succ j=M i.succ j-M i.castSucc j := by
    simp [Matrix.mul_apply,ds,sub_mul,Finset.sum_sub_distrib,ite_mul]
  have right0 (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i : Fin (n+1)) :
      (M*D.transpose) i 0=M i 0 := by
    simp [Matrix.mul_apply,Matrix.transpose_apply,dz,mul_ite]
  have right1 (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (i : Fin (n+1)) (j : Fin n) :
      (M*D.transpose) i j.succ=M i j.succ-M i j.castSucc := by
    simp [Matrix.mul_apply,Matrix.transpose_apply,ds,mul_sub,Finset.sum_sub_distrib,mul_ite]
  have diagD (i : Fin (n+1)) : D i i=1 := by
    induction i using Fin.cases with
    | zero => simp [dz]
    | succ i =>
      have ne : i.succ ≠ i.castSucc := by intro e; have := congrArg Fin.val e; simp at this
      simp [ds,ne]
  have detD : D.det=1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [diagD]
    · intro i j hij
      induction i using Fin.cases with
      | zero => simp only [dz]; split_ifs with eq <;> simp_all
      | succ i =>
        have e₁ : j ≠ i.succ := by intro e; subst j; exact lt_irrefl _ hij
        have e₂ : j ≠ i.castSucc := by intro e; subst j; have hh : i.val+1 < i.val := hij; omega
        simp [ds,e₁,e₂]
  refine ⟨D*A*D.transpose,?_,?_,?_,?_,?_⟩
  · simp [Matrix.det_mul,Matrix.det_transpose,detD,A]
  · simp [right0,left0,A,Nat.dist]
  · intro j
    simp [right1,left0,A,Nat.dist]
  · intro i
    simp [right0,left1,A,Nat.dist]
  · intro i j
    simp [right1,left1,A,Nat.dist_add_add_right]
    ring
end OMA.S_oeis_a374242.Wider

namespace OMA.S_oeis_a374242.Wider

/-- Integer border and interior double differences for the rotated tail, including the main diagonal. -/
theorem tail_coefficient_facts (d : ℕ) (hd : 3≤d) :
  let h : ℕ → ℤ := fun k =>
    if k=0 then 1 else if k+1=4*d-1 then ((4*d-1-d:ℕ):ℤ)
    else if 4*d-1-d ≤ k then ((k+1:ℕ):ℤ) else (k:ℤ)
  h 0=1 ∧ h 1=1 ∧
    (∀ k, k<4*d-2 → h (k+1)-h k =
      if k=0 then 0 else if k=3*d-2 then 2 else if k=4*d-3 then 1-(d:ℤ) else 1) ∧
    (∀ k, 0<k → k≤4*d-3 → 2*h k - h (k-1) - h (k+1) =
      -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
      (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:ℤ) else 0)) ∧
    (∀ i j, i<4*d-2 → j<4*d-2 → let k := Nat.dist i j
      2*h k - h (Nat.dist (i+1) j) - h (Nat.dist i (j+1)) =
      -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
      (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:ℤ) else 0)) := by
  intro h
  have hz : h 0=1 := by simp [h]
  have ho : h 1=1 := by dsimp [h]; split_ifs <;> omega
  have diff (k : ℕ) (hk : k<4*d-2) : h (k+1)-h k =
      if k=0 then 0 else if k=3*d-2 then 2 else if k=4*d-3 then 1-(d:ℤ) else 1 := by
    by_cases h0 : k=0
    · subst k
      simp [hz,ho]
    by_cases hT : k=3*d-2
    · subst k
      simp (disch := omega) [h]
      omega
    by_cases hN : k=4*d-3
    · subst k
      simp (disch := omega) [h]
      omega
    by_cases hlt : k<3*d-2
    · simp (disch := omega) [h,h0,hT,hN]
      split_ifs <;> omega
    · simp (disch := omega) [h,h0,hT,hN]
      split_ifs <;> omega
  have second (k : ℕ) (hk : 0<k) (hb : k≤4*d-3) : 2*h k - h (k-1) - h (k+1) =
      -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
      (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:ℤ) else 0) := by
    have h₁ := diff (k-1) (show k-1<4*d-2 by omega)
    rw [show k-1+1=k by omega] at h₁
    have h₂ := diff k (show k<4*d-2 by omega)
    rw [show 2*h k - h (k-1) -
        h (k+1) =
      (h k-h (k-1))-
      (h (k+1)-h k) by ring,h₁,h₂]
    split_ifs <;> omega
  refine ⟨hz,ho,diff,second,?_⟩
  intro i j hi hj
  dsimp only
  by_cases he : i=j
  · subst j
    have h₁ : Nat.dist (i+1) i=1 := by unfold Nat.dist;omega
    have h₂ : Nat.dist i (i+1)=1 := by unfold Nat.dist;omega
    simp [h₁,h₂,hz,ho,show 0≠3*d-2 by omega,
      show 0≠3*d-1 by omega,show 0≠4*d-3 by omega]
  have hk : 0<Nat.dist i j := Nat.dist_pos_of_ne he
  have hb : Nat.dist i j ≤ 4*d-3 := by unfold Nat.dist;omega
  have cs := second _ hk hb
  by_cases hl : i<j
  · have a : Nat.dist (i+1) j=Nat.dist i j-1 := by unfold Nat.dist;omega
    have b : Nat.dist i (j+1)=Nat.dist i j+1 := by unfold Nat.dist;omega
    simpa only [a,b] using cs
  · have a : Nat.dist (i+1) j=Nat.dist i j+1 := by unfold Nat.dist;omega
    have b : Nat.dist i (j+1)=Nat.dist i j-1 := by unfold Nat.dist;omega
    rw [a,b,sub_right_comm]
    exact cs

end OMA.S_oeis_a374242.Wider

namespace OMA.S_oeis_a374242.Wider

/-- The rotated tail border and double differences commute with reduction to any coefficient ring. -/
theorem tail_coefficient_cast_facts {R : Type*} [CommRing R] (d : ℕ) (hd : 3≤d) :
  let h : ℕ → ℤ := fun k =>
    if k=0 then 1 else if k+1=4*d-1 then ((4*d-1-d:ℕ):ℤ)
    else if 4*d-1-d ≤ k then ((k+1:ℕ):ℤ) else (k:ℤ)
  let f : ℕ → R := fun k => (h k:R)
  f 0=1 ∧ f 1=1 ∧
    (∀ k, k<4*d-2 → f (k+1)-f k =
      if k=0 then 0 else if k=3*d-2 then 2 else if k=4*d-3 then 1-(d:R) else 1) ∧
    (∀ k, 0<k → k≤4*d-3 → 2*f k - f (k-1) - f (k+1) =
      -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
      (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:R) else 0)) ∧
    (∀ i j, i<4*d-2 → j<4*d-2 → let k := Nat.dist i j
      2*f k - f (Nat.dist (i+1) j) - f (Nat.dist i (j+1)) =
      -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
      (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:R) else 0)) := by
  intro h f
  have facts :
      h 0=1 ∧ h 1=1 ∧
        (∀ k, k<4*d-2 → h (k+1)-h k =
          if k=0 then 0 else if k=3*d-2 then 2 else if k=4*d-3 then 1-(d:ℤ) else 1) ∧
        (∀ k, 0<k → k≤4*d-3 → 2*h k - h (k-1) - h (k+1) =
          -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
          (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:ℤ) else 0)) ∧
        (∀ i j, i<4*d-2 → j<4*d-2 → let k := Nat.dist i j
          2*h k - h (Nat.dist (i+1) j) - h (Nat.dist i (j+1)) =
          -(if k=1 then 1 else 0) -(if k=3*d-2 then 1 else 0) +
          (if k=3*d-1 then 1 else 0) +(if k=4*d-3 then (d:ℤ) else 0)) := tail_coefficient_facts d hd
  obtain ⟨hz,ho,hf,hs,hc⟩ := facts
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [f,Int.cast_one] using congrArg (fun z : ℤ => (z:R)) hz
  · simpa only [f,Int.cast_one] using congrArg (fun z : ℤ => (z:R)) ho
  · intro k hk
    simpa only [f,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_one,Int.cast_ofNat,Int.cast_natCast]
      using congrArg (fun z : ℤ => (z:R)) (hf k hk)
  · intro k hk hb
    simpa only [f,Int.cast_mul,Int.cast_sub,Int.cast_neg,Int.cast_add,Int.cast_ite,Int.cast_zero,
      Int.cast_one,Int.cast_ofNat,Int.cast_natCast] using congrArg (fun z : ℤ => (z:R)) (hs k hk hb)
  · intro i j hi hj
    simpa only [f,Int.cast_mul,Int.cast_sub,Int.cast_neg,Int.cast_add,Int.cast_ite,Int.cast_zero,
      Int.cast_one,Int.cast_ofNat,Int.cast_natCast] using congrArg (fun z : ℤ => (z:R)) (hc i j hi hj)

end OMA.S_oeis_a374242.Wider

namespace OMA.S_oeis_a374242.Wider

/-- A unit determinant with the displayed rotated height yields an admissible witness. -/
private theorem rotated_witness (n d : ℕ) (hd : 0<d) (hn : d<n) (h : ℕ → ℤ)
    (hh : ∀ k, h k = if k=0 then 1 else if k+1=n then ((n-d : ℕ):ℤ)
      else if n-d≤k then ((k+1 : ℕ):ℤ) else (k:ℤ))
    (hu : (Matrix.of (fun i j : Fin n => h (Nat.dist i.val j.val))).det.natAbs=1) :
    ∃ σ : Equiv.Perm (Fin (n-1)), (toep (n:=n) σ).det.natAbs=1 := by
  let tailHeight (n d k : ℕ) : ℤ :=
    if k = 0 then 1 else if k+1 = n then ((n-d : ℕ) : ℤ)
    else if n-d ≤ k then ((k+1 : ℕ) : ℤ) else (k : ℤ)

  let tailMatrix (n d : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => tailHeight n d (Nat.dist i.val j.val)

  let tailPerm (n d : ℕ) : Equiv.Perm (Fin (n-1)) :=
    if hd : 0 < d ∧ d < n then
      let lo := n-d-1
      let f := fun j : ℕ => if j < lo then j else if j+1 < n-1 then j+1 else lo
      let g := fun j : ℕ => if j < lo then j else if j = lo then n-2 else j-1
      {
        toFun := fun j => ⟨f j, by dsimp [f,lo]; split_ifs <;> omega⟩
        invFun := fun j => ⟨g j, by dsimp [g,lo]; split_ifs <;> omega⟩
        left_inv := by
          intro j
          apply Fin.ext
          change g (f j) = j.val
          dsimp [g,f,lo]
          split_ifs <;> omega
        right_inv := by
          intro j
          apply Fin.ext
          change f (g j) = j.val
          dsimp [g,f,lo]
          split_ifs <;> omega
      }
    else Equiv.refl _

  have toep_tailPerm (n d : ℕ) (hd : 0 < d) (hn : d < n) :
      toep (n:=n) (tailPerm n d) = tailMatrix n d := by
    ext i j
    have hdist : Int.natAbs ((i.val : ℤ)-j.val) = Nat.dist i.val j.val := by
      rcases le_total i.val j.val with hij|hji
      · rw [Int.natAbs_natCast_sub_natCast_of_le hij,Nat.dist_eq_sub_of_le hij]
      · rw [Int.natAbs_natCast_sub_natCast_of_ge hji,Nat.dist_eq_sub_of_le_right hji]
    have hb : Nat.dist i.val j.val < n := by
      unfold Nat.dist
      omega
    simp only [toep,tailMatrix,Matrix.of_apply,hdist,tailHeight]
    by_cases hz : Nat.dist i.val j.val = 0
    · simp [hz]
    have hf : Nat.dist i.val j.val - 1 < n-1 := by omega
    simp only [hz,↓reduceIte,hf,↓reduceDIte,tailPerm,dif_pos (And.intro hd hn)]
    generalize hdx : Nat.dist i.val j.val = k at *
    change ((if k-1 < n-d-1 then k-1 else if k-1+1 < n-1 then k-1+1 else n-d-1 : ℕ) : ℤ)+1 =
      if k+1=n then ((n-d : ℕ) : ℤ) else if n-d≤k then ((k+1 : ℕ) : ℤ) else (k : ℤ)
    split_ifs <;> push_cast <;> omega

  have he : h = tailHeight n d := funext hh
  rw [he] at hu
  exact ⟨tailPerm n d, by rw [toep_tailPerm n d hd hn]; exact hu⟩

/-- Rotating the final 6r+3 off-diagonals gives a unit determinant in every dimension 24r+11. -/
theorem rotated_class_unit (r : ℕ) :
    ∃ σ : Equiv.Perm (Fin ((24*r+11)-1)), (toep (n:=24*r+11) σ).det.natAbs=1 := by
  let d := 6*r+3
  let N := 4*d-2
  have hd : d=6*r+3 := rfl
  have hN : N=4*d-2 := rfl
  have hd3 : 3≤d := by omega
  have size : 24*r+11=N+1 := by omega
  have nEq : N+1=4*d-1 := by omega
  let h : ℕ → ℤ := fun k =>
    if k=0 then 1 else if k+1=4*d-1 then ((4*d-1-d:ℕ):ℤ)
    else if 4*d-1-d≤k then ((k+1:ℕ):ℤ) else (k:ℤ)
  rw [size]
  apply rotated_witness (N+1) d (by omega) (by omega) h (by intro k; rw [nEq])
  obtain ⟨B,hdet,h00,h0j,hi0,hij⟩ := exists_secondDifference N h
  rw [←hdet]
  apply unit_of_prime_kernel
  intro p hp v hv
  obtain ⟨cz,_,cf,_,cc⟩ := tail_coefficient_cast_facts (R:=ZMod p) d hd3
  apply bordered_kernel_zero r d N hd hN (B.map (Int.castRingHom (ZMod p))) ?_ ?_ ?_ ?_ v hv
  · change (B 0 0 : ZMod p) = 1
    rw [h00]
    exact cz
  · intro j
    change (B 0 j.succ : ZMod p) = _
    rw [h0j,Int.cast_sub]
    exact cf j.val (by omega)
  · intro i
    change (B i.succ 0 : ZMod p) = _
    rw [hi0,Int.cast_sub]
    exact cf i.val (by omega)
  · intro i j
    change (B i.succ j.succ : ZMod p) = _
    rw [hij]
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    exact cc i.val j.val (by omega) (by omega)

end OMA.S_oeis_a374242.Wider

namespace OMA.R_oeis_a374242_R1

private theorem paired_det {p z : Type} [Fintype p] [DecidableEq p] [Fintype z] [DecidableEq z]
    (C D : Matrix p p ℤ) (V : Matrix p z ℤ) (W : Matrix z p ℤ) :
    let M := fromBlocks C (fun i => Sum.elim (D i) (V i))
      (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i)
      (fromBlocks C V W 1)
    2 ∣ M.det → 4 ∣ M.det := by
  intro M hm
  let S : Matrix (p ⊕ (p ⊕ z)) (p ⊕ (p ⊕ z)) ℤ := fromBlocks 1
    (fun i => Sum.elim ((1:Matrix p p ℤ) i) (fun _=>0)) 0 1
  let Q := fromBlocks (C+D) V (W+W) (1:Matrix z z ℤ)
  let L := fromBlocks (C-D) (0:Matrix p (p⊕z) ℤ)
      (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i) Q
  have idS : S.det=1 := by
    change (fromBlocks (1:Matrix p p ℤ) _ 0 (1:Matrix (p ⊕ z) (p ⊕ z) ℤ)).det=1
    exact (Matrix.det_fromBlocks_zero₂₁ (1:Matrix p p ℤ) _ (1:Matrix (p ⊕ z) (p ⊕ z) ℤ)).trans (by simp)
  have eq : M*S = S*L := by
    ext (i|i|i) (j|j|j) <;>
      simp [M,S,L,Q, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
    abel
  have prod : M.det=(C-D).det*Q.det := by
    have h := congrArg Matrix.det eq
    rw [Matrix.det_mul,Matrix.det_mul,idS,mul_one,one_mul] at h
    exact h.trans (Matrix.det_fromBlocks_zero₁₂ (C-D) _ Q)
  have eq₂ : ((C-D).det : ZMod 2) = (Q.det : ZMod 2) := by
    rw [Int.cast_det,Int.cast_det]
    have hmat : Q.map (fun x => (x:ZMod 2)) =
        fromBlocks ((C-D).map (fun x => (x:ZMod 2))) (V.map (fun x => (x:ZMod 2)))
          0 (1 : Matrix z z (ZMod 2)) := by
      ext (i|i) (j|j) <;> simp [Q, Matrix.fromBlocks, Matrix.one_apply, ZModModule.sub_eq_add,
        ZModModule.add_self, apply_ite]
    rw [hmat,det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
  have hp : (M.det : ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hm
  rw [prod,Int.cast_mul] at hp
  have hx : ((C-D).det : ZMod 2)=0 := by
    rw [← eq₂] at hp
    exact (show ∀ x : ZMod 2, x*x=0 → x=0 by decide) _ hp
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hx
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (eq₂ ▸ hx : (Q.det:ZMod 2)=0)
  exact ⟨u*v, by rw [prod,hu,hv]; ring⟩


/-- Reversal pairs the Toeplitz coordinates; only the middle coordinate can be fixed. -/
private theorem four_of_even {n : ℕ} (σ : Equiv.Perm (Fin (n-1))) :
    2 ∣ (toep (n:=n) σ).det → 4 ∣ (toep (n:=n) σ).det := by
  let m := n/2
  let t := n%2
  have ht : t≤1 := by dsimp [t]; omega
  have hn : n=2*m+t := by dsimp [m,t]; omega
  let l (i : Fin m) : Fin n := ⟨i.val, by omega⟩
  let r (i : Fin m) : Fin n := ⟨n-1-i.val, by have := i.isLt; omega⟩
  let z (i : Fin t) : Fin n := ⟨m+i.val, by have := i.isLt; omega⟩
  let f : (Fin m ⊕ (Fin m ⊕ Fin t)) → Fin n := Sum.elim l (Sum.elim r z)
  have ir : Function.Injective f := by
    intro i j
    rcases i with i | (i|i) <;> rcases j with j | (j|j) <;>
      simp only [f,Sum.elim_inl,Sum.elim_inr,Fin.ext_iff,l,r,z,
        Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] <;>
      have hi := i.isLt <;> have hj := j.isLt <;> omega
  have sur : Function.Surjective f := by
    intro j
    by_cases hj : j.val < m
    · exact ⟨.inl ⟨j.val,hj⟩,Fin.ext rfl⟩
    by_cases hr : n-1-j.val < m
    · refine ⟨.inr (.inl ⟨n-1-j.val,hr⟩),Fin.ext ?_⟩
      change n-1-(n-1-j.val)=j.val
      have := j.isLt
      omega
    · refine ⟨.inr (.inr ⟨j.val-m,by have := j.isLt; omega⟩),Fin.ext ?_⟩
      change m+(j.val-m)=j.val
      omega
  let e := Equiv.ofBijective f ⟨ir,sur⟩
  let A := toep (n:=n) σ
  have same {i j u v : Fin n}
      (h : i.val+u.val=j.val+v.val ∨ i.val+v.val=j.val+u.val) : A i j=A u v := by
    have hd : ((i.val:ℤ)-j.val).natAbs = ((u.val:ℤ)-v.val).natAbs := by
      rcases h with h|h
      · rw [show (i.val:ℤ)-j.val = -((u.val:ℤ)-v.val) by omega,Int.natAbs_neg]
      · rw [show (i.val:ℤ)-j.val = (u.val:ℤ)-v.val by omega]
    simp only [A,toep,Matrix.of_apply,hd]
  let C : Matrix (Fin m) (Fin m) ℤ := fun i j => A (l i) (l j)
  let D : Matrix (Fin m) (Fin m) ℤ := fun i j => A (l i) (r j)
  let V : Matrix (Fin m) (Fin t) ℤ := fun i j => A (l i) (z j)
  let W : Matrix (Fin t) (Fin m) ℤ := fun i j => A (z i) (l j)
  let M := fromBlocks C (fun i => Sum.elim (D i) (V i))
    (fun i j => Sum.elim (fun u => D u j) (fun u => W u j) i)
    (fromBlocks C V W 1)
  have phys : A.submatrix e e=M := by
    ext (i|i|i) (j|j|j)
    all_goals try rfl
    case inr.inl.inl =>
      change A (r i) (l j)=A (l i) (r j)
      apply same; left; dsimp [l,r]; have := i.isLt; have := j.isLt; omega
    case inr.inl.inr.inl =>
      change A (r i) (r j)=A (l i) (l j)
      apply same; left; dsimp [l,r]; have := i.isLt; have := j.isLt; omega
    case inr.inl.inr.inr =>
      change A (r i) (z j)=A (l i) (z j)
      apply same; left; dsimp [l,r,z]; have := i.isLt; have := j.isLt; omega
    case inr.inr.inr.inl =>
      change A (z i) (r j)=A (z i) (l j)
      apply same; left; dsimp [l,r,z]; have := i.isLt; have := j.isLt; omega
    case inr.inr.inr.inr =>
      have h : i=j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      subst j
      change A (z i) (z i) = (1:Matrix (Fin t) (Fin t) ℤ) i i
      simp [A,toep]
  have hdet : A.det=M.det := (Matrix.det_submatrix_equiv_self e A).symm.trans (congrArg Matrix.det phys)
  change 2 ∣ A.det → 4 ∣ A.det
  rw [hdet]
  exact paired_det C D V W

private theorem identity_unimodular (k : ℕ) (hk : 0 < k) :
    (toep (n:=4*k) (Equiv.refl _)).det.natAbs = 1 := by
  let entry (i j : ℕ) : ℤ :=
    if i = j then 1 else if i < j then (j : ℤ) - i else (i : ℤ) - j
  let row (n : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
    ∑ j ∈ range n, entry i j * f j
  have entry_diff₂ (i j : ℕ) :
      entry (i+2) j - 2 * entry (i+1) j + entry i j =
        (if j=i then 1 else 0) + (if j=i+2 then 1 else 0) := by
    unfold entry
    split_ifs <;> omega
  have row_diff₂ (n i : ℕ) (hi : i+2<n) (f : ℕ → ℤ) :
      row n f (i+2) - 2*row n f (i+1) + row n f i = f i + f (i+2) := by
    unfold row
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    calc
      _ = ∑ j ∈ range n, ((if j=i then f j else 0) + (if j=i+2 then f j else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        have h := congrArg (· * f j) (entry_diff₂ i j)
        split_ifs at h ⊢ <;> linear_combination h
      _ = _ := by simp [Finset.sum_add_distrib, (show i<n by omega), hi]
  let b (i : ℕ) : ℤ :=
    if i%4=1 then 1 else if i%4=3 then -1 else 0
  let h (i : ℕ) : ℤ :=
    if i%4=1 ∨ i%4=2 then -1 else 1
  have b_step (i : ℕ) : b i + b (i+2) = 0 := by
    unfold b
    split_ifs <;> omega
  have h_step (i : ℕ) : h i + h (i+2) = 0 := by
    unfold h
    split_ifs <;> omega
  have sums (k : ℕ) : (∑ i ∈ range (4*k), b i) = 0 ∧
      (∑ i ∈ range (4*k), h i) = 0 ∧ (∑ i ∈ range (4*k), (i : ℤ)*h i) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hb,hh,hw⟩ := ih
      simp only [Nat.mul_succ, Finset.sum_range_succ, hb, hh, hw]
      simp [b, h, Nat.add_mod]
      omega
  have row_zero (n : ℕ) (hn : 0<n) (f : ℕ → ℤ) :
      row n f 0 = f 0 + ∑ j ∈ range n, (j:ℤ)*f j := by
    unfold row
    calc
      _ = ∑ j ∈ range n, ((if j=0 then f 0 else 0) + (j:ℤ)*f j) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j=0
        · subst j; simp [entry]
        · simp [entry, hj, Ne.symm hj, Nat.pos_of_ne_zero hj]
      _ = _ := by simp [Finset.sum_add_distrib,hn]
  have row_diff₁ (n : ℕ) (hn : 1<n) (f : ℕ → ℤ) :
      row n f 1 - row n f 0 = f 0 + f 1 - ∑ j ∈ range n, f j := by
    unfold row
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ j ∈ range n, ((if j=0 then f 0 else 0) + (if j=1 then f 1 else 0) - f j) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases j with _ | _ | j
        · simp [entry]
        · simp [entry]
        · simp [entry]; ring
      _ = _ := by simp [Finset.sum_sub_distrib,Finset.sum_add_distrib,hn, (show 0<n by omega)]
  let particular (y : ℕ → ℤ) : ℕ → ℤ := Nat.twoStepInduction (motive := fun _ => ℤ) 0 0 (fun i u _ => y (i+2) - 2*y (i+1) + y i - u)
  have particular_step (y : ℕ → ℤ) (i : ℕ) : particular y (i+2) = y (i+2) - 2*y (i+1) + y i - particular y i := by simp only [particular, Nat.twoStepInduction]
  have row_linear (n i : ℕ) (t u : ℤ) (x : ℕ → ℤ) :
      row n (fun j => x j + t*b j + u*h j) i =
         row n x i + t*row n b i + u*row n h i := by
    unfold row
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  have interpolate (k : ℕ) (hk : 0<k) (y : ℕ→ℤ) :
      ∃ x : ℕ→ℤ, ∀ i < 4*k, row (4*k) x i = y i := by
    let n := 4*k
    have hn : 1<n := by dsimp [n]; omega
    let t := y 1-y 0-(row n (particular y) 1-row n (particular y) 0)
    let u := y 0-row n (particular y) 0-t*row n b 0
    let x := fun j => particular y j+t*b j+u*h j
    have hs := sums k
    have H0 : row n h 0 = 1 := by
      rw [row_zero _ (by omega), show (∑ i ∈ range n, (i:ℤ)*h i)=0 from hs.2.2]
      rfl
    have Hd : row n h 1-row n h 0=0 := by
      rw [row_diff₁ _ hn, show (∑ i ∈ range n, h i)=0 from hs.2.1]
      rfl
    have Bd : row n b 1-row n b 0=1 := by
      rw [row_diff₁ _ hn, show (∑ i ∈ range n, b i)=0 from hs.1]
      rfl
    have hx0 : row n x 0 = y 0 := by
      dsimp only [x]
      rw [row_linear,H0]
      dsimp only [u]
      ring
    have hx1 : row n x 1 = y 1 := by
      dsimp only [x]
      rw [row_linear, (show row n h 1=1 from by omega),
          (show row n b 1=row n b 0+1 from by omega)]
      dsimp only [u,t]
      ring
    refine ⟨x, ?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases i with _ | _ | i
      · exact hx0
      · exact hx1
      · have d := row_diff₂ n i hi x
        have bi := b_step i
        have hhi := h_step i
        have e0 := ih i (by omega) (by omega)
        have e1 := ih (i+1) (by omega) (by omega)
        dsimp only [x] at d
        rw [particular_step] at d
        change row n x (i+2) - 2*row n x (i+1) + row n x i = _ at d
        change row n x i = _ at e0
        change row n x (i+1) = _ at e1
        change row n x (i+2) = _
        linear_combination d - e0 + 2*e1 + t*bi + u*hhi
  have entry_refl {n : ℕ} (i j : Fin n) :
      toep (Equiv.refl (Fin (n-1))) i j = entry i j := by
    change (if _ then _ else if _ : _ then _ else _) = _
    simp only [Equiv.refl_apply]
    unfold entry
    have hi := i.isLt
    have hj := j.isLt
    have habs := Int.natCast_natAbs ((i.val:ℤ)-j.val)
    by_cases h : 0 ≤ (i.val:ℤ)-j.val
    · rw [abs_of_nonneg h] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
    · rw [abs_of_neg (by omega : (i.val:ℤ)-j.val < 0)] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
  classical
  let M := toep (n:=4*k) (Equiv.refl _)
  have cols (j : Fin (4*k)) := interpolate k hk (fun i => if i=j.val then 1 else 0)
  choose col hcol using cols
  let N : Matrix (Fin (4*k)) (Fin (4*k)) ℤ := Matrix.of fun i j => col j i
  have inv : M*N = 1 := by
    ext i j
    change (∑ v : Fin (4*k), M i v * col j v) = _
    change (∑ v : Fin (4*k), toep (Equiv.refl _) i v * col j v) = _
    simp_rw [entry_refl]
    rw [Fin.sum_univ_eq_sum_range (fun v => entry i.val v * col j v)]
    rw [Matrix.one_apply]
    have hc := hcol j i.val i.isLt
    simpa only [row, Fin.ext_iff] using hc
  have unit : IsUnit M.det := IsUnit.of_mul_eq_one N.det (by rw [← Matrix.det_mul, inv, Matrix.det_one])
  exact Int.isUnit_iff_natAbs_eq.mp unit


open scoped Matrix

private theorem bordered {p : Type} [Fintype p] [DecidableEq p] (A : Matrix p p ℤ)
    (B : Matrix p (Fin 2) ℤ) (x : p → ℤ) (ha : A.det.natAbs=1)
    (hs : A.transpose=A) (hx : A.mulVec x=fun i=>B i 0)
    (h0 : (fun i=>B i 0) ⬝ᵥ x=1) (h1 : (fun i=>B i 1) ⬝ᵥ x= -2) :
    (fromBlocks A B B.transpose (Matrix.of fun (_ _ : Fin 2) => (1:ℤ))).det.natAbs=9 := by
  let _ : Invertible A := A.invertibleOfIsUnitDet (Int.isUnit_iff_natAbs_eq.mpr ha)
  have hi : ⅟A = A⁻¹ := rfl
  have hiT : (⅟A).transpose = ⅟A := by rw [hi,Matrix.transpose_nonsing_inv,hs]
  let P := B.transpose*⅟A*B
  have symm : P.transpose=P := by simp only [P,Matrix.transpose_mul,Matrix.transpose_transpose,hiT,Matrix.mul_assoc]
  have hcol (i : p) : (⅟A*B) i 0 = x i := by
    change (⅟A).mulVec (fun j=>B j 0) i = x i
    rw [← hx, Matrix.mulVec_mulVec, invOf_mul_self,Matrix.one_mulVec]
  have hp (j : Fin 2) : P j 0 = (fun i=>B i j) ⬝ᵥ x := by
    simp only [P,Matrix.mul_assoc,Matrix.mul_apply, Matrix.transpose_apply, ← hcol, dotProduct]
  have p0 : P 0 0=1 := (hp 0).trans h0
  have p1 : P 1 0= -2 := (hp 1).trans h1
  have p2 : P 0 1= -2 := by
    have e := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℤ=>T 1 0) symm
    exact e.trans p1
  have hd := Matrix.det_fromBlocks₁₁ A B B.transpose (Matrix.of fun (_ _ : Fin 2) => (1:ℤ))
  rw [hd,Int.natAbs_mul,ha,one_mul]
  change (Matrix.det ((Matrix.of fun (_ _ : Fin 2) => (1:ℤ)) - P)).natAbs=9
  rw [Matrix.det_fin_two]
  simp [Matrix.sub_apply,p0,p1,p2]

private theorem sw_bound (k : ℕ) (hk : 0<k) :
    ∃ σ : Equiv.Perm (Fin (4*k+2-1)), (toep (n:=4*k+2) σ).det.natAbs=9 := by
  let N := 4*k
  have hN : 4 ≤ N := by dsimp [N]; omega
  let f (i j : ℕ) : ℤ := if i=j then 1 else if i<j then (j:ℤ)-i else (i:ℤ)-j
  let b (j : ℕ) : ℤ := if j%4=1 then 1 else if j%4=3 then -1 else 0
  have conv (q i : ℕ) : ∑ j ∈ range (4*q), f i j*b j =
      if i<4*q then (i:ℤ)-2*q else 2*q := by
    induction q with
    | zero => simp
    | succ q ih =>
      simp only [Nat.mul_succ,Finset.sum_range_succ,ih]
      simp [b,Nat.add_mod]
      unfold f
      split_ifs <;> omega
  have bsums (q : ℕ) : (∑ j ∈ range (4*q), b j) = 0 ∧
      (∑ j ∈ range (4*q), (j:ℤ)*b j) = -2*q := by
    induction q with
    | zero => simp
    | succ q ih =>
      simp only [Nat.mul_succ,Finset.sum_range_succ,ih.1,ih.2]
      simp [b,Nat.add_mod]
      omega
  let A := toep (n:=N) (Equiv.refl _)
  have dist {n : ℕ} (i j : Fin n) :
      toep (n:=n) (Equiv.refl _) i j = f i j := by
    change (if _ then _ else if _ : _ then _ else _) = _
    simp only [Equiv.refl_apply]
    unfold f
    have hi := i.isLt
    have hj := j.isLt
    have habs := Int.natCast_natAbs ((i.val:ℤ)-j.val)
    by_cases h : 0 ≤ (i.val:ℤ)-j.val
    · rw [abs_of_nonneg h] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
    · rw [abs_of_neg (by omega : (i.val:ℤ)-j.val < 0)] at habs
      split_ifs <;> try omega
      rw [Nat.cast_sub (by omega : 1 ≤ ((i.val:ℤ)-j.val).natAbs), Nat.cast_one, habs]
      ring
  let top : Fin (N+2-1) := ⟨N,by omega⟩
  let pen : Fin (N+2-1) := ⟨N-1,by omega⟩
  let σ := Equiv.swap pen top
  let g (d : ℕ) : ℤ := if d=0 then 1 else if d=N then N+1 else if d=N+1 then N else d
  have coeff (d : ℕ) (hd : d<N+2) :
      (if d=0 then 1 else if h : d-1<N+2-1 then ((σ ⟨d-1,h⟩).val+1 : ℤ) else 0)=g d := by
    dsimp [σ,Equiv.swap_apply_def,Fin.ext_iff,g,pen,top]
    split_ifs <;> try omega
    all_goals try simp only [Fin.mk.injEq] at *
    all_goals try omega
  have val (i j : Fin (N+2)) : toep σ i j = g (if i.val<j.val then j.val-i.val else i.val-j.val) := by
    have habs : ((i.val:ℤ)-j.val).natAbs = (if i.val<j.val then j.val-i.val else i.val-j.val) := by
      have h := Int.natCast_natAbs ((i.val:ℤ)-j.val)
      split_ifs with hij
      · rw [abs_of_neg (by omega)] at h; omega
      · rw [abs_of_nonneg (by omega)] at h; omega
    change (if _ then _ else if h : _ then _ else _) = _
    rw [habs]
    exact coeff _ (by split_ifs <;> have := i.isLt <;> have := j.isLt <;> omega)
  let u (i : ℕ) : ℤ := (N:ℤ)-i+(if i=0 then 1 else 0)
  let v (i : ℕ) : ℤ := (N:ℤ)+1-i-(if i=0 then 1 else 0)+(if i=1 then 1 else 0)
  let B : Matrix (Fin N) (Fin 2) ℤ := Matrix.of fun i j => if j=0 then u i else v i
  let Z : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun _ _ => 1
  let M := toep (n:=N+2) σ
  have blk : M.submatrix finSumFinEquiv finSumFinEquiv=Matrix.fromBlocks A B B.transpose Z := by
    ext (i|i) (j|j)
    · change M (Fin.castAdd 2 i) (Fin.castAdd 2 j) = A i j
      rw [show M = toep σ from rfl,val, show A i j = f i j from dist i j]
      simp only [Fin.val_castAdd]
      dsimp [f,g]
      have := i.isLt; have := j.isLt
      split_ifs <;> omega
    · change M (Fin.castAdd 2 i) (Fin.natAdd N j) = B i j
      rw [show M = toep σ from rfl,val]
      fin_cases j <;> simp [B,g,u,v] <;> have hi := i.isLt <;> split_ifs <;> omega
    · change M (Fin.natAdd N i) (Fin.castAdd 2 j) = B j i
      rw [show M = toep σ from rfl,val]
      fin_cases i <;> simp [B,g,u,v] <;> have hj := j.isLt <;> split_ifs <;> omega
    · change M (Fin.natAdd N i) (Fin.natAdd N j)=1
      rw [show M = toep σ from rfl,val]
      fin_cases i <;> fin_cases j <;> simp [g] <;> split_ifs <;> omega
  let x (j : ℕ) : ℤ := (if j=0 then 1 else 0) - 2*b j
  have muls (w : ℕ → ℤ) : (∑ j ∈ range N, w j*x j) = w 0 - 2*(∑ j ∈ range N,w j*b j) := by
    dsimp [x]
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    · simp [mul_ite, show 0<N by omega]
    · apply Finset.sum_congr rfl; intros; ring
  have scalar (w : ℕ→ℤ) : (fun i : Fin N => w i) ⬝ᵥ (fun i => x i) =
      w 0 - 2*(∑ i ∈ range N, w i*b i) := by
    exact (Fin.sum_univ_eq_sum_range (fun j=>w j*x j) N).trans (muls w)
  have ax : A.mulVec (fun j=>x j) = fun i=>B i 0 := by
    funext i
    change (∑ j : Fin N, A i j*x j) = B i 0
    simp_rw [show ∀ j : Fin N, A i j=f i j from fun j=>dist i j]
    rw [Fin.sum_univ_eq_sum_range (fun j=>f i j*x j),muls]
    have c := conv k i
    rw [if_pos i.isLt] at c
    rw [show (∑ j ∈ range N, f i j*b j) = _ from c]
    simp [f,B,u]
    dsimp [N]
    split_ifs <;> omega
  have hu : (∑ j ∈ range N,u j*b j)=2*k := by
    dsimp [u]
    simp only [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp [show (∑ j ∈ range N,b j)=0 from (bsums k).1,
      show (∑ j ∈ range N,(j:ℤ)*b j)= -2*k from (bsums k).2,ite_mul,
      show 0<N by omega]
    rfl
  have hv : (∑ j ∈ range N,v j*b j)=2*k+1 := by
    dsimp [v]
    simp only [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp [show (∑ j ∈ range N,b j)=0 from (bsums k).1,
      show (∑ j ∈ range N,(j:ℤ)*b j)= -2*k from (bsums k).2,ite_mul,
      show 0<N by omega,show 1<N by omega]
    rfl
  have h0 : (fun i=>B i 0) ⬝ᵥ (fun i=>x i)=1 := by
    change (fun i : Fin N=>u i) ⬝ᵥ (fun i =>x i)=1
    rw [scalar u,hu]
    simp [u,N]; ring
  have h1 : (fun i=>B i 1) ⬝ᵥ (fun i=>x i)= -2 := by
    change (fun i : Fin N=>v i) ⬝ᵥ (fun i =>x i)= -2
    rw [scalar v,hv]
    simp [v,N]; ring
  have symm : A.transpose=A := by
    ext i j
    change toep (Equiv.refl _) j i=toep (Equiv.refl _) i j
    rw [dist,dist]
    dsimp [f]
    split_ifs <;> omega
  refine ⟨σ,?_⟩
  change M.det.natAbs=9
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv M,blk]
  exact bordered A B (fun j=>x j) (identity_unimodular k hk) symm ax h0 h1

/-- An integral right inverse certifies the three-cycle witness without enumerating permutations. -/
private theorem fifteen_unimodular : ∃ σ : Equiv.Perm (Fin (15-1)),
    (toep (n:=15) σ).det.natAbs=1 := by
  let σ : Equiv.Perm (Fin (15-1)) :=
    (Equiv.swap 11 12).trans (Equiv.swap 11 13)
  let N : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of ![
    ![1,-4,-2,10,1,-10,-1,10,1,-10,-1,10,0,-5,1],
    ![-4,16,9,-42,-4,42,4,-42,-4,42,4,-42,0,22,-5],
    ![-2,9,-5,-11,6,11,-6,-11,6,11,-6,-11,8,0,0],
    ![10,-42,-11,95,-1,-94,1,94,-1,-94,1,94,-11,-42,10],
    ![1,-4,6,-1,-4,-1,5,1,-5,-1,5,1,-6,4,-1],
    ![-10,42,11,-94,-1,95,-1,-94,1,94,-1,-94,11,42,-10],
    ![-1,4,-6,1,5,-1,-4,-1,5,1,-5,-1,6,-4,1],
    ![10,-42,-11,94,1,-94,-1,95,-1,-94,1,94,-11,-42,10],
    ![1,-4,6,-1,-5,1,5,-1,-4,-1,5,1,-6,4,-1],
    ![-10,42,11,-94,-1,94,1,-94,-1,95,-1,-94,11,42,-10],
    ![-1,4,-6,1,5,-1,-5,1,5,-1,-4,-1,6,-4,1],
    ![10,-42,-11,94,1,-94,-1,94,1,-94,-1,95,-11,-42,10],
    ![0,0,8,-11,-6,11,6,-11,-6,11,6,-11,-5,9,-2],
    ![-5,22,0,-42,4,42,-4,-42,4,42,-4,-42,9,16,-4],
    ![1,-5,0,10,-1,-10,1,10,-1,-10,1,10,-2,-4,1]]

  have rightInverse : toep (n:=15) σ * N = 1 := by
    decide +kernel
  have unit : IsUnit (toep (n:=15) σ).det :=
    IsUnit.of_mul_eq_one N.det (by rw [← Matrix.det_mul, rightInverse, Matrix.det_one])
  exact ⟨σ, Int.isUnit_iff_natAbs_eq.mp unit⟩

private theorem least_of_unit {n m : ℕ} (hw : ∃ σ : Equiv.Perm (Fin (n-1)),
    (toep (n:=n) σ).det.natAbs=1) (hm : IsLeast {d : ℕ | ∃ σ : Equiv.Perm (Fin (n-1)),
      (toep (n:=n) σ).det ≠ 0 ∧ d = (toep σ).det.natAbs} m) : m=1 := by
  obtain ⟨σ, hσ⟩ := hw
  have nz : (toep (n:=n) σ).det ≠ 0 := by
    intro h
    simp [h] at hσ
  have le := hm.2 (show 1 ∈ _ from ⟨σ, nz, hσ.symm⟩)
  obtain ⟨_, hn, rfl⟩ := hm.1
  have hp := Int.natAbs_pos.mpr hn
  omega


private theorem small_3 : ∃ σ : Equiv.Perm (Fin (3-1)), (toep (n:=3) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (3-1)) := Equiv.refl _
  let N : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![
    ![0,-1,1],
    ![-3,3,-1],
    ![3,-1,0]]
  let B : Matrix (Fin 3) (Fin 3) ℤ :=
    (1:Matrix (Fin 3) (Fin 3) ℤ).updateRow 0 ![3,0,0]
  let U : Matrix (Fin 3) (Fin 3) ℤ :=
    (1:Matrix (Fin 3) (Fin 3) ℤ).updateRow 0 ![1,0,0]
  let D : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.diagonal fun j => if j=0 then 3 else 1
  have f : toep (n:=3) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=3) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem small_5 : ∃ σ : Equiv.Perm (Fin (5-1)), (toep (n:=5) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (5-1)) := Equiv.refl _
  let N : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![
    ![1,-1,1,1,-1],
    ![-3,2,-2,-1,2],
    ![2,-1,1,-1,0],
    ![3,-1,0,2,-2],
    ![-2,1,0,-1,1]]
  let B : Matrix (Fin 5) (Fin 5) ℤ :=
    (1:Matrix (Fin 5) (Fin 5) ℤ).updateRow 0 ![3,0,1,0,-1]
  let U : Matrix (Fin 5) (Fin 5) ℤ :=
    (1:Matrix (Fin 5) (Fin 5) ℤ).updateRow 0 ![1,0,-1,0,1]
  let D : Matrix (Fin 5) (Fin 5) ℤ :=
    Matrix.diagonal fun j => if j=0 then 3 else 1
  have f : toep (n:=5) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=5) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem small_7 : ∃ σ : Equiv.Perm (Fin (7-1)), (toep (n:=7) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (7-1)) := Equiv.refl _
  let N : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of ![
    ![0,-3,1,0,-1,0,1],
    ![-1,7,-1,1,1,-1,-1],
    ![1,-3,0,-2,1,2,-1],
    ![1,-4,-1,1,-1,0,1],
    ![-1,3,1,0,0,-2,1],
    ![-1,4,1,0,-1,1,-1],
    ![1,-3,-1,0,1,0,0]]
  let B : Matrix (Fin 7) (Fin 7) ℤ :=
    (1:Matrix (Fin 7) (Fin 7) ℤ).updateRow 1 ![0,3,0,1,0,-1,0]
  let U : Matrix (Fin 7) (Fin 7) ℤ :=
    (1:Matrix (Fin 7) (Fin 7) ℤ).updateRow 1 ![0,1,0,-1,0,1,0]
  let D : Matrix (Fin 7) (Fin 7) ℤ :=
    Matrix.diagonal fun j => if j=1 then 3 else 1
  have f : toep (n:=7) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=7) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem small_11 : ∃ σ : Equiv.Perm (Fin (11-1)), (toep (n:=11) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (11-1)) := (Equiv.swap 7 8).trans (Equiv.swap 7 9)
  let N : Matrix (Fin 11) (Fin 11) ℤ := Matrix.of ![
    ![-3,4,0,-8,1,8,-1,-8,2,3,-1],
    ![12,-16,1,30,-4,-30,4,30,-8,-10,3],
    ![0,1,-7,7,6,-7,-6,7,6,-8,2],
    ![-24,30,7,-67,-1,68,1,-68,7,30,-8],
    ![3,-4,6,-1,-4,-1,5,1,-6,4,-1],
    ![24,-30,-7,68,-1,-67,-1,68,-7,-30,8],
    ![-3,4,-6,1,5,-1,-4,-1,6,-4,1],
    ![-24,30,7,-68,1,68,-1,-67,7,30,-8],
    ![6,-8,6,7,-6,-7,6,7,-7,1,0],
    ![9,-10,-8,30,4,-30,-4,30,1,-16,4],
    ![-3,3,2,-8,-1,8,1,-8,0,4,-1]]
  let B : Matrix (Fin 11) (Fin 11) ℤ :=
    (1:Matrix (Fin 11) (Fin 11) ℤ).updateRow 0 ![3,0,0,0,0,0,0,0,0,0,0]
  let U : Matrix (Fin 11) (Fin 11) ℤ :=
    (1:Matrix (Fin 11) (Fin 11) ℤ).updateRow 0 ![1,0,0,0,0,0,0,0,0,0,0]
  let D : Matrix (Fin 11) (Fin 11) ℤ :=
    Matrix.diagonal fun j => if j=0 then 3 else 1
  have f : toep (n:=11) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=11) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem small_19 : ∃ σ : Equiv.Perm (Fin (19-1)), (toep (n:=19) σ).det ∣ 3 := by
  let σ : Equiv.Perm (Fin (19-1)) := (Equiv.swap 15 16).trans (Equiv.swap 15 17)
  let N : Matrix (Fin 19) (Fin 19) ℤ := Matrix.of ![
    ![1,-1,-1,4,1,-4,-1,4,1,-4,-1,4,1,-4,-1,4,1,-2,0],
    ![-4,4,5,-18,-4,18,4,-18,-4,18,4,-18,-4,18,4,-18,-4,10,-1],
    ![-4,5,-7,-5,6,5,-6,-5,6,5,-6,-5,6,5,-6,-5,6,-4,2],
    ![12,-14,-1,41,-1,-40,1,40,-1,-40,1,40,-1,-40,1,40,-1,-14,0],
    ![3,-3,7,-1,-4,-1,5,1,-5,-1,5,1,-5,-1,5,1,-5,5,-2],
    ![-12,14,1,-40,-1,41,-1,-40,1,40,-1,-40,1,40,-1,-40,1,14,0],
    ![-3,3,-7,1,5,-1,-4,-1,5,1,-5,-1,5,1,-5,-1,5,-5,2],
    ![12,-14,-1,40,1,-40,-1,41,-1,-40,1,40,-1,-40,1,40,-1,-14,0],
    ![3,-3,7,-1,-5,1,5,-1,-4,-1,5,1,-5,-1,5,1,-5,5,-2],
    ![-12,14,1,-40,-1,40,1,-40,-1,41,-1,-40,1,40,-1,-40,1,14,0],
    ![-3,3,-7,1,5,-1,-5,1,5,-1,-4,-1,5,1,-5,-1,5,-5,2],
    ![12,-14,-1,40,1,-40,-1,40,1,-40,-1,41,-1,-40,1,40,-1,-14,0],
    ![3,-3,7,-1,-5,1,5,-1,-5,1,5,-1,-4,-1,5,1,-5,5,-2],
    ![-12,14,1,-40,-1,40,1,-40,-1,40,1,-40,-1,41,-1,-40,1,14,0],
    ![-3,3,-7,1,5,-1,-5,1,5,-1,-5,1,5,-1,-4,-1,5,-5,2],
    ![12,-14,-1,40,1,-40,-1,40,1,-40,-1,40,1,-40,-1,41,-1,-14,0],
    ![2,-2,8,-5,-6,5,6,-5,-6,5,6,-5,-6,5,6,-5,-5,7,-2],
    ![-7,9,-5,-18,4,18,-4,-18,4,18,-4,-18,4,18,-4,-18,4,3,1],
    ![1,-2,1,4,-1,-4,1,4,-1,-4,1,4,-1,-4,1,4,-1,-1,0]]
  let B : Matrix (Fin 19) (Fin 19) ℤ :=
    (1:Matrix (Fin 19) (Fin 19) ℤ).updateRow 0 ![3,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,-1]
  let U : Matrix (Fin 19) (Fin 19) ℤ :=
    (1:Matrix (Fin 19) (Fin 19) ℤ).updateRow 0 ![1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,1]
  let D : Matrix (Fin 19) (Fin 19) ℤ :=
    Matrix.diagonal fun j => if j=0 then 3 else 1
  have f : toep (n:=19) σ * N = B := by decide +kernel
  have g : U * B = D := by decide +kernel
  have h : D.det=3 := by simp [D, Matrix.det_diagonal, Finset.prod_ite_eq']
  refine ⟨σ, U.det*N.det, ?_⟩
  calc
    (3:ℤ) = (U*(toep (n:=19) σ*N)).det := by rw [f,g,h]
    _ = _ := by rw [Matrix.det_mul,Matrix.det_mul]; ring

private theorem min_of_small {n m : ℕ} (hw : ∃ σ : Equiv.Perm (Fin (n-1)),
    (toep (n:=n) σ).det ∣ 3) (hm : IsLeast {d : ℕ | ∃ σ : Equiv.Perm (Fin (n-1)),
      (toep (n:=n) σ).det ≠ 0 ∧ d = (toep σ).det.natAbs} m) : Odd m := by
  obtain ⟨σ, hσ⟩ := hw
  have nz : (toep (n:=n) σ).det ≠ 0 := by intro hh; simp [hh] at hσ
  have le := hm.2 (show (toep σ).det.natAbs ∈ _ from ⟨σ,nz,rfl⟩)
  have hb := Nat.le_of_dvd (by decide : 0<(3:ℕ)) (Int.natAbs_dvd_natAbs.mpr hσ)
  obtain ⟨τ,hn,rfl⟩ := hm.1
  have hp := Int.natAbs_pos.mpr hn
  by_contra h
  have e := Nat.not_odd_iff_even.mp h
  have he : (2:ℤ) ∣ (toep (n:=n) τ).det :=
    Int.natAbs_dvd_natAbs.mp (show 2 ∣ (toep τ).det.natAbs from even_iff_two_dvd.mp e)
  have hd := Int.natAbs_dvd_natAbs.mpr (four_of_even τ he)
  change 4 ∣ (toep τ).det.natAbs at hd
  omega

private theorem minima_of_candidates
    (h1 : ∀ n : ℕ, 13 ≤ n → Odd n → n ≠ 15 → n ≠ 19 →
  ∀ σ : Equiv.Perm (Fin (n-1)), (toep (n:=n) σ).det ≠ 0 → 4 ∣ (toep σ).det.natAbs →
    (toep σ).det.natAbs < 2*(n/4)+1 →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs)
    (h2 : ∀ n : ℕ, 14 ≤ n → n % 4 = 2 →
  ∀ σ : Equiv.Perm (Fin (n-1)), ((toep (n:=n) σ).det.natAbs=4 ∨ (toep σ).det.natAbs=8) →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs) : type_of% @OMA.S_oeis_a374242.main := by
  intro n hn m hm
  by_cases hv : n % 4 = 0
  · obtain ⟨k, rfl⟩ : 4 ∣ n := Nat.dvd_of_mod_eq_zero hv
    have hk : 0<k := by omega
    have he := least_of_unit ⟨Equiv.refl _, identity_unimodular k hk⟩ hm
    rw [he]
    decide
  by_cases h9 : n=9
  · subst n
    rw [hm.unique OMA.S_oeis_a374242.Finite.nine_min]
    decide
  by_cases h10 : n=10
  · subst n
    rw [hm.unique OMA.S_oeis_a374242.Finite.ten_min]
    decide
  by_cases hf : n=15
  · subst n
    rw [least_of_unit fifteen_unimodular hm]
    decide
  by_cases hs : n=3 ∨ n=5 ∨ n=7 ∨ n=11 ∨ n=19
  · rcases hs with rfl|rfl|rfl|rfl|rfl
    · exact min_of_small small_3 hm
    · exact min_of_small small_5 hm
    · exact min_of_small small_7 hm
    · exact min_of_small small_11 hm
    · exact min_of_small small_19 hm
  obtain ⟨σ, hσ, rfl⟩ := hm.1
  by_contra ho
  have he := Nat.not_odd_iff_even.mp ho
  have evenDet : (2:ℤ) ∣ (toep (n:=n) σ).det :=
    Int.natAbs_dvd_natAbs.mp (show 2 ∣ (toep σ).det.natAbs from even_iff_two_dvd.mp he)
  have d4 := Int.natAbs_dvd_natAbs.mpr (four_of_even σ evenDet)
  change 4 ∣ (toep σ).det.natAbs at d4
  have hc : ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs := by
    by_cases hp : Odd n
    · by_cases hlt : (toep σ).det.natAbs < 2*(n/4)+1
      · obtain ⟨a,ha⟩ := hp
        exact h1 n (by omega) ⟨a,ha⟩ hf (by omega) σ hσ d4 hlt
      · refine ⟨Equiv.refl _, ?_, ?_⟩ <;> rw [OMA.A374242.Natural.identity_odd_formula n hp]
        · exact ⟨n/4, rfl⟩
        · omega
    · obtain ⟨a,ha⟩ := Nat.not_odd_iff_even.mp hp
      obtain ⟨k,hk,rfl⟩ : ∃ k, 0<k ∧ n=4*k+2 := ⟨n/4,by omega,by omega⟩
      by_cases hlt : (toep σ).det.natAbs<9
      · have pos := Int.natAbs_pos.mpr hσ
        have hlen : 14 ≤ 4*k+2 := by
          by_contra h
          obtain rfl : k=1 := by omega
          have low := OMA.S_oeis_a374242.Finite.six_lower σ hσ
          omega
        exact h2 _ hlen (by omega) σ (by omega)
      · obtain ⟨τ,hτ⟩ := sw_bound k hk
        refine ⟨τ, ?_, ?_⟩ <;> rw [hτ]
        · decide
        · omega
  obtain ⟨τ,hodd,hlt⟩ := hc
  have hnz : (toep (n:=n) τ).det ≠ 0 := by
    intro hh
    simp [hh] at hodd
  have := hm.2 (show (toep τ).det.natAbs ∈ _ from ⟨τ, hnz, rfl⟩)
  omega


/-- The remaining odd dimensions start at 17, with dimension 19 and the entire
congruence class 11 modulo 24 already settled. -/
def H1 : Prop := ∀ n : ℕ, 17 ≤ n → Odd n → n ≠ 19 → n % 24 ≠ 11 →
  ∀ σ : Equiv.Perm (Fin (n-1)), (toep (n:=n) σ).det ≠ 0 → 4 ∣ (toep σ).det.natAbs →
    (toep σ).det.natAbs < 2*(n/4)+1 →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs

/-- In the remaining dimensions congruent to two modulo four, the only competing
even absolute determinants are four and eight. -/
def H2 : Prop := ∀ n : ℕ, 14 ≤ n → n % 4 = 2 →
  ∀ σ : Equiv.Perm (Fin (n-1)), ((toep (n:=n) σ).det.natAbs=4 ∨ (toep σ).det.natAbs=8) →
    ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
      (toep τ).det.natAbs < (toep σ).det.natAbs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374242.main := by
  intro h1 h2
  apply minima_of_candidates ?_ h2
  intro n hn ho h15 h19 σ hnz hfour hsmall
  have improve (hunit : ∃ τ : Equiv.Perm (Fin (n-1)), (toep (n:=n) τ).det.natAbs=1) :
      ∃ τ : Equiv.Perm (Fin (n-1)), Odd (toep (n:=n) τ).det.natAbs ∧
        (toep τ).det.natAbs < (toep σ).det.natAbs := by
    obtain ⟨τ,hτ⟩ := hunit
    have pos := Int.natAbs_pos.mpr hnz
    refine ⟨τ, ?_, ?_⟩ <;> rw [hτ]
    · decide
    · omega
  by_cases h13 : n=13
  · subst n
    exact improve OMA.S_oeis_a374242.Finite.unit13
  by_cases hclass : n%24=11
  · obtain ⟨r,hr⟩ : ∃ r, n=24*r+11 := ⟨n/24, by omega⟩
    subst n
    exact improve (OMA.S_oeis_a374242.Wider.rotated_class_unit r)
  have bound : 17≤n := by obtain ⟨t,ht⟩ := ho; omega
  exact h1 n bound ho h19 hclass σ hnz hfour hsmall

end OMA.R_oeis_a374242_R1
