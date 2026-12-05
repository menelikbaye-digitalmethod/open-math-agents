import OMAStatements.S_mo_90524

namespace OMA.S_mo_90524
open Matrix Finset
noncomputable section

private def B (n : ℕ) : Matrix (Fin n) (Fin (n+1)) ℝ := fun i j =>
  (if j=i.castSucc then 2 else 0) - (if j=i.succ then 1 else 0)
private def A (n : ℕ) := (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)+(B n)ᵀ*B n

private theorem energy_nn {d} (x : V d) : 0≤energy x := sum_nonneg (fun i _ => sq_nonneg (x i))
private theorem energy_ne {d} (x : V d) (h : x≠0) : 0<energy x := by
  by_contra! hn
  have e := (sum_eq_zero_iff_of_nonneg (fun i (_:i∈univ) => sq_nonneg (x i))).mp (le_antisymm hn (energy_nn x))
  exact h (funext fun i => by simpa using e i (mem_univ i))

private theorem selfdot {d} (x : V d) : x ⬝ᵥ x=energy x := by simp [energy,dotProduct,sq]
private theorem actionB {n} (x : V (n+1)) (i : Fin n) :
    (B n *ᵥ x) i=2*x i.castSucc-x i.succ := by
  simp [B,Matrix.mulVec,dotProduct,sub_mul,ite_mul,sum_sub_distrib]

private theorem act {n} (x : V (n+1)) : A n *ᵥ x=x+(B n)ᵀ *ᵥ (B n *ᵥ x) := by
  rw [A,add_mulVec,one_mulVec,mulVec_mulVec]

private theorem form {n} (x : V (n+1)) : quad (A n) x=energy x+energy (B n *ᵥ x) := by
  rw [quad,act,dotProduct_add,selfdot,dotProduct_mulVec,vecMul_transpose,selfdot]

private theorem left {n} (x : V (n+1)) :
    energy x = (∑ i : Fin n,(x i.castSucc)^2)+(x (Fin.last n))^2 := Fin.sum_univ_castSucc _
private theorem right {n} (x : V (n+1)) :
    energy x = (x 0)^2+(∑ i : Fin n,(x i.succ)^2) := Fin.sum_univ_succ _

private theorem upper {n} (x : V (n+1)) : energy (B n *ᵥ x) ≤ 9*energy x := by
  have e := sum_le_sum (s:=univ) (fun (i : Fin n) _ =>
    show ((B n *ᵥ x) i)^2 ≤ 6*(x i.castSucc)^2+3*(x i.succ)^2 by
      rw [actionB]; nlinarith [sq_nonneg (x i.castSucc+x i.succ)])
  rw [sum_add_distrib,← mul_sum,← mul_sum] at e
  change (∑ i,((B n *ᵥ x) i)^2) ≤ _
  linarith only [e,left x,right x,sq_nonneg (x (Fin.last n)),sq_nonneg (x 0)]

private theorem early {n} (x : V (n+1)) (hx : x (Fin.last n)=0) :
    2*energy x ≤ quad (A n) x := by
  have e := sum_le_sum (s:=univ) (fun (i : Fin n) _ =>
    show 2*(x i.castSucc)^2-(x i.succ)^2 ≤ ((B n *ᵥ x) i)^2 by
      rw [actionB]; nlinarith [sq_nonneg (x i.castSucc-x i.succ)])
  rw [sum_sub_distrib,← mul_sum] at e
  have l := left x
  rw [hx,zero_pow (by decide : 2≠0),add_zero] at l
  change _ ≤ energy (B n *ᵥ x) at e
  rw [form]
  linarith only [e,l,right x,sq_nonneg (x 0)]

private theorem kernelB {n} (x : V (n+1)) :
    B n *ᵥ x=0 ↔ ∃ t : ℝ,x=t • ground n := by
  constructor
  · intro h
    refine ⟨x 0,funext fun i => ?_⟩
    induction i using Fin.induction with
    | zero => simp [ground]
    | succ i ih =>
      have hh := congrFun h i
      rw [actionB] at hh
      change 2*x i.castSucc-x i.succ=0 at hh
      change x i.castSucc=x 0*(2:ℝ)^i.val at ih
      change x i.succ=x 0*(2:ℝ)^(i.val+1)
      rw [pow_succ]; linarith
  · rintro ⟨t,rfl⟩
    funext i
    simp [actionB,ground,pow_succ]
    ring

private theorem eigenOne {n} (x : V (n+1)) :
    A n *ᵥ x=x ↔ ∃ t : ℝ,x=t • ground n := by
  rw [← kernelB]
  constructor
  · intro h
    have f := form x
    rw [quad,h,selfdot] at f
    by_contra ne
    linarith only [f,energy_ne _ ne]
  · intro h
    simp [act,h]

private theorem transpose_action {n} (y : V n) (j : Fin (n+1)) :
    ((B n)ᵀ *ᵥ y) j=2*(Fin.lastCases (0:ℝ) y j)-(Fin.cons (α:=fun _ => ℝ) 0 y j) := by
  let r : V (n+1) := Fin.lastCases (0:ℝ) y
  let l : V (n+1) := Fin.cons (α:=fun _ => ℝ) (0:ℝ) y
  change (∑ i,B n i j*y i)=_
  simp only [B,sub_mul,ite_mul,zero_mul,one_mul,sum_sub_distrib]
  have a : (∑ i : Fin n,if j=i.castSucc then 2*y i else 0)=2*r j := by
    induction j using Fin.lastCases with
    | last => simp [r,fun i : Fin n => (Fin.castSucc_lt_last i).ne']
    | cast i => simp [r]
  have b : (∑ i : Fin n,if j=i.succ then y i else 0)=l j := by
    induction j using Fin.cases with
    | zero => simp [l,fun i : Fin n => Ne.symm (Fin.succ_ne_zero i)]
    | succ i => simp [l]
  rw [a,b]

private theorem transpose_lower {n} (y : V n) : energy y ≤ energy ((B n)ᵀ *ᵥ y) := by
  let r : V (n+1) := Fin.lastCases (0:ℝ) y
  let l : V (n+1) := Fin.cons (α:=fun _ => ℝ) (0:ℝ) y
  have a : energy r=energy y := by rw [left]; simp [r,energy]
  have b : energy l=energy y := by rw [right]; simp [l,energy]
  have e := sum_le_sum (s:=univ) (fun (i : Fin (n+1)) _ =>
    show 2*(r i)^2-(l i)^2 ≤ (((B n)ᵀ *ᵥ y) i)^2 by
      rw [transpose_action]; change _ ≤ (2*r i-l i)^2
      nlinarith [sq_nonneg (r i-l i)])
  rw [sum_sub_distrib,← mul_sum] at e
  change 2*energy r-energy l≤energy ((B n)ᵀ *ᵥ y) at e
  linarith

private theorem gap {n} (μ : ℝ) (x : V (n+1)) (hx : x≠0) (h : A n *ᵥ x=μ • x) :
    μ=1 ∨ 2≤μ := by
  by_cases z : B n *ᵥ x=0
  · left
    simp [act,z] at h
    have e := congrArg (fun u => x ⬝ᵥ u) h
    change x ⬝ᵥ x=x ⬝ᵥ (μ • x) at e
    rw [dotProduct_smul,selfdot] at e
    change energy x=μ*energy x at e
    exact (mul_right_cancel₀ (energy_ne x hx).ne' (by simpa using e.symm : μ*energy x=1*energy x))
  · right
    let y := B n *ᵥ x
    have e := congrArg (fun u => y ⬝ᵥ (B n *ᵥ u)) h
    change y ⬝ᵥ (B n *ᵥ (A n *ᵥ x))= y ⬝ᵥ (B n *ᵥ (μ • x)) at e
    rw [act,mulVec_add,dotProduct_add,mulVec_smul,dotProduct_smul] at e
    change y ⬝ᵥ y+y ⬝ᵥ (B n *ᵥ ((B n)ᵀ *ᵥ y))= μ*(y ⬝ᵥ y) at e
    rw [← dotProduct_transpose_mulVec (B n) ((B n)ᵀ *ᵥ y) y,selfdot,selfdot] at e
    nlinarith only [e,transpose_lower y,energy_ne y z]

private theorem pd (n) : (A n).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,?_⟩
  · change (A n)ᴴ=A n
    simp [A,Matrix.conjTranspose_eq_transpose_of_trivial]
  · intro x hx
    change 0<star x ⬝ᵥ ((A n) *ᵥ x)
    rw [star_trivial]
    change 0<quad (A n) x
    rw [form]
    linarith only [energy_ne x hx,energy_nn (B n *ᵥ x)]

private theorem incidence {n} (i : Fin n) (j : Fin (n+1)) (h : B n i j≠0) :
    j.val=i.val ∨ j.val=i.val+1 := by
  contrapose! h
  simp [B,show j≠i.castSucc from fun e => h.1 (congrArg Fin.val e),
    show j≠i.succ from fun e => h.2 (congrArg Fin.val e)]

private theorem band {n} (i j : Fin (n+1)) (far : i.val+1 < j.val ∨ j.val+1 < i.val) :
    A n i j=0 := by
  have ne : i≠j := by rintro rfl; omega
  simp only [A,Matrix.add_apply,Matrix.one_apply,if_neg ne,zero_add,Matrix.mul_apply,transpose_apply]
  apply sum_eq_zero
  intro s _
  by_contra bad
  obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp bad
  have := incidence s i hi
  have := incidence s j hj
  omega

private theorem subdiag {n} (i : Fin n) : A n i.succ i.castSucc = -2 := by
  have ne : i.succ≠i.castSucc := fun e => by have := congrArg Fin.val e; simp at this
  simp only [A,Matrix.add_apply,Matrix.one_apply,if_neg ne,zero_add,Matrix.mul_apply,transpose_apply]
  rw [sum_eq_single i]
  · simp [B,ne,Ne.symm ne]
  · intro j _ nd
    by_contra bad
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp bad
    have a := incidence j i.succ h1
    have b := incidence j i.castSucc h2
    apply nd
    apply Fin.ext
    simp only [Fin.val_succ,Fin.val_castSucc] at a b
    omega
  · simp

private def flag (d k : ℕ) : Submodule ℝ (V d) where
  carrier := {x | ∀ i : Fin d,k ≤ i.val → x i=0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by simp [hx i hi,hy i hi]
  smul_mem' := fun t x hx i hi => by simp [hx i hi]

private theorem iter_support (n k : ℕ) : iter (A n) (start n) k ∈ flag (n+1) (k+1) := by
  induction k with
  | zero =>
    intro i hi
    have ne : i≠0 := by rintro rfl; simp at hi
    simp [iter,start,Pi.single_eq_of_ne ne]
  | succ k ih =>
    intro i hi
    change ∑ j,A n i j*iter (A n) (start n) k j=0
    apply sum_eq_zero
    intro j _
    by_cases big : k+1≤j.val
    · rw [ih j big,mul_zero]
    · rw [band i j (by omega),zero_mul]

private theorem lead {n} (i : Fin (n+1)) :
    iter (A n) (start n) i.val i=(-2:ℝ)^i.val := by
  induction i using Fin.induction with
  | zero => simp [iter,start]
  | succ i ih =>
    change (∑ j,A n i.succ j*iter (A n) (start n) i.val j)=(-2:ℝ)^(i.val+1)
    rw [sum_eq_single i.castSucc]
    · simp only [Fin.val_castSucc] at ih; rw [subdiag,ih,pow_succ]; ring
    · intro j _ ne
      have nd : j.val≠i.val := by intro e; exact ne (Fin.ext e)
      by_cases h : i.val+1≤j.val
      · rw [iter_support n i.val j h,mul_zero]
      · rw [band i.succ j (by simp only [Fin.val_succ]; omega),zero_mul]
    · simp

private theorem krylov_le (n k : ℕ) : krylov (A n) (start n) k ≤ flag (n+1) k := by
  apply Submodule.span_le.mpr
  rintro x ⟨i,rfl⟩ j hj
  exact iter_support n i.val j (by omega)

private theorem growth (n k : ℕ) :
    krylov (A n) (start n) k ≤ krylov (A n) (start n) (k+1) := by
  apply Submodule.span_mono
  rintro x ⟨i,rfl⟩
  exact ⟨i.castSucc,rfl⟩

private theorem krylov_ge (n k : ℕ) (hk : k≤n+1) :
    flag (n+1) k ≤ krylov (A n) (start n) k := by
  induction k with
  | zero =>
    intro x hx
    have eq : x=0 := funext fun i => hx i (Nat.zero_le _)
    rw [eq]; exact Submodule.zero_mem _
  | succ k ih =>
    intro x hx
    let i : Fin (n+1) := ⟨k,by omega⟩
    let z := iter (A n) (start n) k
    let c := x i/z i
    have nz : z i≠0 := by
      change iter (A n) (start n) i.val i≠0
      rw [lead]; norm_num
    have hy : x-c • z ∈ flag (n+1) k := by
      intro j hj
      by_cases e : j.val=k
      · have eq : j=i := Fin.ext e
        subst j
        change x i-(x i/z i)*z i=0
        field_simp
        ring
      · have h : k+1≤j.val := by omega
        change x j-c*z j=0
        rw [hx j h,show z j=0 from iter_support n k j h]
        ring
    have zmem : z ∈ krylov (A n) (start n) (k+1) := Submodule.subset_span ⟨Fin.last k,rfl⟩
    have ymem := growth n k (ih (by omega) hy)
    simpa using (krylov (A n) (start n) (k+1)).add_mem ymem ((krylov (A n) (start n) (k+1)).smul_mem c zmem)

private theorem overlap {n} (w : V (n+1)) (hw : w (Fin.last n)=0) :
    4*(w ⬝ᵥ ground n)^2 ≤ energy w*energy (ground n) := by
  let u := ground n
  have shift (i : Fin n) : (u i.succ)^2=4*(u i.castSucc)^2 := by
    simp [u,ground,pow_succ]; ring
  have s : 4*(∑ i : Fin n,(u i.castSucc)^2) ≤ energy u := by
    rw [right u]
    simp_rw [shift]
    rw [← mul_sum]
    linarith only [sq_nonneg (u 0)]
  have d : w ⬝ᵥ ground n=∑ i : Fin n,w i.castSucc*u i.castSucc := by
    rw [dotProduct,Fin.sum_univ_castSucc]; simp [hw,u]
  have ew := left w
  simp [hw] at ew
  rw [d,ew]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i : Fin n => w i.castSucc) (fun i : Fin n => u i.castSucc)
  have scaled := mul_le_mul_of_nonneg_left s (sum_nonneg (fun (i : Fin n) (_:i∈univ) => sq_nonneg (w i.castSucc)))
  change _ ≤ _*energy u
  linarith only [cs,scaled]

end
end OMA.S_mo_90524

open OMA.S_mo_90524 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_90524.main := by
  intro n
  refine ⟨A n,pd n,?_,eigenOne,gap,?_,?_⟩
  · intro x; rw [form]
    constructor <;> linarith only [energy_nn (B n *ᵥ x),upper x]
  · apply top_unique
    intro x _
    apply krylov_ge n (n+1) le_rfl
    intro i hi
    exact False.elim (Nat.not_le_of_lt i.isLt hi)
  · intro k hk w wm
    have z := krylov_le n k wm (Fin.last n) hk
    exact ⟨early w z,overlap w z⟩
