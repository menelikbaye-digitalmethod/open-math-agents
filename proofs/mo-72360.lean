import OMAStatements.S_mo_72360
import Mathlib
open Matrix OMA.S_mo_72360
private theorem scalarR {i : Type} (v : Matrix i (Fin 1) ℝ) (s : Matrix (Fin 1) (Fin 1) ℝ) : v*s = s 0 0 • v := by ext x j; fin_cases j <;> simp [Matrix.mul_apply] <;> ring
theorem OMA.solution : type_of% @OMA.S_mo_72360.main := by
 intro m n _ _ B a C r h
 obtain ⟨h1,h2,h3,h4⟩ := h
 let S := B*C+a*r
 let p := C*a
 have hs : S.transpose=S := by simpa [S,fromCols_mul_fromRows] using h3
 rw [fromCols_mul_fromRows,mul_fromCols] at h1
 have sb : S*B=B := congrArg (fun M => M.submatrix id Sum.inl) h1
 have sa : S*a=a := congrArg (fun M => M.submatrix id Sum.inr) h1
 rw [Matrix.mul_assoc,fromCols_mul_fromRows,fromRows_mul] at h2
 have cs : C*S=C := congrArg (fun M => M.submatrix Sum.inl id) h2
 have rs : r*S=r := congrArg (fun M => M.submatrix Sum.inr id) h2
 rw [fromRows_mul,mul_fromCols,mul_fromCols] at h4
 have cb : (C*B).transpose=C*B := congrArg (fun M => M.submatrix Sum.inl Sum.inl) h4
 have rb : r*B=p.transpose := (congrArg (fun M => M.submatrix Sum.inr Sum.inl) h4).symm
 let t := (r*a) 0 0
 have bp : B*p=(1-t) • a := by
  change B*(C*a)=_
  change (B*C+a*r)*a=a at sa
  rw [Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,scalarR] at sa
  rw [sub_smul,one_smul]; exact eq_sub_of_add_eq sa
 dsimp only
 split_ifs with ht
 · change t=1 at ht
   rw [ht,sub_self,zero_smul] at bp
   have hz : p.transpose*p=0 := by rw [←rb,Matrix.mul_assoc,bp,Matrix.mul_zero]
   have hp : p=0 := by
    have hh := congrFun (congrFun hz 0) 0
    change ∑ j, p j 0 * p j 0 = 0 at hh
    ext i j; fin_cases j; exact (Finset.sum_mul_self_eq_zero_iff _ _).mp hh i (Finset.mem_univ _)
   rw [hp,Matrix.transpose_zero] at rb
   have tc : C*B*C=C := by
    change C*(B*C+a*r)=C at cs
    rwa [Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc C a,show C*a=0 from hp,Matrix.zero_mul,add_zero] at cs
   have sr : S*r.transpose=r.transpose := by simpa [Matrix.transpose_mul,hs] using congrArg Matrix.transpose rs
   let s := (r*r.transpose) 0 0
   have sn : s≠0 := by
    intro hh
    change ∑ j, r 0 j * r 0 j = 0 at hh
    have hr : r=0 := by ext i j; fin_cases i; exact (Finset.sum_mul_self_eq_zero_iff _ _).mp hh j (Finset.mem_univ _)
    simp [t,hr] at ht
   let X := C-s⁻¹ • (C*r.transpose*r)
   have xb : X*B=C*B := by simp [X,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,rb]
   have bx : B*X=S-s⁻¹ • (r.transpose*r) := by
    have eq : B*C=S-a*r := by simp [S]
    have ar : a*(r*r.transpose)=s • a := scalarR _ _
    rw [show X=_ from rfl,Matrix.mul_sub,Matrix.mul_smul,←Matrix.mul_assoc B,←Matrix.mul_assoc B,eq,Matrix.sub_mul,Matrix.mul_assoc a r,ar,sr,Matrix.sub_mul,Matrix.smul_mul,smul_sub,smul_smul,inv_mul_cancel₀ sn,one_smul]; abel
   change Penrose B X
   refine ⟨?_,?_,?_,?_⟩
   · rw [bx,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc,rb,Matrix.mul_zero,smul_zero,sub_zero,sb]
   · rw [xb]; simp only [X,Matrix.mul_sub,Matrix.mul_smul,←Matrix.mul_assoc,tc]
   · rw [bx,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_transpose,hs]
   · rwa [xb]
 · change t≠1 at ht
   have hn : 1-t≠0 := sub_ne_zero.mpr (Ne.symm ht)
   let X := C+(1-t)⁻¹ • (p*r)
   have bx : B*X=S := by simp [X,S,Matrix.mul_add,Matrix.mul_smul,←Matrix.mul_assoc,bp,Matrix.smul_mul,smul_smul,hn]
   have xb : X*B=C*B+(1-t)⁻¹ • (p*p.transpose) := by simp [X,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,rb]
   change Penrose B X
   refine ⟨by rwa [bx],?_,?_,?_⟩
   · rw [Matrix.mul_assoc,bx]; simp [X,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,cs,rs]
   · rwa [bx]
   · rw [xb,Matrix.transpose_add,Matrix.transpose_smul,cb,Matrix.transpose_mul,Matrix.transpose_transpose]
