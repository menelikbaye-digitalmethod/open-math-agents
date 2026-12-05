import OMAStatements.S_oeis_a232441
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! # Sine eigenvectors of the finite path

The missing left and right neighbours are supplied by the two zero
boundary values of the sine function at integer multiples of π.
-/

namespace Conjectures.PathCosines
open SimpleGraph Matrix Finset Real
noncomputable section
open scoped Matrix

instance pathAdjDecidable (d : ℕ) : DecidableRel (pathGraph d).Adj := fun i j =>
  decidable_of_iff _ pathGraph_adj.symm

def upper (R : Type*) [Zero R] [One R] (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  fun i j => if i.val+1=j.val then 1 else 0

theorem adj_split (R : Type*) [Semiring R] (d : ℕ) :
    (pathGraph d).adjMatrix R=upper R d+(upper R d)ᵀ := by
  classical
  ext i j
  simp only [adjMatrix_apply,pathGraph_adj,Matrix.add_apply,transpose_apply,upper]
  split_ifs <;> simp_all <;> omega

def theta {d : ℕ} (j : Fin d) := ((j.val:ℝ)+1)*π/(d+1)
def eigenval {d : ℕ} (j : Fin d) := 2*cos (theta j)
def vec {d : ℕ} (j : Fin d) (i : Fin d) := sin (((i.val:ℝ)+1)*theta j)

theorem theta_bounds {d : ℕ} (j : Fin d) : 0<theta j ∧ theta j<π := by
  have H : (j.val:ℝ)<d := by exact_mod_cast j.isLt
  unfold theta
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_pos (sub_pos.mpr H) Real.pi_pos]

theorem eigenval_inj (d : ℕ) : Function.Injective (@eigenval d) := by
  intro i j eq
  have eq':=Real.strictAntiOn_cos.injOn (show theta i ∈ Set.Icc 0 π from
    ⟨(theta_bounds i).1.le,(theta_bounds i).2.le⟩)
    (show theta j ∈ Set.Icc 0 π from ⟨(theta_bounds j).1.le,(theta_bounds j).2.le⟩)
    (show cos (theta i)=cos (theta j) by unfold eigenval at eq; linarith)
  unfold theta at eq'
  apply Fin.ext
  have h : (i.val:ℝ)+1=(j.val:ℝ)+1 :=
    mul_right_cancel₀ Real.pi_ne_zero ((div_left_inj' (by positivity : (d:ℝ)+1≠0)).mp eq')
  exact_mod_cast add_right_cancel h

theorem sin_right {d : ℕ} (j : Fin d) : sin (((d:ℝ)+1)*theta j)=0 := by
  rw [theta,show ((d:ℝ)+1)*(((j.val:ℝ)+1)*π/(d+1))=(j.val+1:ℕ)*π by
    push_cast; field_simp,Real.sin_nat_mul_pi]

theorem neighbour_right {d : ℕ} (j i : Fin d) :
    (upper ℝ d *ᵥ vec j) i=sin (((i.val:ℝ)+2)*theta j) := by
  classical
  change ∑ k,upper ℝ d i k*vec j k=_
  by_cases h : i.val+1<d
  · let t : Fin d:=⟨i.val+1,h⟩
    rw [sum_eq_single t]
    · simp [upper,t,vec]; congr 2; ring
    · intro k _ ne
      rw [upper,if_neg (fun e => ne (Fin.ext e.symm)),zero_mul]
    · simp
  · have allz : ∀ k : Fin d,upper ℝ d i k=0 := fun k => if_neg (by omega)
    simp only [allz,zero_mul,sum_const_zero]
    have hi : (i.val:ℝ)+2=(d:ℝ)+1 := by exact_mod_cast (show i.val+2=d+1 by omega)
    rw [hi,sin_right]

theorem neighbour_left {d : ℕ} (j i : Fin d) :
    ((upper ℝ d)ᵀ *ᵥ vec j) i=sin ((i.val:ℝ)*theta j) := by
  classical
  change ∑ k,upper ℝ d k i*vec j k=_
  by_cases h : 0 < i.val
  · let t : Fin d:=⟨i.val-1,by omega⟩
    have ht : t.val+1=i.val := by dsimp [t]; omega
    rw [sum_eq_single t]
    · rw [upper,if_pos ht,one_mul,vec]
      congr 2; exact_mod_cast ht
    · intro k _ ne
      rw [upper,if_neg (fun e => ne (Fin.ext (by dsimp [t]; omega))),zero_mul]
    · simp
  · have allz : ∀ k : Fin d,upper ℝ d k i=0 := fun k => if_neg (by omega)
    simp [allz,show i.val=0 by omega]

theorem eigen_eq {d : ℕ} (j : Fin d) :
    (pathGraph d).adjMatrix ℝ *ᵥ vec j=eigenval j • vec j := by
  rw [adj_split,Matrix.add_mulVec]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neighbour_right,neighbour_left,vec,eigenval]
  rw [show ((i.val:ℝ)+2)*theta j=((i.val:ℝ)+1)*theta j+theta j by ring,
    show (i.val:ℝ)*theta j=((i.val:ℝ)+1)*theta j-theta j by ring,Real.sin_add,Real.sin_sub]
  ring

theorem eigen_independent (d : ℕ) : LinearIndependent ℝ (@vec d) := by
  apply Module.End.eigenvectors_linearIndependent' ((pathGraph d).adjMatrix ℝ).mulVecLin _ (eigenval_inj d)
  intro j
  refine ⟨Module.End.mem_eigenspace_iff.mpr (eigen_eq j),?_⟩
  intro eq
  let i : Fin d:=⟨0,by have h:=j.isLt; omega⟩
  have h:=congrFun eq i
  have nz:=(Real.sin_pos_of_pos_of_lt_pi (theta_bounds j).1 (theta_bounds j).2).ne'
  exact nz (by simpa [vec,i] using h)

end
end Conjectures.PathCosines

/-! # Trace of a path power and the parity of closed-walk counts -/

namespace Conjectures.PathCosines
open SimpleGraph Matrix Finset Real
open scoped Matrix
noncomputable section

def closedWalks (d s : ℕ) := ∑ i : Fin d,
  Nat.card {w : (pathGraph d).Walk i i // w.length=s}

theorem trace_walks (R : Type*) [Semiring R] (d s : ℕ) :
    ((pathGraph d).adjMatrix R ^ s).trace = (closedWalks d s:R) := by
  classical
  simp only [closedWalks,Nat.cast_sum,Matrix.trace,Matrix.diag_apply,adjMatrix_pow_apply_eq_card_walk,
    Nat.card_eq_fintype_card]
  rfl

def waves (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := fun i j => vec j i

theorem spectral_trace (d s : ℕ) :
    (closedWalks d s:ℝ)=∑ j : Fin d,eigenval j^s := by
  classical
  let A:=(pathGraph d).adjMatrix ℝ
  let V:=waves d
  let D:=diagonal (@eigenval d)
  have unit : IsUnit V := Matrix.linearIndependent_cols_iff_isUnit.mp (eigen_independent d)
  have diag : A*V=V*D := by
    ext i j
    have e:=congrFun (eigen_eq j) i
    change (∑ k,A i k*V k j)=_ at e
    change (∑ k,A i k*V k j)=(V*diagonal (@eigenval d)) i j
    rw [Matrix.mul_diagonal]
    exact e.trans (mul_comm ..)
  have powers : A^s*V=V*D^s := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ,Matrix.mul_assoc,diag,← Matrix.mul_assoc,ih,Matrix.mul_assoc,← pow_succ]
  have sim : A^s=V*D^s*V⁻¹ := by
    rw [← powers,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (V.isUnit_iff_isUnit_det.mp unit),mul_one]
  rw [← trace_walks ℝ]
  change (A^s).trace=_
  rw [sim,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (V.isUnit_iff_isUnit_det.mp unit),one_mul]
  simp [D,Matrix.diagonal_pow,Matrix.trace]

theorem walks_even (d s : ℕ) : 2∣closedWalks d (s+1) := by
  classical
  let A:=(pathGraph d).adjMatrix ℕ
  let U:=upper ℕ d
  have sym : Aᵀ=A := by dsimp [A]; exact SimpleGraph.isSymm_adjMatrix _
  have e : (A^s*Uᵀ).trace=(A^s*U).trace := calc
    _ = ((A^s*Uᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = (U*A^s).trace := by rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_pow,sym]
    _ = _ := Matrix.trace_mul_comm ..
  refine ⟨(A^s*U).trace,?_⟩
  rw [← show ((pathGraph d).adjMatrix ℕ^(s+1)).trace=closedWalks d (s+1) by simpa using trace_walks ℕ d (s+1)]
  change (A^(s+1)).trace=_
  rw [pow_succ,show A^s*A=A^s*(U+Uᵀ) by rw [← show A=U+Uᵀ from adj_split ℕ d]]
  rw [Matrix.mul_add,Matrix.trace_add,e,two_mul]

end
end Conjectures.PathCosines

/-! # Jeffery's half-trace formula

The path on n−1 vertices has eigenvalues 2 cos(jπ/n), 1 ≤ j < n.
They occur in opposite pairs, with a zero central eigenvalue when n
is even. At walk length zero that central term contributes one before
integer division.
-/

namespace Conjectures.PathCosines
open Finset Real
noncomputable section

def waveTerm (d k i : ℕ) : ℝ := (2*cos (((i:ℝ)+1)*π/(d+1)))^(2*k)

theorem full_sum (d k : ℕ) : (closedWalks d (2*k):ℝ)=∑ i∈range d,waveTerm d k i := by
  rw [spectral_trace,← Fin.sum_univ_eq_sum_range]
  rfl

theorem reflect_wave {d i : ℕ} (h : i<d) (k : ℕ) :
    waveTerm d k (d-1-i)=waveTerm d k i := by
  unfold waveTerm
  have th : (((d-1-i:ℕ):ℝ)+1)*π/(d+1)=π-((i:ℝ)+1)*π/(d+1) := by
    have hd : 1≤d := by omega
    have hi : i≤d-1 := by omega
    rw [Nat.cast_sub hi,Nat.cast_sub hd,Nat.cast_one]
    field_simp; ring
  rw [th,Real.cos_pi_sub]
  rw [show 2*(-cos (((i:ℝ)+1)*π/(d+1)))= -(2*cos (((i:ℝ)+1)*π/(d+1))) by ring,
    Even.neg_pow (even_two_mul k)]

theorem centre_wave (h k : ℕ) (hk : 0<k) : waveTerm (2*h+1) k h=0 := by
  unfold waveTerm
  have th : ((h:ℝ)+1)*π/(((2*h+1:ℕ):ℝ)+1)=π/2 := by
    push_cast; field_simp;ring
  rw [th,Real.cos_pi_div_two,mul_zero,zero_pow (by omega)]

theorem paired_sum (d k : ℕ) (hk : 0<k) :
    (closedWalks d (2*k):ℝ)=2*∑ i∈range (d/2),waveTerm d k i := by
  rw [full_sum]
  let h:=d/2
  let f:=waveTerm d k
  have reflect (off : ℕ) (e : off+h=d) :
      (∑ i∈range h,f (off+i))=∑ i∈range h,f i := by
    rw [← sum_range_reflect f h]
    apply sum_congr rfl
    intro i hi
    have hlt:=mem_range.mp hi
    have q:=reflect_wave (d:=d) (i:=off+i) (by omega) k
    have eq : d-1-(off+i)=h-1-i := by omega
    exact (eq ▸ q).symm
  change (∑ i∈range d,f i)=2*∑ i∈range h,f i
  have hs : d=2*h ∨ d=2*h+1 := by dsimp [h]; omega
  rcases hs with he|ho
  · nth_rw 1 [show d=h+h by omega]
    rw [sum_range_add,reflect h (by omega),two_mul]
  · nth_rw 1 [show d=(h+1)+h by omega]
    rw [sum_range_add,reflect (h+1) (by omega),sum_range_succ]
    have z : f h=0 := by dsimp [f]; nth_rw 1 [ho]; exact centre_wave h k hk
    rw [z,add_zero,two_mul]

def halfCosines (n k : ℕ) : ℝ := 2^(2*k)*
  ∑ i∈range (n-n/2-1),(cos (((i:ℝ)+1)*π/n))^(2*k)

theorem jeffery (n k : ℕ) (hn : 3≤n) :
    halfCosines n k=((closedWalks (n-1) (2*k)/2:ℕ):ℝ) := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simp only [Nat.succ_sub_one]
  have len : d+1-(d+1)/2-1=d/2 := by omega
  unfold halfCosines
  rw [len,mul_sum]
  have H : (∑ i∈range (d/2),2^(2*k)*(cos (((i:ℝ)+1)*π/(d+1:ℕ)))^(2*k))=
      ∑ i∈range (d/2),waveTerm d k i := by
    apply sum_congr rfl; intro i _; simp [waveTerm,mul_pow]
  rw [H]
  by_cases hz : k=0
  · subst k
    simp only [mul_zero,waveTerm,pow_zero,sum_const,card_range,nsmul_eq_mul,mul_one]
    have eq:=full_sum d 0
    simp only [mul_zero,waveTerm,pow_zero,sum_const,card_range,nsmul_eq_mul,mul_one] at eq
    rw [show closedWalks d 0=d by exact_mod_cast eq]
  · obtain ⟨q,hq⟩:=walks_even d (2*k-1)
    have e : 2*k-1+1=2*k := by omega
    rw [e] at hq
    have twice:=paired_sum d k (by omega)
    rw [hq] at twice ⊢
    rw [Nat.mul_div_cancel_left _ (by decide : 0<2)]
    push_cast at twice;linarith

end
end Conjectures.PathCosines

theorem OMA.solution : type_of% @OMA.S_oeis_a232441.main := Conjectures.PathCosines.jeffery
