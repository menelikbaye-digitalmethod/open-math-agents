import OMAStatements.S_oeis_a387631
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp

/-! # A trace lower bound for the energy of a symmetric matrix -/

namespace Conjectures.Honeycomb
export OMA.S_oeis_a387631 (energy Vertex x y z adjacent degree sombor normalized)
end Conjectures.Honeycomb

namespace Conjectures.Honeycomb
open Matrix Unitary BigOperators
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]



theorem unitary_diag_bound (W : unitary (Matrix V V ℝ)) (i : V) : |(W : Matrix V V ℝ) i i| ≤ 1 := by
  let M : Matrix V V ℝ := W
  have eq : ∑ j, M j i * M j i = 1 := by
    have h := congrArg (fun B : Matrix V V ℝ => B i i) (Unitary.coe_star_mul_self W)
    simpa [M,Matrix.mul_apply] using h
  have sq := Finset.single_le_sum (f := fun j : V => M j i * M j i)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [eq] at sq
  change |M i i| ≤ 1
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem trace_le_energy {A : Matrix V V ℝ} (h : A.IsHermitian) (R : unitary (Matrix V V ℝ)) :
    ((R : Matrix V V ℝ)*A).trace ≤ energy h := by
  let U := h.eigenvectorUnitary
  let W : unitary (Matrix V V ℝ) := star U * R * U
  have spectral : A = (U : Matrix V V ℝ) * diagonal h.eigenvalues * (star U : Matrix V V ℝ) := by
    simpa [U,Unitary.conjStarAlgAut_apply] using h.spectral_theorem
  have eq : ((R : Matrix V V ℝ)*A).trace =
      ∑ i, (W : Matrix V V ℝ) i i * h.eigenvalues i := by
    conv_lhs => rw [spectral,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_comm]
    simp [W,← Matrix.mul_assoc,Matrix.trace]
  rw [eq]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ ≤ |(W : Matrix V V ℝ) i i * h.eigenvalues i| := le_abs_self _
    _ = |(W : Matrix V V ℝ) i i| * |h.eigenvalues i| := abs_mul .. 
    _ ≤ 1 * |h.eigenvalues i| := mul_le_mul_of_nonneg_right (unitary_diag_bound W i) (abs_nonneg _)
    _ = _ := one_mul _

end
end Conjectures.Honeycomb

/-! # The three line families on the triangular honeycomb board -/

namespace Conjectures.Honeycomb
open BigOperators
noncomputable section



theorem surface {n : ℕ} (v : Vertex n) : x v+y v+z v+1=n := by
  have hx:=v.1.isLt; have hy:=v.2.isLt
  unfold x y z; unfold x y;omega

def point {n : ℕ} (a b : ℕ) (h : a+b<n) : Vertex n :=
  ⟨⟨a,by omega⟩,⟨b,by change b < n-a;omega⟩⟩

theorem vertex_ext {n : ℕ} {v w : Vertex n} (hx : x v=x w) (hy : y v=y w) : v=w := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩:=v
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩:=w
  change i=k at hx; change j=l at hy; subst k;subst l;rfl

def swapXY (n : ℕ) : Vertex n ≃ Vertex n where
  toFun v := point (y v) (x v) (by have := surface v;omega)
  invFun v := point (y v) (x v) (by have := surface v;omega)
  left_inv _ := vertex_ext rfl rfl
  right_inv _ := vertex_ext rfl rfl

def flipXZ {n : ℕ} (v : Vertex n) : Vertex n := point (z v) (y v) (by have := surface v;omega)

theorem flip_flip {n : ℕ} (v : Vertex n) : flipXZ (flipXZ v)=v := by
  refine vertex_ext ?_ (by rfl)
  change z (flipXZ v)=x v
  have a:=surface v;have b:=surface (flipXZ v)
  change z v+y v+z (flipXZ v)+1=n at b
  omega

def swapXZ (n : ℕ) : Vertex n ≃ Vertex n := ⟨flipXZ,flipXZ,flip_flip,flip_flip⟩

def same (a b : ℕ) : ℝ := if a=b then 1 else 0

theorem xsum (n : ℕ) (u : Vertex n) : (∑ v : Vertex n, same (x u) (x v)) = n-(x u:ℝ) := by
  obtain ⟨i,j⟩:=u
  rw [Fintype.sum_sigma]
  simp only [x,same]
  calc
    _ = ∑ k : Fin n, if i=k then ((n-i.val : ℕ):ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases e : i=k
      · subst k;simp
      · simp [e,show i.val ≠ k.val from fun h => e (Fin.ext h)]
    _ = _ := by simp [Nat.cast_sub i.isLt.le]

theorem ysum (n : ℕ) (u : Vertex n) : (∑ v : Vertex n, same (y u) (y v)) = n-(y u:ℝ) :=
  ((swapXY n).sum_comp (fun v => same (y u) (x v))).trans (xsum n (swapXY n u))

theorem zsum (n : ℕ) (u : Vertex n) : (∑ v : Vertex n, same (z u) (z v)) = n-(z u:ℝ) :=
  ((swapXZ n).sum_comp (fun v => same (z u) (x v))).trans (xsum n (swapXZ n u))

theorem indicator {n : ℕ} (u v : Vertex n) :
    (if adjacent u v then (1:ℝ) else 0) =
    same (x u) (x v) + same (y u) (y v) + same (z u) (z v) -
      (if u=v then 3 else 0) := by
  have a:=surface u; have b:=surface v
  by_cases e : u=v
  · subst v;norm_num [adjacent,same]
  · have unique := fun (hx : x u=x v) (hy : y u=y v) => e (vertex_ext hx hy)
    by_cases h₁ : x u=x v <;> by_cases h₂ : y u=y v <;> by_cases h₃ : z u=z v <;>
      first | exact False.elim (unique (by omega) (by omega))
            | norm_num [adjacent,same,e,h₁,h₂,h₃]

theorem degree_eq (n : ℕ) (u : Vertex n) : degree u = 2*((n:ℝ)-1) := by
  unfold degree
  simp_rw [indicator]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,xsum,ysum,zsum]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have h : (x u:ℝ)+y u+z u+1=n := by exact_mod_cast surface u
  linarith

end
end Conjectures.Honeycomb

/-! # Reflection across row-constant functions -/

namespace Conjectures.Honeycomb
open Matrix BigOperators
noncomputable section

def rowMean (n : ℕ) : Matrix (Vertex n) (Vertex n) ℝ :=
  fun u v => if u.1=v.1 then (((n-u.1.val:ℕ):ℝ))⁻¹ else 0

theorem mean_left {n : ℕ} (A : Matrix (Vertex n) (Vertex n) ℝ) (u v : Vertex n) :
    (rowMean n * A) u v = (((n-u.1.val:ℕ):ℝ))⁻¹ * ∑ j, A ⟨u.1,j⟩ v := by
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  calc
    _ = ∑ i : Fin n, if i=u.1 then (((n-u.1.val:ℕ):ℝ))⁻¹ * ∑ j, A ⟨u.1,j⟩ v else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases e : i=u.1
      · subst i;simp [rowMean,Finset.mul_sum]
      · simp [rowMean,e,Ne.symm e]
    _ = _ := by simp

theorem mean_idem (n : ℕ) : rowMean n * rowMean n = rowMean n := by
  ext u v
  rw [mean_left]
  have hp : (0:ℝ) < ((n-u.1.val:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt u.1.isLt
  by_cases e : u.1=v.1 <;> simp [rowMean,e]
  have pos : (v.1.val:ℝ)<n := by exact_mod_cast v.1.isLt
  field_simp [sub_ne_zero.mpr pos.ne']

theorem mean_star (n : ℕ) : star (rowMean n)=rowMean n := by
  ext u v
  change (if v.1=u.1 then (((n-v.1.val:ℕ):ℝ))⁻¹ else 0) = _
  by_cases e : u.1=v.1 <;> simp [rowMean,e,Ne.symm,eq_comm]

def rowReflect (n : ℕ) : unitary (Matrix (Vertex n) (Vertex n) ℝ) := by
  let P := rowMean n
  let R := P+P-1
  have sym : star R=R := by simp [R,P,mean_star]
  have sq : R*R=1 := by
    simp only [R,sub_mul,add_mul,mul_sub,mul_add,one_mul,mul_one,P,mean_idem]
    abel
  exact ⟨R,by change star R*R=1 ∧ R*star R=1;rw [sym];exact ⟨sq,sq⟩⟩

theorem sum_row_lengths (n : ℕ) :
    2*(∑ i : Fin n, (((n-i.val:ℕ):ℝ)-1)) = (n:ℝ)*(n-1) := by
  let f (i : Fin n) := (((n-i.val:ℕ):ℝ)-1)
  have pair (i : Fin n) : f i + f (Fin.revPerm i) = n-1 := by
    have er : (n-(Fin.revPerm i).val) = i.val+1 := by
      change n-(n-(i.val+1))=i.val+1
      have := i.isLt;omega
    simp only [f,er,Nat.cast_add,Nat.cast_one,Nat.cast_sub i.isLt.le];ring
  change 2 * ∑ i, f i = _
  calc
    _ = (∑ i, f i) + ∑ i, f (Fin.revPerm i) := by rw [Equiv.sum_comp];ring
    _ = ∑ i, (f i+f (Fin.revPerm i)) := (Finset.sum_add_distrib).symm
    _ = _ := by simp_rw [pair]; simp; ring

end
end Conjectures.Honeycomb

/-! # A387631. A row-clique lower bound refutes the proposed energy formula

The normalized Sombor energy of the graph exceeds the proposed cubic at
every stated index. Reflection across the subspace of row-constant vectors
gives the lower bound using only horizontal adjacencies.
-/

namespace Conjectures.Honeycomb
open Matrix BigOperators
noncomputable section



theorem sombor_sym (n : ℕ) : (sombor n).IsHermitian := by
  ext p q
  change sombor n q p=sombor n p q
  simp [sombor,adjacent,eq_comm,add_comm]



def weight (n : ℕ) : ℝ := Real.sqrt 2 * (2*((n:ℝ)-1))

theorem sombor_apply (n : ℕ) (u v : Vertex n) :
    sombor n u v = if adjacent u v then weight n else 0 := by
  unfold sombor
  rw [degree_eq,degree_eq]
  split_ifs
  · have h : 0 ≤ 2*((n:ℝ)-1) := by
      have q : (u.1.val:ℝ)<n := by exact_mod_cast u.1.isLt
      have q' : (1:ℝ)≤n := by exact_mod_cast Nat.zero_lt_of_lt u.1.isLt
      linarith
    rw [show (2*((n:ℝ)-1))^2+(2*((n:ℝ)-1))^2=2*(2*((n:ℝ)-1))^2 by ring,
      Real.sqrt_mul (by norm_num),Real.sqrt_sq h]
    rfl
  · rfl

theorem own_row (n : ℕ) (p : Vertex n) :
    (∑ j, sombor n ⟨p.1,j⟩ p)=(((n-p.1.val:ℕ):ℝ)-1)*weight n := by
  obtain ⟨i,b⟩:=p
  have term (j : Fin (n-i.val)) :
      sombor n ⟨i,j⟩ ⟨i,b⟩=weight n-(if j=b then weight n else 0) := by
    rw [sombor_apply]
    by_cases e : j=b <;> simp [adjacent,x,e]
  simp_rw [term]
  rw [Finset.sum_sub_distrib]
  simp;ring

theorem trace_row (n : ℕ) : ((rowReflect n : Matrix _ _ ℝ)*sombor n).trace =
    weight n * ((n:ℝ)*(n-1)) := by
  have diag (p : Vertex n) : sombor n p p=0 := by simp [sombor,adjacent]
  have zeroTrace : (sombor n).trace=0 := by simp [Matrix.trace,diag]
  have pt : (rowMean n*sombor n).trace =
      (∑ i : Fin n, (((n-i.val:ℕ):ℝ)-1))*weight n := by
    rw [Matrix.trace,Fintype.sum_sigma,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hrow (j : Fin (n-i.val)) :
        (rowMean n*sombor n) ⟨i,j⟩ ⟨i,j⟩ =
        (((n-i.val:ℕ):ℝ))⁻¹ * ((((n-i.val:ℕ):ℝ)-1)*weight n) := by
      rw [mean_left]
      exact congrArg (fun t : ℝ => (((n-i.val:ℕ):ℝ))⁻¹*t) (own_row n ⟨i,j⟩)
    simp only [Matrix.diag_apply,hrow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have pos : (0:ℝ)<((n-i.val:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt i.isLt
    field_simp [pos.ne']
  change ((rowMean n+rowMean n-1)*sombor n).trace=_
  rw [sub_mul,add_mul,one_mul,Matrix.trace_sub,Matrix.trace_add,zeroTrace,pt,sub_zero,
    ← sum_row_lengths n]
  ring

theorem lower_bound (n : ℕ) : 2*n*((n:ℝ)-1)^2 ≤ normalized n := by
  have tr:=trace_le_energy (sombor_sym n) (rowReflect n)
  rw [trace_row] at tr
  unfold normalized
  apply (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
  calc
    _ = weight n * ((n:ℝ)*(n-1)) := by unfold weight;ring
    _ ≤ _ := tr

theorem refutation (n : ℕ) (hn : 4<n) :
    (3*(n:ℝ)^3-9*(n:ℝ)^2+24*n)/2 < normalized n := by
  have h : (4:ℝ)<n := by exact_mod_cast hn
  apply lt_of_lt_of_le _ (lower_bound n)
  nlinarith [mul_pos (mul_pos (show (0:ℝ)<n by linarith) (show (0:ℝ)<n+5 by linarith))
    (show (0:ℝ)<n-4 by linarith)]

end
end Conjectures.Honeycomb

theorem OMA.solution : type_of% @OMA.S_oeis_a387631.main :=
  ⟨Conjectures.Honeycomb.lower_bound,Conjectures.Honeycomb.refutation⟩
