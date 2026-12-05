import OMAStatements.S_oeis_a366410
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.NumberField.House
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Author: NOELOO6. License: Apache-2.0. Original problem by Dutta, Mandal, Gupta and Chatterjee. -/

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

/-! # Reduction of the three path eigenvalues in characteristic two

In an odd-order group of roots of unity, reduction at a prime above two
has trivial kernel. Applying this to the sixth power of a path root shows
that an even product of three nonzero factors has a factor equal to two.
-/

namespace Conjectures.NeighborSum
open Finset
variable {R F : Type*} [CommRing R] [IsDomain R] [Field F]

def factor (z : Rˣ) : R := 1 + (z : R) + (↑z⁻¹ : R)

private theorem odd_cast_one (f : R →+* F) (h2 : (2:F)=0) {m : ℕ} (hm : Odd m) :
    (m:F)=1 := by
  obtain ⟨c,rfl⟩ := hm
  push_cast
  linear_combination (c:F)*h2

theorem odd_kernel (f : R →+* F) (h2 : (2:F)=0) {m : ℕ} (hm : Odd m)
    {x : R} (hx : x^m=1) (hf : f x=1) : x=1 := by
  by_contra hn
  have hs : (∑ i ∈ range m, x^i)=0 := by
    rcases mul_eq_zero.mp (show (∑ i ∈ range m, x^i)*(x-1)=0 by
      rw [geom_sum_mul, hx, sub_self]) with h | h
    · exact h
    · exact False.elim (hn (sub_eq_zero.mp h))
  have hc := congrArg f hs
  simpa [map_sum, hf, odd_cast_one f h2 hm] using hc

theorem reduced_factor (f : R →+* F) (h2 : (2:F)=0) {m : ℕ} (hm : Odd m)
    (z : Rˣ) (hz : (z:R)^(2*m)=1) (hsq : (z:R)^2≠1)
    (hf : f (factor z)=0) : factor z=0 ∨ factor z=2 := by
  have hmul : factor z * (z:R) = (z:R)^2+(z:R)+1 := by
    simp only [factor, add_mul, one_mul, Units.inv_mul]
    ring
  have hpoly : (f (z:R))^2+f (z:R)+1=0 := by
    have e := congrArg f hmul
    simpa [hf] using e.symm
  have h3 : (f (z:R))^3=1 := by
    linear_combination (f (z:R)-1)*hpoly
  have h6 : (z:R)^6=1 := by
    apply odd_kernel f h2 hm
    · calc ((z:R)^6)^m = ((z:R)^(2*m))^3 := by rw [←pow_mul,←pow_mul]; congr 1 <;> omega
           _ = 1 := by rw [hz,one_pow]
    · rw [map_pow,show 6=3*2 by decide,pow_mul,h3,one_pow]
  have hsplit : ((z:R)^3-1)*((z:R)^3+1)=0 := by linear_combination h6
  rcases mul_eq_zero.mp hsplit with h | h
  · left
    have hz1 : (z:R)-1≠0 := by
      intro e; apply hsq; rw [sub_eq_zero.mp e,one_pow]
    have hprod : ((z:R)^2+(z:R)+1)*((z:R)-1)=0 := by linear_combination h
    have e := (mul_eq_zero.mp hprod).resolve_right hz1
    exact (mul_eq_zero.mp (hmul.trans e)).resolve_right z.ne_zero
  · right
    have hz1 : (z:R)+1≠0 := by
      intro e; apply hsq
      have hneg : (z:R) = -1 := eq_neg_of_add_eq_zero_left e
      rw [hneg]; norm_num
    have hprod : ((z:R)^2-(z:R)+1)*((z:R)+1)=0 := by linear_combination h
    have e := (mul_eq_zero.mp hprod).resolve_right hz1
    have he : (factor z-2)*(z:R)=0 := by
      rw [sub_mul,hmul]; linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right z.ne_zero)

end Conjectures.NeighborSum

/-! # Reciprocal eigenvalues of a path

If two path factors have product one, all their conjugates are positive.
Their sum less two belongs to [0,4/3]. The product of this number and
its predecessor has absolute value strictly less than one in every
embedding. It is an algebraic integer, so it vanishes.
-/

namespace Conjectures.NeighborSum
open NumberField Complex
open scoped ComplexConjugate

theorem real_factor {R : Type*} [CommRing R] [IsDomain R]
    (f : R →+* ℂ) (hf : Function.Injective f) {m : ℕ} (hm : 0 < m)
    (z : Rˣ) (hz : (z:R)^m=1) (hn : (z:R)^2≠1) :
    ∃ a : ℝ, f (factor z) = (a:ℂ) ∧ -1 < a ∧ a ≤ 3 := by
  let x := f (z:R)
  have hx : x^m=1 := by dsimp [x]; rw [←map_pow,hz,map_one]
  have hnorm : ‖x‖=1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp (by
    rw [←norm_pow,hx,norm_one])
  have hi : f (↑z⁻¹:R)=x⁻¹ := by
    have h := congrArg f (Units.mul_inv z)
    have hx0 : x≠0 := fun e => z.ne_zero (hf (e.trans f.map_zero.symm))
    apply (mul_left_cancel₀ hx0)
    simpa [x,hx0] using h
  have hval : f (factor z) = ((1+2*x.re : ℝ):ℂ) := by
    simp only [factor,map_add,map_one,hi,Complex.inv_eq_conj hnorm]
    change 1 + x + conj x = _
    apply Complex.ext <;> simp <;> ring
  have hb := Complex.abs_re_le_norm x
  rw [hnorm,abs_le] at hb
  refine ⟨_, hval, ?_, by linarith [hb.2]⟩
  by_contra! h
  have ha : 1+2*x.re = -1 := by linarith [hb.1]
  have hfac : f (factor z) = -1 := by rw [hval,ha]; norm_num
  have hmz : factor z * (z:R) = (z:R)^2+(z:R)+1 := by
    simp only [factor,add_mul,one_mul,Units.inv_mul]; ring
  have hfz : factor z = -1 := hf (by simpa using hfac)
  rw [hfz] at hmz
  have ht : ((z:R)+1)^2=0 := by linear_combination -hmz
  have he : (z:R)+1=0 := eq_zero_of_pow_eq_zero ht
  apply hn
  rw [eq_neg_of_add_eq_zero_left he]
  norm_num

theorem small_house {K : Type*} [Field K] [NumberField K]
    (a b : 𝓞 K) (hab : a*b=1)
    (ha : ∀ σ : K →+* ℂ, ∃ x : ℝ, σ (a:K) = (x:ℂ) ∧ -1 < x ∧ x ≤ 3)
    (hb : ∀ σ : K →+* ℂ, ∃ x : ℝ, σ (b:K) = (x:ℂ) ∧ -1 < x ∧ x ≤ 3) :
    a=1 ∨ a^2-3*a+1=0 := by
  let w := a+b-2
  have hz : w*(w-1)=0 := by
    by_contra hn
    obtain ⟨σ,hσ⟩ := NumberField.exists_conjugate_one_le_norm (K:=K) hn
    obtain ⟨x,hx,hxl,hxu⟩ := ha σ
    obtain ⟨y,hy,hyl,hyu⟩ := hb σ
    have he : (x:ℂ)*(y:ℂ)=1 := by
      have hk : (a:K)*(b:K)=1 := by exact_mod_cast hab
      rw [←hx,←hy,←map_mul,hk,map_one]
    have hxy : x*y=1 := by exact_mod_cast he
    have xpos : 0<x := by
      by_contra! h
      have hyneg : y < 0 := by by_contra! h'; nlinarith [mul_nonpos_of_nonpos_of_nonneg h h']
      nlinarith [mul_pos (by linarith : 0<x+1) (by linarith : 0< -y),hyl]
    have ypos : 0<y := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos xpos.le h]
    let t := x+y-2
    have hlow : 0 ≤ t := by
      dsimp [t]; by_contra! h
      nlinarith [sq_nonneg (x-y), mul_pos (by linarith : 0<2-x-y) (by linarith : 0<2+x+y)]
    have hhigh : t ≤ 4/3 := by
      dsimp [t]; nlinarith [mul_nonneg (sub_nonneg.mpr hxu) (sub_nonneg.mpr hyu)]
    have hsmall : |t*(t-1)| < 1 := by
      rw [abs_lt]; constructor
      · nlinarith [sq_nonneg (t-1/2)]
      · nlinarith [mul_nonneg hlow (sub_nonneg.mpr hhigh)]
    have hval : σ ((w*(w-1):𝓞 K):K) = ((t*(t-1):ℝ):ℂ) := by
      have ht : σ ((algebraMap (𝓞 K) K) (2:𝓞 K)) = 2 := by change σ (2:K)=2; exact map_ofNat _ _
      simp [w,t,hx,hy,ht] <;> push_cast <;> ring
    rw [hval,Complex.norm_real,Real.norm_eq_abs] at hσ
    exact hsmall.not_ge hσ
  rcases mul_eq_zero.mp hz with h|h
  · left
    have h2 : (a-1)^2=0 := by
      dsimp [w] at h
      linear_combination a*h - hab
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)
  · right
    dsimp [w] at h
    linear_combination a*h - hab

end Conjectures.NeighborSum

/-! # Algebraic obstruction for odd side parameters prime to five

Reduction above two forces a factor equal to two. The other factors would
then be reciprocal. The all-conjugates estimate forces a fourth or tenth
root of unity, which is impossible at the given orders.
-/

namespace Conjectures.NeighborSum
open NumberField

private theorem no_reciprocal {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : Odd m) (hfive : ¬5∣m)
    (z y : (𝓞 K)ˣ)
    (hz : (z:𝓞 K)^(2*m)=1) (hy : (y:𝓞 K)^(2*m)=1)
    (hz2 : (z:𝓞 K)^2≠1) (hy2 : (y:𝓞 K)^2≠1) :
    factor z * factor y ≠ 1 := by
  intro he
  have hmpos : 0 < m := by obtain ⟨a,ha⟩ := hm; omega
  have bound (u : (𝓞 K)ˣ) (hu : (u:𝓞 K)^(2*m)=1) (hne : (u:𝓞 K)^2≠1)
      (σ : K →+* ℂ) := real_factor (σ.comp (algebraMap (𝓞 K) K))
        (σ.injective.comp (FaithfulSMul.algebraMap_injective _ _)) (by omega : 0<2*m) u hu hne
  rcases small_house (factor z) (factor y) he (bound z hz hz2) (bound y hy hy2) with h|h
  · have hlin : factor z * (z:𝓞 K) = (z:𝓞 K)^2+(z:𝓞 K)+1 := by
      simp only [factor,add_mul,one_mul,Units.inv_mul]; ring
    rw [h,one_mul] at hlin
    have e : (z:𝓞 K)^2 = -1 := by linear_combination -hlin
    have h4 : (z:𝓞 K)^4=1 := by rw [show 4=2*2 by decide,pow_mul,e]; norm_num
    have hg : Nat.gcd 4 (2*m) = 2 := by
      change Nat.gcd (2*2) (2*m) = 2
      rw [Nat.gcd_mul_left, Nat.coprime_two_left.mpr hm, mul_one]
    apply hz2
    exact orderOf_dvd_iff_pow_eq_one.mp <| hg ▸ Nat.dvd_gcd
      (orderOf_dvd_of_pow_eq_one h4) (orderOf_dvd_of_pow_eq_one hz)
  · have h10 : (z:𝓞 K)^10=1 := by
      let x : 𝓞 K := z
      have hxu : x*(↑z⁻¹:𝓞 K)=1 := Units.mul_inv z
      have hpol : x^4-x^3+x^2-x+1=0 := by
        dsimp [factor] at h
        change (1+x+(↑z⁻¹:𝓞 K))^2-3*(1+x+(↑z⁻¹:𝓞 K))+1=0 at h
        linear_combination x^2*h - (2*x^2 - x + (x*(↑z⁻¹:𝓞 K)+1))*hxu
      have h5 : x^5 = -1 := by linear_combination (x+1)*hpol
      change x^10=1
      rw [show 10=5*2 by decide,pow_mul,h5]; norm_num
    have hg : Nat.gcd 10 (2*m) = 2 := by
      change Nat.gcd (2*5) (2*m) = 2
      rw [Nat.gcd_mul_left, (Nat.prime_five.coprime_iff_not_dvd.mpr hfive), mul_one]
    apply hz2
    exact orderOf_dvd_iff_pow_eq_one.mp <| hg ▸ Nat.dvd_gcd
      (orderOf_dvd_of_pow_eq_one h10) (orderOf_dvd_of_pow_eq_one hz)

theorem three_factors_ne_two {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm : Odd m) (hfive : ¬5∣m)
    (x y z : (𝓞 K)ˣ)
    (hx : (x:𝓞 K)^(2*m)=1) (hy : (y:𝓞 K)^(2*m)=1) (hz : (z:𝓞 K)^(2*m)=1)
    (hx2 : (x:𝓞 K)^2≠1) (hy2 : (y:𝓞 K)^2≠1) (hz2 : (z:𝓞 K)^2≠1) :
    factor x * factor y * factor z ≠ 2 := by
  intro he
  let p : Ideal ℤ := Ideal.span {2}
  haveI : p.IsMaximal := (Ideal.irreducible_iff_isMaximal_span_singleton (by norm_num : (2:ℤ)≠0)).mp
    (show Irreducible (2:ℤ) from Int.prime_two.irreducible)
  obtain ⟨P, hP, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral p (S:=𝓞 K)
  letI := hP
  letI := hover
  letI : Field ((𝓞 K) ⧸ P) := Ideal.Quotient.field P
  let f := Ideal.Quotient.mk P
  have hmem : (2:𝓞 K) ∈ P := by
    simpa using (Ideal.mem_of_liesOver P p (2:ℤ)).mp (Ideal.subset_span (by simp))
  have htwo : (2: (𝓞 K) ⧸ P)=0 := by
    rw [←map_ofNat (Ideal.Quotient.mk P) 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hred := congrArg f he
  simp only [map_mul,map_ofNat,htwo,mul_eq_zero] at hred
  have h0 : (2:𝓞 K) ≠ 0 := by norm_num
  have h1 (a b : 𝓞 K) (h : 2*(a*b)=2) : a*b=1 :=
    mul_left_cancel₀ h0 (h.trans (mul_one _).symm)
  rcases hred with (h|h)|h
  · rcases reduced_factor f htwo hm x hx hx2 h with e|e
    · simp [e] at he
    · rw [e,mul_assoc] at he
      exact no_reciprocal hm hfive y z hy hz hy2 hz2 (h1 _ _ he)
  · rcases reduced_factor f htwo hm y hy hy2 h with e|e
    · simp [e] at he
    · rw [e,mul_comm (factor x) 2,mul_assoc] at he
      exact no_reciprocal hm hfive x z hx hz hx2 hz2 (h1 _ _ he)
  · rcases reduced_factor f htwo hm z hz hz2 h with e|e
    · simp [e] at he
    · rw [e,mul_comm _ 2] at he
      exact no_reciprocal hm hfive x y hx hy hx2 hy2 (h1 _ _ he)

end Conjectures.NeighborSum

/-! # The cubic neighbour-sum equation in the discrete sine basis

Adding the central cell turns the three-dimensional neighbour operator
into three copies of the one-dimensional closed-neighbour matrix. The
Kronecker product of the three sine bases therefore diagonalizes it.
-/

namespace Conjectures.NeighborSum
open Finset Matrix Conjectures.PathCosines
open scoped Kronecker Matrix
noncomputable section

export OMA.S_oeis_a366410 (Close N a)

def J (m : ℕ) := 1 + (SimpleGraph.pathGraph m).adjMatrix ℝ
def basisMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ := fun i j => vec j i
def value {m : ℕ} (j : Fin m) := 1+eigenval j
def cube {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) := A ⊗ₖ (A ⊗ₖ A)

theorem basis_diagonal (m : ℕ) : J m * basisMat m = basisMat m * diagonal (@value m) := by
  classical
  ext i j
  have h:=congrFun (eigen_eq j) i
  rw [show J m = 1+(SimpleGraph.pathGraph m).adjMatrix ℝ from rfl,add_mul,one_mul,
    Matrix.add_apply,Matrix.mul_diagonal]
  change vec j i + _ = vec j i *(1+eigenval j)
  change ((SimpleGraph.pathGraph m).adjMatrix ℝ *ᵥ vec j) i = _ at h
  change vec j i + ((SimpleGraph.pathGraph m).adjMatrix ℝ *ᵥ vec j) i = _
  rw [h]
  change vec j i+eigenval j * vec j i = _
  ring

open Classical in
theorem closed_entry (m : ℕ) (i j : Fin m) : J m i j = if Close i j then 1 else 0 := by
  classical
  by_cases he : i=j
  · subst j
    simp [J,Close,Matrix.one_apply,SimpleGraph.adjMatrix_apply]
  · have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
    have hh : (SimpleGraph.pathGraph m).Adj i j ↔ Close i j := by
      rw [SimpleGraph.pathGraph_adj]
      unfold Close
      omega
    simp only [J,Matrix.add_apply,Matrix.one_apply,if_neg he,zero_add,SimpleGraph.adjMatrix_apply,hh]

theorem original_cube (m : ℕ) :
    (N m - 1).map (Rat.castHom ℝ) = cube (J m) - diagonal (fun _ => (2:ℝ)) := by
  classical
  ext p q
  have hc : cube (J m) p q =
      (if Close p.1 q.1 then (1 : ℝ) else 0) *
      ((if Close p.2.1 q.2.1 then 1 else 0) * (if Close p.2.2 q.2.2 then 1 else 0)) := by
    change J m p.1 q.1 * (J m p.2.1 q.2.1 * J m p.2.2 q.2.2) = _
    rw [closed_entry, closed_entry, closed_entry]
  rw [Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply, hc]
  simp only [map_sub, Matrix.one_apply, N, Matrix.diagonal_apply]
  by_cases he : p=q
  · subst q
    simp [Close] <;> norm_num
  · by_cases h1 : Close p.1 q.1 <;> by_cases h2 : Close p.2.1 q.2.1 <;>
      by_cases h3 : Close p.2.2 q.2.2 <;> simp [he,h1,h2,h3]

theorem cube_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) : cube (A*B)=cube A*cube B := by
  simp only [cube,mul_kronecker_mul]

theorem det_cube_ne {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (h : A.det ≠ 0) :
    (cube A).det ≠ 0 := by
  simp [cube,Matrix.det_kronecker,h]

theorem spectrum_of_cube {n : ℕ} (h : a n ≠ 0) :
    ∃ i j k : Fin (3*n-1), value i*value j*value k=2 := by
  classical
  by_contra! hn
  let m := 3*n-1
  let V := cube (basisMat m)
  let f (p : Fin m × Fin m × Fin m) := value p.1 * (value p.2.1 * value p.2.2)
  let D := diagonal f
  have dV : V.det ≠ 0 := det_cube_ne _ (isUnit_iff_ne_zero.mp <|
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp (eigen_independent m)))
  have e : cube (J m) * V = V * D := by
    change cube (J m) * cube (basisMat m) = cube (basisMat m) * D
    rw [←cube_mul,basis_diagonal,cube_mul]
    congr 1
    simp only [cube,Matrix.diagonal_kronecker_diagonal,D,f]
  let H := (N m-1).map (Rat.castHom ℝ)
  have commute : H*V = V*diagonal (fun p => f p-2) := by
    have hD : diagonal (fun p => f p-2) = D-diagonal (fun _ => (2:ℝ)) := by
      ext i j
      by_cases he : i=j <;> simp [D,he,Matrix.diagonal_apply]
    rw [hD,Matrix.mul_sub,show H = cube (J m)-diagonal (fun _ => (2:ℝ)) from original_cube m,
      sub_mul,e]
    congr 1
    ext i j
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]
  have hd : (diagonal (fun p => f p-2)).det≠0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => sub_ne_zero.mpr (by
      simpa only [f,←mul_assoc] using hn p.1 p.2.1 p.2.2)
  have hH : H.det≠0 := by
    have hh := congrArg Matrix.det commute
    rw [Matrix.det_mul,Matrix.det_mul] at hh
    intro h0
    exact (mul_ne_zero dV hd) (by rw [←hh,h0,zero_mul])
  have hr : (N m-1).det≠0 := by
    intro he
    apply hH
    change ((N m-1).map (Rat.castHom ℝ)).det=0
    exact ((Rat.castHom ℝ).map_det (N m-1)).symm.trans (by rw [he,map_zero])
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hr)
  have inj : Function.Injective (Matrix.toLin' (N m-1)) := Matrix.mulVec_injective_of_isUnit unit
  apply h
  change Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (N m-1)))=0
  rw [LinearMap.ker_eq_bot.mpr inj]
  simp

end
end Conjectures.NeighborSum

/-! # The complex path factors in one number field

A single primitive root of order twice the board parameter generates a
number field containing every path eigenvalue. Each interior sine mode
corresponds to a root whose square differs from one.
-/

namespace Conjectures.NeighborSum
open NumberField IntermediateField Conjectures.PathCosines Complex
open scoped IntermediateField
noncomputable section

def root (m : ℕ) : ℂ := exp (2*Real.pi*I/(2*m : ℕ))

theorem root_primitive {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (root m) (2*m) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

theorem exp_factor {d : ℕ} (j : Fin d) :
    (1:ℂ)+root (d+1)^(j.val+1)+(root (d+1)^(j.val+1))⁻¹ =
      ((1+eigenval j : ℝ):ℂ) := by
  have hd : (d:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hw : root (d+1)^(j.val+1) = exp ((theta j : ℂ)*I) := by
    rw [root,←Complex.exp_nat_mul]
    congr 1
    simp only [theta, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
      Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
    field_simp <;> ring
  rw [hw,←Complex.exp_neg,show -((theta j:ℂ)*I)=(-(theta j:ℂ))*I by ring,
    Complex.exp_mul_I,Complex.exp_mul_I,Complex.sin_neg,Complex.cos_neg]
  simp [eigenval,Complex.ofReal_cos]
  <;> ring

abbrev Rule (K : Type) [Field K] [NumberField K] (m : ℕ) :=
  ∀ x y z : (𝓞 K)ˣ,
    (x:𝓞 K)^(2*m)=1 → (y:𝓞 K)^(2*m)=1 → (z:𝓞 K)^(2*m)=1 →
    (x:𝓞 K)^2≠1 → (y:𝓞 K)^2≠1 → (z:𝓞 K)^2≠1 → factor x * factor y * factor z ≠ 2

theorem path_obstruction {d : ℕ} (rule : ∀ (K : Type) [Field K] [NumberField K], Rule K (d+1))
    (i j k : Fin d) :
    (1+eigenval i)*(1+eigenval j)*(1+eigenval k) ≠ 2 := by
  intro hit
  let m:=d+1
  have hm : 0 < m := by dsimp [m]; omega
  have hp:=root_primitive hm
  have hi : IsIntegral ℚ (root m) := IsIntegral.of_pow (n:=2*m) (by omega)
    (by rw [hp.pow_eq_one]; exact isIntegral_one)
  let K := ℚ⟮root m⟯
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hi
  letI : NumberField K := {}
  let ω : K := ⟨root m,IntermediateField.mem_adjoin_simple_self ℚ (root m)⟩
  have hw : ω^(2*m) = 1 := by apply Subtype.ext; exact hp.pow_eq_one
  let A : 𝓞 K := ⟨ω,IsIntegral.of_pow (n:=2*m) (by omega) (by rw [hw]; exact isIntegral_one)⟩
  have hA : A^(2*m)=1 := by apply Subtype.ext; exact hw
  let U := Units.mkOfMulEqOne A (A^(2*m-1)) (by
    rw [←pow_succ', Nat.sub_add_cancel (by omega : 1≤2*m), hA])
  let φ : 𝓞 K →+* ℂ := K.subtype.comp (algebraMap (𝓞 K) K)
  have hinj : Function.Injective φ := fun a b e => Subtype.ext (Subtype.ext e)
  have hφ : φ (U:𝓞 K) = root m := rfl
  let z (r : Fin d) := U^(r.val+1)
  have hpz (r : Fin d) : φ (z r:𝓞 K)=root m^(r.val+1) := by simp [z,hφ]
  have hord (r : Fin d) : (z r:𝓞 K)^(2*m)=1 := by
    apply hinj
    rw [map_pow,hpz,pow_right_comm,hp.pow_eq_one,one_pow,map_one]
  have hneq (r : Fin d) : (z r:𝓞 K)^2≠1 := by
    intro h
    have he:=congrArg φ h
    rw [map_pow,hpz,←pow_mul,map_one,hp.pow_eq_one_iff_dvd] at he
    have hv := Nat.le_of_dvd (by omega : 0<(r.val+1)*2) he
    have hr:=r.isLt
    dsimp [m] at hv
    omega
  have hf (r : Fin d) : φ (factor (z r)) = ((1+eigenval r : ℝ):ℂ) := by
    have e : φ (↑(z r)⁻¹:𝓞 K) = (φ (z r:𝓞 K))⁻¹ := by
      have hmul : φ (z r:𝓞 K) * φ (↑(z r)⁻¹:𝓞 K) = 1 := by rw [←map_mul,Units.mul_inv,map_one]
      have hn : φ (z r:𝓞 K) ≠ 0 := fun h => (z r).ne_zero (hinj (h.trans φ.map_zero.symm))
      apply mul_left_cancel₀ hn
      simpa [hn] using hmul
    rw [factor,map_add,map_add,map_one,e,hpz]
    exact exp_factor r
  apply rule K (z i) (z j) (z k) (hord i) (hord j) (hord k) (hneq i) (hneq j) (hneq k)
  apply hinj
  rw [map_mul,map_mul,hf,hf,hf,map_ofNat]
  exact_mod_cast hit

end
end Conjectures.NeighborSum

/-! # The necessary divisibility condition for cubical neighbour sums

For an integer filling of the (3n−1)-cubical board, any nonzero solution
would produce a product of three closed-path factors equal to two.
Reduction above two and a bound on algebraic conjugates rule this out
whenever n is odd and is not divisible by five.
-/

namespace Conjectures.NeighborSum

theorem cubic_neighbor_necessity (n : ℕ) (hn : 1≤n) (h : a n ≠ 0) :
    2∣n ∨ 5∣n := by
  by_contra! hno
  obtain ⟨h2,h5⟩ := hno
  obtain ⟨i,j,k,he⟩ := spectrum_of_cube h
  have hodd : Odd (3*n) := (by decide : Odd 3).mul (Nat.not_even_iff_odd.mp (by
    simpa only [even_iff_two_dvd] using h2))
  have hfive : ¬5∣3*n := fun hd => (Nat.prime_five.dvd_mul.mp hd).elim (by decide) h5
  apply path_obstruction (d:=3*n-1) _ i j k he
  intro K fK nf
  have hm : 3*n-1+1=3*n := by omega
  rw [hm]
  exact three_factors_ne_two hodd hfive

end Conjectures.NeighborSum

theorem OMA.solution : type_of% @OMA.S_oeis_a366410.main :=
  Conjectures.NeighborSum.cubic_neighbor_necessity
