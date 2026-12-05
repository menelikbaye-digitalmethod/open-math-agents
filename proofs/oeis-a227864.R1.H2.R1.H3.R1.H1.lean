import OMAReductions.R_oeis_a227864_R1_H2_R1_H3_R1
import Mathlib

/-! Field arithmetic in Q(r), r³=3, for extracting the two square classes. -/

namespace A227864.NormThreeCubic

open Polynomial Module
open scoped Polynomial

noncomputable section

def poly (R : Type*) [CommRing R] : R[X] := X^3-3

theorem monic (R : Type*) [CommRing R] [Nontrivial R] : (poly R).Monic := by
  unfold poly
  monicity!

theorem degree_three (R : Type*) [CommRing R] [Nontrivial R] : (poly R).natDegree=3 := by
  unfold poly
  compute_degree!

instance : Fact (Irreducible (poly ℚ)) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have finite : Irreducible (poly (ZMod 7)) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [degree_three]; decide
    · intro t
      have := (by decide : ∀ t : ZMod 7, t^3-3≠0) t
      simpa [IsRoot,poly] using this
  have ints : Irreducible (poly ℤ) := by
    apply Monic.irreducible_of_irreducible_map (φ:=Int.castRingHom (ZMod 7)) _ (monic ℤ)
    simpa [poly] using finite
  exact ⟨by simpa [poly] using
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (monic ℤ).isPrimitive).mp ints⟩

abbrev K := AdjoinRoot (poly ℚ)
def r : K := AdjoinRoot.root (poly ℚ)

theorem cube : r^3=3 := by
  have h:=AdjoinRoot.aeval_eq (f:=poly ℚ) (poly ℚ)
  rw [AdjoinRoot.mk_self] at h
  change aeval r ((X:ℚ[X])^3-3)=0 at h
  simpa only [map_sub,map_pow,map_ofNat,aeval_X,sub_eq_zero] using h

theorem integral_r : IsIntegral ℤ r := ⟨poly ℤ,monic ℤ,by simpa [poly,map_ofNat] using sub_eq_zero.mpr cube⟩

def basis : Basis (Fin 3) ℚ K :=
  (AdjoinRoot.powerBasis (monic ℚ).ne_zero).basis.reindex (finCongr (degree_three ℚ))

theorem basis_pow (i : Fin 3) : basis i=r^(i:ℕ) := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

def elt (a b c : ℚ) : K := (a:K)+(b:K)*r+(c:K)*r^2

theorem elt_basis (a b c : ℚ) : elt a b c=a • basis 0+b • basis 1+c • basis 2 := by
  simp [elt,basis_pow,Algebra.smul_def]

theorem coord (a b c : ℚ) (i : Fin 3) : basis.repr (elt a b c) i=![a,b,c] i := by
  rw [elt_basis]
  simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,Module.Basis.repr_self_apply]
  fin_cases i <;> norm_num [Fin.ext_iff]

theorem repr_elt (x : K) : x=elt (basis.repr x 0) (basis.repr x 1) (basis.repr x 2) := by
  apply basis.repr.injective
  ext i
  rw [coord]
  fin_cases i <;> rfl

theorem mul_r (a b c : ℚ) : elt a b c*r=elt (3*c) a b := by
  unfold elt
  push_cast
  linear_combination (c:K)*cube

theorem mul_sq (a b c : ℚ) : elt a b c*r^2=elt (3*b) (3*c) a := by
  rw [pow_two,←mul_assoc,mul_r,mul_r]

theorem matrix (a b c : ℚ) : Algebra.leftMulMatrix basis (elt a b c)=
    !![a,3*c,3*b;b,a,3*c;c,b,a] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,basis_pow]
  fin_cases j <;> norm_num [mul_r,mul_sq,coord] <;> fin_cases i <;> rfl

theorem trace_elt (a b c : ℚ) : Algebra.trace ℚ K (elt a b c)=3*a := by
  rw [Algebra.trace_eq_matrix_trace basis,matrix,Matrix.trace,Fin.sum_univ_three]
  simp [Matrix.diag_apply]
  ring

theorem norm_elt (a b c : ℚ) : Algebra.norm ℚ (elt a b c)=a^3+3*b^3+9*c^3-9*a*b*c := by
  rw [Algebra.norm_eq_matrix_det basis,matrix,Matrix.det_fin_three]
  simp
  ring

end

end A227864.NormThreeCubic

/-! The three powers of the cube root of three are an integral basis. -/

namespace A227864.NormThreeCubic

noncomputable section

def det (a b c : ℤ) : ℤ := a^3+3*b^3+9*c^3-9*a*b*c

private theorem ramified {p s a b c k : ℤ} (prime : Prime p) (cop : ¬p∣s)
    (eq : a^3+p*s*b^3+p^2*s^2*c^3-3*p*s*a*b*c=p^3*k) : p∣a ∧ p∣b ∧ p∣c := by
  have da : p∣a^3 := ⟨p^2*k-s*b^3-p*s^2*c^3+3*s*a*b*c,by linear_combination eq⟩
  obtain ⟨A,ha⟩:=prime.dvd_of_dvd_pow da
  have e1 : p^2*A^3+s*b^3+p*s^2*c^3-3*p*s*A*b*c=p^2*k := by
    apply mul_left_cancel₀ prime.ne_zero
    rw [ha] at eq
    linear_combination eq
  have db : p∣s*b^3 := ⟨p*k-p*A^3-s^2*c^3+3*s*A*b*c,by linear_combination e1⟩
  obtain ⟨B,hb⟩:=prime.dvd_of_dvd_pow ((prime.dvd_mul.mp db).resolve_left cop)
  have e2 : p*A^3+p^2*s*B^3+s^2*c^3-3*p*s*A*B*c=p*k := by
    apply mul_left_cancel₀ prime.ne_zero
    rw [hb] at e1
    linear_combination e1
  have dc : p∣s^2*c^3 := ⟨k-A^3-p*s*B^3+3*s*A*B*c,by linear_combination e2⟩
  exact ⟨⟨A,ha⟩,⟨B,hb⟩,prime.dvd_of_dvd_pow ((prime.dvd_mul.mp dc).resolve_left
    (fun h => cop (prime.dvd_of_dvd_pow h)))⟩

theorem ramified_divides {p a b c : ℤ} (pr : p=3) (div : p^3∣det a b c) :
    p∣a ∧ p∣b ∧ p∣c := by
  obtain ⟨k,eq⟩:=div
  unfold det at eq
  subst p
  exact ramified (s:=1) (k:=k) (by norm_num) (by decide) (by linear_combination eq)

def Represents (d : ℤ) (x : K) := ∃ a b c : ℤ, (d:K)*x=elt a b c

private theorem trace_integer {x : K} (hx : IsIntegral ℤ x) :
    ∃ a : ℤ, (a:ℚ)=Algebra.trace ℚ K x :=
  IsIntegrallyClosedIn.algebraMap_eq_of_integral (Algebra.isIntegral_trace (L:=ℚ) hx)

theorem norm_integer {x : K} (hx : IsIntegral ℤ x) :
    ∃ a : ℤ, (a:ℚ)=Algebra.norm ℚ x :=
  IsIntegrallyClosedIn.algebraMap_eq_of_integral (Algebra.isIntegral_norm ℚ hx)

theorem scale (d a b c : ℚ) : (d:K)*elt a b c=elt (d*a) (d*b) (d*c) := by
  simp [elt]
  ring

private theorem initial {x : K} (hx : IsIntegral ℤ x) : Represents 9 x := by
  obtain ⟨a,ha⟩:=trace_integer hx
  obtain ⟨c,hc⟩:=trace_integer (hx.mul integral_r)
  obtain ⟨b,hb⟩:=trace_integer (hx.mul (integral_r.pow 2))
  rw [repr_elt x,trace_elt] at ha
  rw [repr_elt x,mul_r,trace_elt] at hc
  rw [repr_elt x,mul_sq,trace_elt] at hb
  refine ⟨3*a,b,c,?_⟩
  change ((9:ℚ):K)*x=elt _ _ _
  rw [repr_elt x,scale]
  congr 1 <;> push_cast <;> linarith

private theorem descend {p d : ℤ} {x : K} (pr : p=3) (hx : IsIntegral ℤ x)
    (h : Represents (p*d) x) : Represents d x := by
  obtain ⟨a,b,c,h⟩:=h
  obtain ⟨k,hk⟩:=norm_integer hx
  have scalar (z : ℤ) : Algebra.norm ℚ (z:K)=(z:ℚ)^3 := by
    simpa [elt] using norm_elt (z:ℚ) 0 0
  have q:=congrArg (Algebra.norm ℚ) h
  rw [map_mul,scalar,←hk,norm_elt] at q
  have dz : (p*d)^3*k=det a b c := by unfold det; exact_mod_cast q
  obtain ⟨⟨A,ha⟩,⟨B,hb⟩,⟨C,hc⟩⟩:=ramified_divides pr (a:=a) (b:=b) (c:=c)
    ⟨d^3*k,by linear_combination -dz⟩
  refine ⟨A,B,C,?_⟩
  have nz : (p:K)≠0 := by subst p; norm_num
  apply mul_left_cancel₀ nz
  calc (p:K)*((d:K)*x)=(↑(p*d:ℤ):K)*x := by push_cast; ring
       _=elt a b c := h
       _=(p:K)*elt A B C := by rw [ha,hb,hc]; simp [elt]; ring

theorem integral_coordinates {x : K} (hx : IsIntegral ℤ x) : ∃ a b c : ℤ, x=elt a b c := by
  have h3:=descend (p:=3) (d:=3) rfl hx (initial hx)
  simpa [Represents] using descend (p:=3) (d:=1) rfl hx h3

end

end A227864.NormThreeCubic

/-! Integer coordinates, norms, and multiplication in the full cubic ring of integers. -/

namespace A227864.NormThreeCubic

open NumberField Module
open scoped NumberField

noncomputable section

abbrev O := 𝓞 K
def root : O := ⟨r,integral_r⟩

theorem root_cube : root^3=3 := by
  apply Subtype.ext
  exact cube

def E (a b c : ℤ) : O := (a:O)+(b:O)*root+(c:O)*root^2

theorem coe_E (a b c : ℤ) : (↑(E a b c):K)=elt a b c := by
  change (a:K)+(b:K)*r+(c:K)*r^2=elt a b c
  simp [elt]

theorem exists_E (x : O) : ∃ a b c : ℤ, x=E a b c := by
  obtain ⟨a,b,c,h⟩:=integral_coordinates x.2
  exact ⟨a,b,c,Subtype.ext (h.trans (coe_E ..).symm)⟩

theorem E_inj {a b c d e f : ℤ} (h : E a b c=E d e f) : a=d ∧ b=e ∧ c=f := by
  have eq:=congrArg (fun x : O => (x:K)) h
  simp only [coe_E] at eq
  have component (i : Fin 3) := congrArg (fun x : K => basis.repr x i) eq
  have e0:=component 0
  have e1:=component 1
  have e2:=component 2
  simpa [coord] using And.intro e0 (And.intro e1 e2)

theorem E_mul (a b c d e f : ℤ) : E a b c*E d e f=
    E (a*d+3*(b*f+c*e)) (a*e+b*d+3*c*f) (a*f+b*e+c*d) := by
  unfold E
  push_cast
  linear_combination ((b:O)*f+c*e+c*f*root)*root_cube

theorem E_norm (a b c : ℤ) : Algebra.norm ℤ (E a b c)=det a b c := by
  apply Rat.intCast_inj.mp
  rw [Algebra.coe_norm_int,coe_E,norm_elt]
  simp [det]

theorem E_square (a b c : ℤ) : (E a b c)^2=E (a^2+6*b*c) (2*a*b+3*c^2) (b^2+2*a*c) := by
  rw [pow_two,E_mul]
  congr 1 <;> ring

theorem E_neg (a b c : ℤ) : -E a b c=E (-a) (-b) (-c) := by
  simp [E]
  ring

end

end A227864.NormThreeCubic

/-! Discriminant, unit rank, and the Minkowski bound of Q(∛3). -/

namespace A227864.NormThreeCubic

open NumberField Module InfinitePlace
open scoped NumberField Real

noncomputable section

theorem dimension : finrank ℚ K=3 := by simpa using finrank_eq_card_basis basis

private theorem discr_basis : Algebra.discr ℚ basis= -243 := by
  have t0 : Algebra.trace ℚ K 1=3 := by simpa [elt] using trace_elt 1 0 0
  have t1 : Algebra.trace ℚ K r=0 := by simpa [elt] using trace_elt 0 1 0
  have t2 : Algebra.trace ℚ K (r^2)=0 := by simpa [elt] using trace_elt 0 0 1
  have t3 : Algebra.trace ℚ K (r^3)=9 := by
    rw [cube]
    have h:=trace_elt 3 0 0
    norm_num [elt] at h
    exact h
  have t4 : Algebra.trace ℚ K (r^4)=0 := by
    rw [show r^4=3*r by rw [←cube]; ring]
    simpa [elt] using trace_elt 0 3 0
  have mat : Algebra.traceMatrix ℚ basis=!![3,0,0;0,0,9;0,9,0] := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,basis_pow,basis_pow,←pow_add]
    fin_cases i <;> fin_cases j <;> norm_num [t0,t1,t2,t3,t4]
  rw [Algebra.discr_def,mat,Matrix.det_fin_three]
  norm_num
  change (3:ℚ)*9*9=243
  norm_num

theorem discriminant : NumberField.discr K= -243 := by
  apply Rat.intCast_inj.mp
  rw [NumberField.coe_discr]
  norm_num only [Int.cast_neg,Int.cast_ofNat]
  refine (Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral K (b:=integralBasis K) (b':=basis) ?_ ?_).trans discr_basis
  · intro i j
    rw [Module.Basis.toMatrix_apply]
    let z : O := ⟨basis j,by rw [basis_pow]; exact integral_r.pow _⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap O K z) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  · intro i j
    rw [Module.Basis.toMatrix_apply,NumberField.integralBasis_apply]
    obtain ⟨a,b,c,h⟩:=exists_E (RingOfIntegers.basis K j)
    rw [h]
    change IsIntegral ℤ (basis.repr (↑(E a b c):K) i)
    rw [coe_E,coord]
    fin_cases i <;> exact isIntegral_algebraMap

theorem complex_places : nrComplexPlaces K=1 := by
  have h:=card_add_two_mul_card_eq_rank K
  rw [dimension] at h
  have sign:=NumberField.sign_discr K
  rw [discriminant] at sign
  by_contra ne
  have zero : nrComplexPlaces K=0 := by omega
  rw [zero,pow_zero,show (-243:ℤ).sign= -1 by decide] at sign
  omega

theorem unit_rank : NumberField.Units.rank K=1 := by
  have h:=card_add_two_mul_card_eq_rank K
  rw [complex_places,dimension] at h
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,complex_places]
  omega

theorem minkowski : ⌊(4/Real.pi)^nrComplexPlaces K*
    ((finrank ℚ K).factorial/(finrank ℚ K:ℝ)^(finrank ℚ K)*Real.sqrt |(NumberField.discr K:ℝ)|)⌋₊≤4 := by
  rw [dimension,complex_places,discriminant]
  norm_num
  have bound : Real.sqrt 243 < 16 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤243),Real.sqrt_nonneg 243]
  apply Nat.lt_succ_iff.mp
  apply (Nat.floor_lt (by positivity)).2
  have pi:=Real.pi_gt_d2
  have pp:=Real.pi_pos
  field_simp
  norm_num [Nat.succ_eq_add_one]
  nlinarith

end

end A227864.NormThreeCubic

/-! All prime ideals up to the Minkowski bound are principal. -/

namespace A227864.NormThreeCubic

open NumberField Ideal Module
open scoped NumberField nonZeroDivisors

noncomputable section

private theorem principal_of_generator {a b c : ℤ} {P : Ideal O} (hp : P.IsPrime)
    (norm : (det a b c).natAbs.Prime) (h : E a b c∈P) : Submodule.IsPrincipal P := by
  let J:=Ideal.span ({E a b c}:Set O)
  have prime : J.absNorm.Prime := by simpa [J,Ideal.absNorm_span_singleton,E_norm] using norm
  have jp:=Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr prime)
  have nz : J≠⊥ := by intro zero; rw [zero,Ideal.absNorm_bot] at prime; exact Nat.not_prime_zero prime
  have eq := (jp.isMaximal nz).eq_of_le hp.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr h)
  rw [←eq]
  exact ⟨E a b c,rfl⟩

private theorem two {P : Ideal O} [P.IsMaximal] (h : (2:O)∈P) (small : P.absNorm≤4) :
    Submodule.IsPrincipal P := by
  let hp:=Ideal.IsMaximal.isPrime (inferInstance : P.IsMaximal)
  have fac : E (-1) 1 0*E 1 1 1=2 := by
    rw [E_mul]
    norm_num
    simp [E]
  rw [←fac] at h
  rcases hp.mem_or_mem h with lin|quad
  · exact principal_of_generator hp (by decide) lin
  let J:=Ideal.span ({E 1 1 1}:Set O)
  have nf : J.absNorm=4 := by rw [Ideal.absNorm_span_singleton,E_norm]; decide
  obtain ⟨I,hi⟩:=Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr quad : J≤P)
  have abs:=congrArg Ideal.absNorm hi
  rw [map_mul,nf] at abs
  have nonone : P.absNorm≠1:=Ideal.absNorm_eq_one_iff.not.mpr hp.ne_top
  have dn : P.absNorm∣4:=⟨_,abs⟩
  have cases : P.absNorm=2 ∨ P.absNorm=4 := by
    have opts : ∀ a : Fin 5, a.val∣4 → a.val≠1 → a.val=2 ∨ a.val=4 := by decide
    exact opts ⟨_,by omega⟩ dn nonone
  rcases cases with n|n
  · let : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by omega)
    let := Fintype.ofFinite (O ⧸ P)
    let := Ideal.Quotient.field P
    have card : Fintype.card (O ⧸ P)=2 := by
      rwa [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card] at n
    let f:=Ideal.Quotient.mk P
    have two : (2:O ⧸ P)=0 := by
      have memb : (2:O)∈P := by rw [←fac]; exact P.mul_mem_left _ quad
      have zero : f (2:O)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr memb
      rwa [map_ofNat] at zero
    let z:=f root
    have cube : z^3=1 := by
      have h:=congrArg f root_cube
      change f (root^3)=f 3 at h
      rw [map_pow,map_ofNat] at h
      change (f root)^3=1
      linear_combination h+two
    have nz : z≠0 := by intro e; simp [e] at cube
    have one:=FiniteField.pow_card_sub_one_eq_one z nz
    rw [card] at one
    have one' : z=1 := by simpa using one
    apply principal_of_generator (a:= -1) (b:=1) (c:=0) hp (by decide)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [E,z,f,sub_eq_add_neg,add_comm] using sub_eq_zero.mpr one'
  · rw [n] at abs
    have i1 : I.absNorm=1 := by omega
    rw [Ideal.absNorm_eq_one_iff.mp i1,mul_top] at hi
    exact ⟨E 1 1 1,hi.symm⟩

instance principal : IsPrincipalIdealRing O := by
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hp bound
  let P:=(I:Ideal O)
  have small : P.absNorm≤4 := (Nat.le_floor bound).trans minkowski
  let : P.IsMaximal := hp.isMaximal (nonZeroDivisors.coe_ne_zero I)
  obtain ⟨p,n,np,mem,pp,pn⟩:=Ideal.exists_prime_and_absNorm_eq_pow P
  have le : p≤4 := (le_self_pow₀ pp.one_le (by omega : n≠0)).trans (pn ▸ small)
  have ps : p=2 ∨ p=3 := by interval_cases p <;> norm_num at *
  rcases ps with rfl|rfl
  · exact two mem small
  · apply principal_of_generator (a:=0) (b:=1) (c:=0) hp (by decide)
    apply hp.mem_of_pow_mem 3
    simpa [E,root_cube] using mem

end

end A227864.NormThreeCubic

/-! The two unit square classes up to sign in Q(∛3). -/

namespace A227864.NormThreeCubic

open NumberField
open scoped NumberField

noncomputable section

def epsilon : Oˣ := Units.mkOfMulEqOne (E (-2) 0 1) (E 4 3 2) (by
  rw [E_mul]
  norm_num
  simp [E])

private theorem nonsquare_mod_five {s t q : ℤ}
    (non : ∀ z : ZMod 5, z^2≠(s:ZMod 5)+2*t+4*q) (x : O) : E s t q≠x^2 := by
  obtain ⟨a,b,c,rfl⟩:=exists_E x
  intro eq
  rw [E_square] at eq
  obtain ⟨h1,h2,h3⟩:=E_inj eq
  have sum : s+2*t+4*q=(a+2*b+4*c)^2-5*(2*b*c+2*c^2) := by rw [h1,h2,h3]; ring
  have h:=congrArg (fun i : ℤ => (i:ZMod 5)) sum
  push_cast at h
  exact non _ (by simpa [show (5:ZMod 5)=0 by decide] using h.symm)

theorem epsilon_nonsquare (x : O) : (epsilon:O)≠x^2 ∧ (epsilon:O)≠ -(x^2) := by
  constructor
  · exact nonsquare_mod_five (s:= -2) (t:=0) (q:=1) (by decide) x
  · intro h
    change E (-2) 0 1= -(x^2) at h
    have H:=congrArg Neg.neg h
    rw [E_neg,neg_neg] at H
    exact nonsquare_mod_five (s:=2) (t:=0) (q:= -1) (by decide) x (by simpa using H)

private theorem generator : ∃ g : Oˣ, ∀ x : Oˣ, ∃ n : ℤ, x=g^n ∨ x= -(g^n) := by
  classical
  have rank:=unit_rank
  let i : Fin (NumberField.Units.rank K):=⟨0,by omega⟩
  refine ⟨NumberField.Units.fundSystem K i,?_⟩
  intro x
  obtain ⟨⟨t,f⟩,eq⟩:=(NumberField.Units.exist_unique_eq_mul_prod K x).exists
  have prod : ∏ j, (NumberField.Units.fundSystem K j)^(f j)=(NumberField.Units.fundSystem K i)^(f i) := by
    apply Finset.prod_eq_single i
    · intro j _ ne
      exact (ne (Fin.ext (by have := j.isLt; dsimp [i]; omega))).elim
    · simp
  change x=(t:Oˣ)*∏ j, (NumberField.Units.fundSystem K j)^(f j) at eq
  rw [prod] at eq
  refine ⟨f i,?_⟩
  rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank (K:=K)
    (by rw [dimension]; decide) t with ht|ht <;> simp [ht] at eq <;> tauto

private theorem twice (g : Oˣ) (a : ℤ) : g^(2*a)=(g^a)^2 := by
  rw [two_mul,zpow_add,pow_two]

theorem unit_classes (x : Oˣ) :
    (∃ z : Oˣ, x=z^2 ∨ x= -(z^2)) ∨ (∃ z : Oˣ, x=epsilon*z^2 ∨ x= -(epsilon*z^2)) := by
  obtain ⟨g,gen⟩:=generator
  obtain ⟨l,he⟩:=gen epsilon
  have odd : Odd l := by
    by_contra! h
    obtain ⟨k,hk⟩:=(Int.not_odd_iff_even.mp h).two_dvd
    rw [hk,twice] at he
    obtain ⟨p,q⟩:=epsilon_nonsquare (↑(g^k):O)
    rcases he with h|h
    · exact p (congrArg Units.val h)
    · exact q (congrArg Units.val h)
  obtain ⟨k,hx⟩:=gen x
  rcases Int.even_or_odd k with ek|ok
  · obtain ⟨a,ha⟩:=ek.two_dvd
    exact Or.inl ⟨g^a,by simpa [ha,twice] using hx⟩
  · obtain ⟨a,ha⟩:=ok
    obtain ⟨b,hb⟩:=odd
    have form : k=l+2*(a-b) := by omega
    rw [form,zpow_add,twice] at hx
    refine Or.inr ⟨g^(a-b),?_⟩
    rcases he with he|he <;> rcases hx with hx|hx <;> simp [he,hx]

end

end A227864.NormThreeCubic

/-! Extracting a square in Q(∛3) from 3y³=2x²+1. -/

namespace A227864.NormThreeCubic

noncomputable section

def pi : O := root-1
private def lam : O := root^2+root+1
private def A (k : ℤ) : O := 1+root*lam*(k:O)
private def B (k : ℤ) : O := 1+pi*(k:O)*(root^2*(2*k+2)+root)

private theorem cancel_two : pi*lam=2 := by unfold pi lam; linear_combination root_cube

private theorem left_factor (k : ℤ) : pi*A k=root*(2*k+1)-1 := by
  unfold A
  have v : pi=root-1 := rfl
  linear_combination (root*(k:O))*cancel_two+v

private theorem right_factor (k : ℤ) : lam*B k=root^2*(2*k+1)^2+root*(2*k+1)+1 := by
  unfold B
  have v : lam=root^2+root+1 := rfl
  linear_combination ((k:O)*(root^2*(2*k+2)+root))*cancel_two+v

private theorem product {x k : ℤ} (eq : 3*(2*k+1)^3=2*x^2+1) : A k*B k=(x:O)^2 := by
  have h:=congrArg (fun n:ℤ => (n:O)) eq
  push_cast at h
  apply mul_left_cancel₀ (by norm_num : (2:O)≠0)
  calc 2*(A k*B k)=(pi*A k)*(lam*B k) := by rw [←cancel_two]; ring
       _=2*(x:O)^2 := by
         rw [left_factor,right_factor]
         linear_combination h+(2*(k:O)+1)^3*root_cube

private theorem coprime {x k : ℤ} (eq : 3*(2*k+1)^3=2*x^2+1) : IsCoprime (A k) (B k) := by
  have elim : ¬(3:ℤ)∣x := by
    rintro ⟨q,rfl⟩
    have d : (3:ℤ)∣1 := ⟨(2*k+1)^3-6*q^2,by linear_combination -eq⟩
    norm_num at d
  have p : IsCoprime (3:ℤ) x := (Prime.coprime_iff_not_dvd (by norm_num : Prime (3:ℤ))).mpr elim
  obtain ⟨i,j,bez⟩:=(show IsCoprime (x^2) (3:ℤ) from p.symm.pow_left)
  have id:=congrArg (fun n:ℤ => (n:O)) bez
  push_cast at id
  have mix : lam*B k-(root*(2*k+1)+2)*(pi*A k)=3 := by rw [left_factor,right_factor]; ring
  refine ⟨(i:O)*B k-(j:O)*(root*(2*k+1)+2)*pi,(j:O)*lam,?_⟩
  linear_combination id+(i:O)*(product eq)+(j:O)*mix

private theorem pi_E : pi=E (-1) 1 0 := by simp [pi,E,sub_eq_add_neg,add_comm]

private theorem oriented {x y : ℤ} (eq : 3*y^3=2*x^2+1) {e z : O} (ne : Algebra.norm ℤ e=1)
    (h : root*(y:O)-1=(pi*e)*z^2 ∨ root*(y:O)-1= -((pi*e)*z^2)) :
    root*(y:O)-1=(pi*e)*z^2 := by
  rcases h with h|h
  · exact h
  have nz : x≠0 := by intro ex; rw [ex] at eq; have : (3:ℤ)∣1 := ⟨y^3,by linarith⟩; norm_num at this
  have lhs : root*(y:O)-1=E (-1) y 0 := by simp [E]; ring
  have pnorm : Algebra.norm ℤ pi=2 := by rw [pi_E,E_norm]; decide
  have neg : Algebra.norm ℤ (-1:O)= -1 := by rw [show (-1:O)=E (-1) 0 0 by simp [E],E_norm]; decide
  rw [lhs,show -((pi*e)*z^2)=(-1:O)*((pi*e)*z^2) by ring] at h
  have N:=congrArg (Algebra.norm ℤ) h
  simp only [E_norm,det,map_mul,map_pow,pnorm,ne,neg] at N
  nlinarith only [N,eq,sq_pos_of_ne_zero nz,sq_nonneg (Algebra.norm ℤ z)]

theorem lift {x y : ℤ} (eq : 3*y^3=2*x^2+1) :
    (∃ z : O, root*(y:O)-1=pi*z^2) ∨ (∃ z : O, root*(y:O)-1=(pi*(epsilon:O))*z^2) := by
  have parity:=congrArg (fun n:ℤ => (n:ZMod 2)) eq
  push_cast at parity
  have yo : y%2=1 := by
    have z : (y:ZMod 2)=1 := (by decide : ∀ a b : ZMod 2, 3*a^3=2*b^2+1 → a=1) _ _ parity
    exact (ZMod.intCast_eq_intCast_iff y 1 2).mp (by simpa using z)
  let k:=(y-1)/2
  have ys : y=2*k+1 := by dsimp [k]; omega
  have eq':3*(2*k+1)^3=2*x^2+1 := ys ▸ eq
  obtain ⟨z,u,hu⟩:=exists_associated_pow_of_mul_eq_pow' (coprime eq') (product eq')
  obtain ⟨e,choice,w,he⟩ : ∃ e : O, (e=1 ∨ e=(epsilon:O)) ∧
      ∃ w : O, (u:O)=e*w^2 ∨ (u:O)= -(e*w^2) := by
    rcases unit_classes u with ⟨w,h|h⟩|⟨w,h|h⟩
    · exact ⟨1,Or.inl rfl,w,Or.inl (by simp [h])⟩
    · exact ⟨1,Or.inl rfl,w,Or.inr (by simp [h])⟩
    · exact ⟨epsilon,Or.inr rfl,w,Or.inl (congrArg Units.val h)⟩
    · exact ⟨epsilon,Or.inr rfl,w,Or.inr (congrArg Units.val h)⟩
  have ne : Algebra.norm ℤ e=1 := by
    rcases choice with rfl|rfl
    · exact map_one _
    · change Algebra.norm ℤ (E (-2) 0 1)=1
      rw [E_norm]; decide
  have H : root*(y:O)-1=(pi*e)*(z*w)^2 := by
    apply oriented eq ne
    rw [ys,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,←left_factor,←hu]
    rcases he with h|h <;> rw [h]
    · left; ring
    · right; ring
  rcases choice with rfl|rfl
  · exact Or.inl ⟨z*w,by simpa using H⟩
  · exact Or.inr ⟨z*w,H⟩

end

end A227864.NormThreeCubic

/-! Arithmetic in the power basis of t⁴−2t³−3t²−2t+7. -/

namespace A227864.ThreeCubeQuartic

structure Coeff (R : Type*) where
  a : R
  b : R
  c : R
  d : R
deriving DecidableEq

namespace Coeff

variable {R S : Type*} [CommRing R] [CommRing S]

def map (f : R →+* S) (v : Coeff R) : Coeff S := ⟨f v.a,f v.b,f v.c,f v.d⟩
def value (v : Coeff R) (t : R) := v.a+v.b*t+v.c*t^2+v.d*t^3

def mul (u v : Coeff R) : Coeff R :=
  let b4:=u.b*v.d+u.c*v.c+u.d*v.b
  let b5:=u.c*v.d+u.d*v.c
  let b6:=u.d*v.d
  ⟨u.a*v.a-7*b4-14*b5-49*b6,
   u.a*v.b+u.b*v.a+2*b4-3*b5,
   u.a*v.c+u.b*v.b+u.c*v.a+3*b4+8*b5+18*b6,
   u.a*v.d+u.b*v.c+u.c*v.b+u.d*v.a+2*b4+7*b5+22*b6⟩

theorem map_mul (f : R →+* S) (u v : Coeff R) : map f (mul u v)=mul (map f u) (map f v) := by
  simp [map,mul,map_ofNat]

theorem value_mul {t : R} (h : t^4-2*t^3-3*t^2-2*t+7=0) (u v : Coeff R) :
    (mul u v).value t=u.value t*v.value t := by
  dsimp [mul,value]
  linear_combination -(u.b*v.d+u.c*v.c+u.d*v.b+(u.c*v.d+u.d*v.c)*(t+2)+u.d*v.d*(t^2+2*t+7))*h

def squares (z : Coeff R) : ℕ → Coeff R
  | 0 => z
  | n+1 => let a:=squares z n; mul a a

def power624 (z : Coeff R) : Coeff R :=
  let a:=squares z 4
  let b:=mul a a
  let c:=mul b b
  mul (mul (mul (squares c 3) c) b) a

theorem map_squares (f : R →+* S) (z : Coeff R) (n : ℕ) :
    map f (squares z n)=squares (map f z) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [squares,map_mul,ih]

theorem map_power624 (f : R →+* S) (z : Coeff R) : map f (power624 z)=power624 (map f z) := by
  simp only [power624,map_mul,map_squares]

theorem value_squares {t : R} (h : t^4-2*t^3-3*t^2-2*t+7=0) (z : Coeff R) (n : ℕ) :
    (squares z n).value t=(z.value t)^(2^n) := by
  induction n with
  | zero => simp [squares]
  | succ n ih => simp only [squares,value_mul h,ih,pow_succ 2 n,pow_mul,pow_two]

theorem value_power624 {t : R} (h : t^4-2*t^3-3*t^2-2*t+7=0) (z : Coeff R) :
    (power624 z).value t=(z.value t)^624 := by
  simp only [power624,value_mul h,value_squares h]
  ring

def initial (n m : R) : Coeff R := ⟨n+6*m,3*m,m,-m⟩
def form (n m : R) := n^4+8*n^3*m-12*n^2*m^2-16*n*m^3-44*m^4

theorem finite_rows : ∀ n m : ZMod 25, form n m=1 → m.val%5≠0 →
    let v:=power624 (initial n m)
    v.a.val%5=1 ∧ v.b.val%5=0 ∧ v.c.val%5=0 ∧ v.d.val%5=0 ∧ v.b≠v.d := by
  decide +kernel

end Coeff

end A227864.ThreeCubeQuartic

/-! The untwisted square class reduces to one quartic norm equation. -/

namespace A227864.NormThreeCubeConic

open ThreeCubeQuartic

def c0 (u h k : ℤ) := u^2+6*h*k
def c1 (u h k : ℤ) := 2*u*h+3*k^2
def c2 (u h k : ℤ) := h^2+2*u*k

theorem twisted {u h k : ℤ} (a : 5*c0 u h k-3*c1 u h k-6*c2 u h k= -1)
    (b : -c0 u h k-2*c1 u h k+5*c2 u h k=0) : False := by
  have A:=congrArg (fun z:ℤ => (z:ZMod 8)) a
  have B:=congrArg (fun z:ℤ => (z:ZMod 8)) b
  simp only [c0,c1,c2,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_ofNat,Int.cast_zero,Int.cast_one] at A B
  exact (by decide +kernel : ∀ u h k : ZMod 8,
    5*(u^2+6*h*k)-3*(2*u*h+3*k^2)-6*(h^2+2*u*k)= -1 →
    -(u^2+6*h*k)-2*(2*u*h+3*k^2)+5*(h^2+2*u*k)≠0) _ _ _ A B

private theorem positive_square {P Q s : ℤ} (pos : 0<P)
    (cop : IsCoprime P Q) (eq : P*Q=s^2) : ∃ m : ℤ, P=m^2 := by
  obtain ⟨m,u,hu⟩:=exists_associated_pow_of_mul_eq_pow' cop eq
  rcases Int.isUnit_iff.mp u.isUnit with h|h <;> rw [h] at hu
  · exact ⟨m,by simpa using hu.symm⟩
  · simp only [mul_neg,mul_one] at hu
    nlinarith only [pos,hu,sq_nonneg m]

private theorem branch {u h k : ℤ} (pos : 0<h-k)
    (scalar : c0 u h k-3*c2 u h k=1) (conic : c1 u h k=c2 u h k) :
    ∃ n m : ℤ, m≠0 ∧ Coeff.form n m=1 := by
  simp only [c0,c1,c2] at scalar conic
  have S:=congrArg (fun z:ℤ => (z:ZMod 8)) scalar
  have C:=congrArg (fun z:ℤ => (z:ZMod 8)) conic
  push_cast at S C
  obtain ⟨H,K,U⟩:=(by decide +kernel : ∀ u h k : ZMod 8,
    u^2+6*h*k-3*(h^2+2*u*k)=1 → 2*u*h+3*k^2=h^2+2*u*k →
    (((h-k).val:ℤ)%4=0 ∧ (k.val:ℤ)%2=0 ∧ (u.val:ℤ)%2=1)) _ _ _ S C
  rw [←Int.cast_sub,ZMod.val_intCast] at H
  rw [ZMod.val_intCast] at K U
  let P:=(h-k)/4
  let s:=k/2
  let Q:=2*P+2*s-u
  have hP : 0<P := by dsimp [P]; omega
  have hr : h=4*P+2*s := by dsimp [P,s]; omega
  have kr : k=2*s := by dsimp [s]; omega
  have ur : u=2*P+2*s-Q := by dsimp [Q]; ring
  have Qodd : Q%2=1 := by dsimp [Q]; omega
  rw [hr,kr,ur] at scalar conic
  have prod : P*Q=s^2 := by linarith only [conic]
  have hQ : 0<Q := by
    by_contra! fail
    have neg:=mul_neg_of_pos_of_neg hP (by omega : Q<0)
    nlinarith only [neg,prod,sq_nonneg s]
  have F : Q^2+8*Q*s-12*P*Q-16*P*s-44*P^2=1 := by
    linear_combination scalar-8*prod
  have cop : IsCoprime P Q := ⟨-12*Q-16*s-44*P,Q+8*s,by linear_combination F⟩
  obtain ⟨m,hm⟩:=positive_square hP cop prod
  obtain ⟨n,hn⟩:=positive_square hQ cop.symm (by rwa [mul_comm] at prod)
  have squares : (m*n)^2=s^2 := by rw [mul_pow,←hm,←hn,prod]
  have nz : m≠0 := by rintro rfl; simp [hm] at hP
  rw [hm,hn] at F
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with good|neg
  · exact ⟨n,m,nz,by unfold Coeff.form; rw [←good] at F; linear_combination F⟩
  · refine ⟨-n,m,nz,?_⟩
    unfold Coeff.form
    have s' : s= -(m*n) := by omega
    rw [s'] at F
    linear_combination F

theorem untwisted {u h k y : ℤ} (scalar : c0 u h k-3*c2 u h k=1) (conic : c1 u h k=c2 u h k)
    (linear : c0 u h k-c1 u h k=y) (quartic : ∀ n m : ℤ, Coeff.form n m=1 → m=0) :
    y=1 := by
  rcases lt_trichotomy 0 (h-k) with pos|zero|neg
  · obtain ⟨n,m,nz,eq⟩:=branch pos scalar conic
    exact (nz (quartic _ _ eq)).elim
  · have hk : h=k := by omega
    rw [hk] at scalar conic linear
    simp only [c0,c1,c2] at scalar conic linear
    have K : k=0 := by nlinarith only [conic,sq_nonneg k]
    rw [K] at scalar linear
    linarith only [scalar,linear]
  · have scalar' : c0 (-u) (-h) (-k)-3*c2 (-u) (-h) (-k)=1 := by
      simp only [c0,c2] at scalar ⊢; linear_combination scalar
    have conic' : c1 (-u) (-h) (-k)=c2 (-u) (-h) (-k) := by
      simp only [c1,c2] at conic ⊢; linear_combination conic
    obtain ⟨n,m,nz,eq⟩:=branch (by omega : 0< -h- -k) scalar' conic'
    exact (nz (quartic _ _ eq)).elim

end A227864.NormThreeCubeConic

/-! The quartic field for the cube complement of norm three. -/

namespace A227864.ThreeCubeQuartic

open Polynomial
open scoped Polynomial

noncomputable section

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def poly (R : Type*) [CommRing R] : R[X] := X^4-2*X^3-3*X^2-2*X+7

theorem monic (R : Type*) [CommRing R] [Nontrivial R] : (poly R).Monic := by
  unfold poly
  monicity!

theorem degree_four (R : Type*) [CommRing R] [Nontrivial R] : (poly R).natDegree=4 := by
  unfold poly
  compute_degree!

private theorem irreducible_five : Irreducible (poly (ZMod 5)) := by
  have h1 : poly (ZMod 5) ≠ 1 := by
    intro h
    have := degree_four (ZMod 5)
    simp [h] at this
  apply ((monic _).irreducible_iff_lt_natDegree_lt h1).mpr
  intro g hg degrees divisor
  rw [Finset.mem_Ioc,degree_four] at degrees
  rcases (show g.natDegree=1 ∨ g.natDegree=2 by omega) with d|d
  · let a := g.coeff 0
    have root : g.IsRoot (-a) := by
      rw [hg.eq_X_add_C d]
      simp [Polynomial.IsRoot,a]
    have h := root.dvd divisor
    have nonzero : ∀ t : ZMod 5, t^4-2*t^3-3*t^2-2*t+7 ≠ 0 := by decide
    exact nonzero (-a) (by simpa [IsRoot,poly] using h)
  · let a := g.coeff 1
    let b := g.coeff 0
    have lead : g.coeff 2=1 := d ▸ hg.coeff_natDegree
    have form : g=X^2+C a*X+C b := by
      have h:=g.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
      simpa [Finset.sum_range_succ,lead,a,b,add_comm,add_left_comm,add_assoc] using h
    let A := -a^3-2*a^2+2*a*b+3*a+2*b-2
    let B := b^2-a^2*b-2*a*b+3*b+7
    have remEq : C A*X+C B=poly (ZMod 5)-g*(X^2-(2+C a)*X+(C a^2+2*C a-C b-3)) := by
      rw [form]
      simp [poly,A,B,map_ofNat]
      ring
    have remDvd : g ∣ C A*X+C B := remEq ▸ dvd_sub divisor (dvd_mul_right ..)
    have remZero : C A*X+C B=0 := by
      by_contra h
      have small : (C A*X+C B).natDegree≤1 := by compute_degree
      have := natDegree_le_of_dvd remDvd h
      omega
    have B0 : B=0 := by simpa using congrArg (eval (0:ZMod 5)) remZero
    have A0 : A=0 := by simpa [B0] using congrArg (eval (1:ZMod 5)) remZero
    exact (by decide : ∀ a b : ZMod 5,
      -a^3-2*a^2+2*a*b+3*a+2*b-2=0 → b^2-a^2*b-2*a*b+3*b+7≠0) a b A0 B0

theorem irreducible_int : Irreducible (poly ℤ) := by
  apply Monic.irreducible_of_irreducible_map (φ:=Int.castRingHom (ZMod 5)) _ (monic ℤ)
  simpa [poly] using irreducible_five

theorem irreducible_rat : Irreducible (poly ℚ) := by
  have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (monic ℤ).isPrimitive).mp irreducible_int
  simpa [poly] using h

end

end A227864.ThreeCubeQuartic

/-! A negative trace of a square bounds the rank of the quartic unit group. -/

namespace A227864.ThreeCubeQuartic

open NumberField Polynomial Module
open scoped Polynomial

noncomputable section

instance : Fact (Irreducible (poly ℚ)) := ⟨irreducible_rat⟩

abbrev K := AdjoinRoot (poly ℚ)

def t : K := AdjoinRoot.root (poly ℚ)

theorem relation : t^4-2*t^3-3*t^2-2*t+7=0 := by
  have h := AdjoinRoot.aeval_eq (f:=poly ℚ) (poly ℚ)
  rw [AdjoinRoot.mk_self] at h
  change aeval t ((X:ℚ[X])^4-2*X^3-3*X^2-2*X+7)=0 at h
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X] using h

def basis : Basis (Fin 4) ℚ K :=
  (AdjoinRoot.powerBasis (monic ℚ).ne_zero).basis.reindex (finCongr (degree_four ℚ))

theorem basis_pow (i : Fin 4) : basis i=t^(i:ℕ) := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

def traceElement : K := t^2-3*t

theorem trace_square : Algebra.trace ℚ K (traceElement^2)= -32 := by
  have c0 : traceElement^2*basis 0=(-7:ℚ) • basis 0+(2:ℚ) • basis 1+(12:ℚ) • basis 2+(-4:ℚ) • basis 3 := by
    norm_num [basis_pow,traceElement,Algebra.smul_def]
    linear_combination (1)*relation
  have c1 : traceElement^2*basis 1=(28:ℚ) • basis 0+(-15:ℚ) • basis 1+(-10:ℚ) • basis 2+(4:ℚ) • basis 3 := by
    norm_num [basis_pow,traceElement,Algebra.smul_def]
    linear_combination (t-4)*relation
  have c2 : traceElement^2*basis 2=(-28:ℚ) • basis 0+(36:ℚ) • basis 1+(-3:ℚ) • basis 2+(-2:ℚ) • basis 3 := by
    norm_num [basis_pow,traceElement,Algebra.smul_def]
    linear_combination (t^2-4*t+4)*relation
  have c3 : traceElement^2*basis 3=(14:ℚ) • basis 0+(-32:ℚ) • basis 1+(30:ℚ) • basis 2+(-7:ℚ) • basis 3 := by
    norm_num [basis_pow,traceElement,Algebra.smul_def]
    linear_combination (t^3-4*t^2+4*t-2)*relation
  rw [Algebra.trace_eq_matrix_trace basis,Matrix.trace,Fin.sum_univ_four]
  simp only [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,c0,c1,c2,c3]
  norm_num [Module.Basis.repr_self,Finsupp.single_apply]
  norm_num [show (0:Fin 4)≠1 by decide,
    show (0:Fin 4)≠2 by decide,
    show (0:Fin 4)≠3 by decide,
    show (1:Fin 4)≠0 by decide,
    show (1:Fin 4)≠2 by decide,
    show (1:Fin 4)≠3 by decide,
    show (2:Fin 4)≠0 by decide,
    show (2:Fin 4)≠1 by decide,
    show (2:Fin 4)≠3 by decide,
    show (3:Fin 4)≠0 by decide,
    show (3:Fin 4)≠1 by decide,
    show (3:Fin 4)≠2 by decide]

theorem unit_rank_le_two : NumberField.Units.rank K≤2 := by
  classical
  have nonreal : InfinitePlace.nrComplexPlaces K≠0 := by
    intro zero
    let := NumberField.nrComplexPlaces_eq_zero_iff.mp zero
    have tr := trace_eq_sum_embeddings (K:=ℚ) (L:=K) ℂ (x:=traceElement^2)
    have pos : 0≤∑ σ : K →ₐ[ℚ] ℂ, (σ (traceElement^2)).re := by
      apply Finset.sum_nonneg
      intro σ _
      have real := NumberField.IsTotallyReal.complexEmbedding_isReal σ.toRingHom
      have imag : (σ traceElement).im=0 := Complex.conj_eq_iff_im.mp (RingHom.congr_fun real traceElement)
      simpa [map_pow,pow_two,Complex.mul_re,imag] using sq_nonneg (σ traceElement).re
    have eq := congrArg Complex.re tr
    rw [trace_square] at eq
    simp at eq
    simp only [map_pow] at pos
    linarith
  have dim : Module.finrank ℚ K=4 := by simpa using Module.finrank_eq_card_basis basis
  have places:=InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [NumberField.Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

end

end A227864.ThreeCubeQuartic

/-! The integral power basis used to examine the units modulo powers of five. -/

namespace A227864.ThreeCubeQuartic

open Polynomial NumberField Module
open scoped Polynomial NumberField

noncomputable section

abbrev Order := AdjoinRoot (poly ℤ)
def theta : Order := AdjoinRoot.root (poly ℤ)

def toField : Order →+* K := AdjoinRoot.map (algebraMap ℤ ℚ) (poly ℤ) (poly ℚ)
  (by simp [poly])

theorem toField_injective : Function.Injective toField := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    unfold toField AdjoinRoot.map at h
    rw [AdjoinRoot.lift_mk,←Polynomial.eval₂_map,←AdjoinRoot.algebraMap_eq,
      ←aeval_def,AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero] at h
    apply AdjoinRoot.mk_eq_zero.mpr
    apply (monic ℤ).isPrimitive.dvd_of_fraction_map_dvd_fraction_map (K:=ℚ)
    simpa [poly] using h

instance : IsDomain Order := toField_injective.isDomain toField

def toIntegers : Order →+* 𝓞 K := RingHom.codRestrict toField (integralClosure ℤ K) fun x => by
  let : Module.Finite ℤ Order := (monic ℤ).finite_adjoinRoot
  exact (Algebra.IsIntegral.isIntegral (R:=ℤ) x).map toField.toIntAlgHom

theorem toIntegers_injective : Function.Injective toIntegers :=
  fun _ _ h => toField_injective (congrArg Subtype.val h)

theorem order_relation : theta^4-2*theta^3-3*theta^2-2*theta+7=0 := by
  apply toField_injective
  simpa [toField,theta,t,map_ofNat] using relation

def intBasis : Basis (Fin 4) ℤ Order :=
  (AdjoinRoot.powerBasis' (monic ℤ)).basis.reindex (finCongr (degree_four ℤ))

theorem intBasis_pow (i : Fin 4) : intBasis i=theta^(i:ℕ) := by
  rw [intBasis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

theorem fifth_root {x : Order} (h : x^5=1) : x=1 := by
  have factor : (x-1)*(x^4+x^3+x^2+x+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp factor with one|miss
  · exact sub_eq_zero.mp one
  · let f : Order →+* ZMod 7 := AdjoinRoot.lift (Int.castRingHom _) 0 (by
      simp [poly,show (7:ZMod 7)=0 by decide])
    have v:=congrArg f miss
    push_cast at v
    exact ((by decide : ∀ a : ZMod 7, a^4+a^3+a^2+a+1≠0) (f x) (by simpa using v)).elim

end

end A227864.ThreeCubeQuartic

/-! Leading nonscalar terms modulo successive powers of five in a commutative ring. -/

namespace A227864.FiveAdic

variable {R : Type*} [CommRing R]

def Near (D : ℤ) (x r : R) : Prop :=
  ∃ a : ℤ, ∃ w : R, x=1+5*(a:R)+(D:R)*(r+5*w)

theorem Near.mul {D : ℤ} {x y r s : R} (five : 5∣D) (hx : Near D x r) (hy : Near D y s) :
    Near D (x*y) (r+s) := by
  obtain ⟨a,z,hx⟩:=hx
  obtain ⟨b,w,hy⟩:=hy
  obtain ⟨k,hk⟩:=five
  refine ⟨a+b+5*a*b,b*r+a*s+(1+5*b)*z+(1+5*a)*w+k*(r+5*z)*(s+5*w),?_⟩
  rw [hx,hy,hk]
  push_cast
  ring

theorem Near.pow {D : ℤ} {x r : R} (five : 5∣D) (h : Near D x r) (n : ℕ) :
    Near D (x^n) ((n:R)*r) := by
  induction n with
  | zero => exact ⟨0,0,by simp⟩
  | succ n ih => simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul five h

theorem Near.fifth {D : ℤ} {x r : R} (five : 5∣D) (h : Near D x r) :
    Near (5*D) (x^5) r := by
  obtain ⟨a,z,hx⟩:=h
  obtain ⟨k,hk⟩:=five
  let c:ℤ:=1+5*a
  let w:=r+5*z
  refine ⟨a*(c^4+c^3+c^2+c+1),
    a*((c:R)^3+c^2+c+1)*r+(c:R)^4*z+2*k*c^3*w^2+10*k^2*c^2*w^3+
    25*k^3*c*w^4+25*k^4*w^5,?_⟩
  rw [hx,hk]
  dsimp [c,w]
  push_cast
  ring

theorem Near.raise {x r : R} (h : Near 5 x r) (j : ℕ) :
    Near (5*5^j) (x^(5^j)) r := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have f:=ih.fifth (dvd_mul_right ..)
    rw [pow_succ (5:ℤ),pow_succ (5:ℕ),pow_mul]
    simpa only [show 5*(5*(5:ℤ)^j)=5*(5^j*5) by ring] using f

theorem Near.scalar {D : ℤ} {x r s : R} (hr : Near D x r) (hs : Near D x s) :
    ∃ k : ℤ, ∃ z : R, (k:R)=(D:R)*(r-s+5*z) := by
  obtain ⟨a,v,hr⟩:=hr
  obtain ⟨b,w,hs⟩:=hs
  exact ⟨5*(b-a),v-w,by push_cast; linear_combination hr-hs⟩

end A227864.FiveAdic

/-! Three independent leading directions would exceed the quartic unit rank. -/

namespace A227864.ThreeCubeQuartic

open FiveAdic NumberField Module
open scoped NumberField

noncomputable section

def IndependentDirections (r s t : Order) : Prop :=
  ∀ D a b c k : ℤ, D≠0 → ∀ z : Order,
    (k:Order)=D*((a:Order)*r+(b:Order)*s+(c:Order)*t+5*z) → 5∣a ∧ 5∣b ∧ 5∣c

private theorem transfer (g : Orderˣ) (a : ℤ) : g^a*g^(-a).toNat=g^a.toNat := by
  rw [←zpow_natCast,←zpow_add,←zpow_natCast]
  congr 1
  omega

private theorem divisible {D : ℤ} {u v w : Orderˣ} {r s t : Order} (nz : D≠0) (five : 5∣D)
    (hu : Near D (u:Order) r) (hv : Near D (v:Order) s) (hw : Near D (w:Order) t)
    (ind : IndependentDirections r s t) {a b c : ℤ} (rel : u^a*v^b*w^c=1) :
    5∣a ∧ 5∣b ∧ 5∣c := by
  have eq : u^a.toNat*v^b.toNat*w^c.toNat=u^(-a).toNat*v^(-b).toNat*w^(-c).toNat := by
    conv_lhs => rw [←transfer u a,←transfer v b,←transfer w c]
    calc _ = (u^a*v^b*w^c)*(u^(-a).toNat*v^(-b).toNat*w^(-c).toNat) := by ac_rfl
         _ = _ := by rw [rel,one_mul]
  have left:=((hu.pow five a.toNat).mul five (hv.pow five b.toNat)).mul five (hw.pow five c.toNat)
  have right:=((hu.pow five (-a).toNat).mul five (hv.pow five (-b).toNat)).mul five (hw.pow five (-c).toNat)
  have ringEq:=congrArg Units.val eq
  simp only [Units.val_mul,Units.val_pow_eq_pow_val] at ringEq
  rw [ringEq] at left
  obtain ⟨k,z,h⟩:=left.scalar right
  apply ind D a b c k nz z
  have split (i : ℤ) : ((i.toNat:ℕ):Order)-((-i).toNat:Order)=(i:Order) := by
    have h:=congrArg (fun z : ℤ => (z:Order)) (show (i.toNat:ℤ)-((-i).toNat:ℤ)=i by omega)
    simpa only [Int.cast_sub,Int.cast_natCast] using h
  linear_combination h+(D:Order)*r*(split a)+(D:Order)*s*(split b)+(D:Order)*t*(split c)

private theorem relation_zero {D : ℤ} {u v w : Orderˣ} {r s t : Order} (nz : D≠0) (five : 5∣D)
    (hu : Near D (u:Order) r) (hv : Near D (v:Order) s) (hw : Near D (w:Order) t)
    (ind : IndependentDirections r s t) (a b c : ℤ) (rel : u^a*v^b*w^c=1) :
    a=0 ∧ b=0 ∧ c=0 := by
  generalize hs : a.natAbs+b.natAbs+c.natAbs=n
  induction n using Nat.strong_induction_on generalizing a b c with
  | h n ih =>
    by_cases zero : a=0 ∧ b=0 ∧ c=0
    · exact zero
    obtain ⟨⟨i,ai⟩,⟨j,bj⟩,⟨k,ck⟩⟩:=divisible nz five hu hv hw ind rel
    have power (g : Orderˣ) (a : ℤ) : g^(5*a)=(g^a)^5 := by
      rw [mul_comm, zpow_mul, show (5:ℤ)=(5:ℕ) by decide,zpow_natCast]
    have smaller : u^i*v^j*w^k=1 := by
      apply Units.ext
      apply fifth_root
      simpa only [ai,bj,ck,power,←mul_pow,Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val rel
    have lt : i.natAbs+j.natAbs+k.natAbs<n := by
      rw [←hs,ai,bj,ck,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul]
      have nonzero : i.natAbs+j.natAbs+k.natAbs≠0 := by
        intro e
        have i0:=Int.natAbs_eq_zero.mp (show i.natAbs=0 by omega)
        have j0:=Int.natAbs_eq_zero.mp (show j.natAbs=0 by omega)
        have k0:=Int.natAbs_eq_zero.mp (show k.natAbs=0 by omega)
        exact zero ⟨by omega,by omega,by omega⟩
      norm_num
      omega
    obtain ⟨h1,h2,h3⟩:=ih _ lt i j k smaller rfl
    omega

theorem no_three_units {D : ℤ} {u v w : Orderˣ} {r s t : Order} (nz : D≠0) (five : 5∣D)
    (hu : Near D (u:Order) r) (hv : Near D (v:Order) s) (hw : Near D (w:Order) t)
    (ind : IndependentDirections r s t) : False := by
  let f : Orderˣ →* (𝓞 K)ˣ := Units.map toIntegers.toMonoidHom
  have inj : Function.Injective f := Units.map_injective toIntegers_injective
  let B : Fin 3 → Additive ((𝓞 K)ˣ) := ![Additive.ofMul (f u),Additive.ofMul (f v),Additive.ofMul (f w)]
  have independent : LinearIndependent ℤ B := by
    apply Fintype.linearIndependent_iff.mpr
    intro g eq i
    have rel : f (u^(g 0)*v^(g 1)*w^(g 2))=1 := by
      simpa [Fin.sum_univ_three,B,map_mul,map_zpow] using congrArg Additive.toMul eq
    have z:=relation_zero nz five hu hv hw ind (g 0) (g 1) (g 2) (inj (rel.trans (map_one f).symm))
    fin_cases i <;> tauto
  have bound:=independent.fintype_card_le_finrank
  rw [Fintype.card_fin,NumberField.Units.finrank_eq] at bound
  have := unit_rank_le_two
  omega

end

end A227864.ThreeCubeQuartic

/-! The plane of the two known directions in the integral power basis. -/

namespace A227864.ThreeCubeQuartic

open FiveAdic Module

noncomputable section

def E (v : Coeff ℤ) : Order := (v.map (Int.castRingHom Order)).value theta

theorem E_basis (v : Coeff ℤ) : E v =
    v.a • intBasis 0+v.b • intBasis 1+v.c • intBasis 2+v.d • intBasis 3 := by
  simp [E,Coeff.value,Coeff.map,intBasis_pow,zsmul_eq_mul]

theorem coord_E (v : Coeff ℤ) (i : Fin 4) : intBasis.repr (E v) i=![v.a,v.b,v.c,v.d] i := by
  rw [E_basis]
  simp only [map_add,map_zsmul,Finsupp.add_apply,Finsupp.smul_apply,Module.Basis.repr_self_apply]
  fin_cases i <;> norm_num [Fin.ext_iff]

def dirA : Coeff ℤ := ⟨0,0,4,0⟩
def dirB : Coeff ℤ := ⟨0,1,3,1⟩

theorem off_plane {v : Coeff ℤ} (outside : (v.b:ZMod 5)≠v.d) :
    IndependentDirections (E dirA) (E dirB) (E v) := by
  intro D a b c k nz z h
  have eq : k • intBasis 0 = D • (a • E dirA+b • E dirB+c • E v+(5:ℤ) • z) := by
    simpa only [intBasis_pow,Fin.val_zero,pow_zero,zsmul_eq_mul,mul_one,Int.cast_ofNat] using h
  have component (i : Fin 4) (ne : i≠0) :
      a*intBasis.repr (E dirA) i+b*intBasis.repr (E dirB) i+
      c*intBasis.repr (E v) i+5*intBasis.repr z i=0 := by
    have H:=congrArg (fun w : Order => intBasis.repr w i) eq
    simp only [map_add,map_zsmul,Finsupp.add_apply,Finsupp.smul_apply,Module.Basis.repr_self_apply,
      if_neg ne,if_neg ne.symm] at H
    simp only [zsmul_eq_mul,mul_zero] at H
    exact (mul_eq_zero.mp H.symm).resolve_left nz
  have row (i : Fin 4) (ne : i≠0) :
      (a:ZMod 5)*(intBasis.repr (E dirA) i:ℤ)+(b:ZMod 5)*(intBasis.repr (E dirB) i:ℤ)+
        (c:ZMod 5)*(intBasis.repr (E v) i:ℤ)=0 := by
    have H:=congrArg (fun n:ℤ => (n:ZMod 5)) (component i ne)
    push_cast at H
    simpa [show (5:ZMod 5)=0 by decide] using H
  have A:=row 1 (by decide)
  have B:=row 2 (by decide)
  have C:=row 3 (by decide)
  simp [coord_E,dirA,dirB] at A B C
  have Cz : (c:ZMod 5)=0 := by
    have p : (c:ZMod 5)*((v.b:ZMod 5)-v.d)=0 := by linear_combination A-C
    exact (mul_eq_zero.mp p).resolve_right (sub_ne_zero.mpr outside)
  rw [Cz,zero_mul,add_zero] at A
  have Az : (a:ZMod 5)=0 := by
    rw [Cz,A] at B
    simpa [show (4:ZMod 5)≠0 by decide] using B
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp Az,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp A,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp Cz⟩

theorem E_power (v : Coeff ℤ) : E (Coeff.power624 v)=(E v)^624 := by
  unfold E
  rw [Coeff.map_power624,Coeff.value_power624 order_relation]

def divided (v : Coeff ℤ) : Coeff ℤ := ⟨0,v.b/5,v.c/5,v.d/5⟩

theorem near_coeff {v r : Coeff ℤ} (z : r.a=0) (a : v.a%5=1)
    (b : v.b%25=5*(r.b%5)) (c : v.c%25=5*(r.c%5)) (d : v.d%25=5*(r.d%5)) :
    Near 5 (E v) (E r) := by
  let b':=(v.b-5*r.b)/25
  let c':=(v.c-5*r.c)/25
  let d':=(v.d-5*r.d)/25
  have ha : v.a=1+5*((v.a-1)/5) := by omega
  have hb : v.b=5*r.b+25*b' := by dsimp [b']; omega
  have hc : v.c=5*r.c+25*c' := by dsimp [c']; omega
  have hd : v.d=5*r.d+25*d' := by dsimp [d']; omega
  refine ⟨(v.a-1)/5,E ⟨0,b',c',d'⟩,?_⟩
  dsimp [E,Coeff.map,Coeff.value]
  push_cast
  have H1:=congrArg (fun n:ℤ => (n:Order)) ha
  have H2:=congrArg (fun n:ℤ => (n:Order)) hb
  have H3:=congrArg (fun n:ℤ => (n:Order)) hc
  have H4:=congrArg (fun n:ℤ => (n:Order)) hd
  push_cast at H1 H2 H3 H4
  rw [z,Int.cast_zero]
  linear_combination H1+theta*H2+theta^2*H3+theta^3*H4

end

end A227864.ThreeCubeQuartic

/-! The two known units and the quartic unit attached to an integral solution. -/

namespace A227864.ThreeCubeQuartic

open FiveAdic

noncomputable section

def delta : Order := theta^3-theta^2-3*theta-6

theorem delta_relation : delta^4+8*delta^3-12*delta^2-16*delta-44=0 := by
  unfold delta
  linear_combination (theta^8-2*theta^7-7*theta^6-2*theta^5+31*theta^4+56*theta^3-
    16*theta^2-88*theta-116)*order_relation

def U : Orderˣ := Units.mkOfMulEqOne (-theta^2+4*theta-3) (theta^2+2*theta+2)
  (by linear_combination -order_relation)
def V : Orderˣ := Units.mkOfMulEqOne (1-theta) (theta^3-theta^2-4*theta-6)
  (by linear_combination -order_relation)

def W (n m : ℤ) (h : Coeff.form n m=1) : Orderˣ := Units.mkOfMulEqOne ((n:Order)-m*delta)
  ((n:Order)^3+(8+delta)*n^2*m+(-12+8*delta+delta^2)*n*m^2+(-16-12*delta+8*delta^2+delta^3)*m^3)
  (by
    have eq:=congrArg (fun z:ℤ => (z:Order)) h
    unfold Coeff.form at eq
    push_cast at eq
    linear_combination eq-(m:Order)^4*delta_relation)

theorem U_near : Near 5 ((U:Order)^624) (E dirA) := by
  let q : Coeff ℤ:=⟨-3,4,-1,0⟩
  have h : E q=(U:Order) := by dsimp [E,Coeff.map,Coeff.value,q,U]; ring
  rw [←h,←E_power]
  exact near_coeff (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem V_near : Near 5 ((V:Order)^624) (E dirB) := by
  let q : Coeff ℤ:=⟨1,-1,0,0⟩
  have h : E q=(V:Order) := by dsimp [E,Coeff.map,Coeff.value,q,V]; ring
  rw [←h,←E_power]
  exact near_coeff (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem W_initial {n m : ℤ} (h : Coeff.form n m=1) :
    E (Coeff.initial n m)=(W n m h:Order) := by
  change E (Coeff.initial n m)=(n:Order)-m*delta
  dsimp [E,Coeff.value,Coeff.map,Coeff.initial,delta]
  push_cast
  ring

private theorem val_mod (s : ℤ) :
    ((((s:ZMod 25).val%5:ℕ):ℤ))=s%5 := by
  rw [Int.natCast_mod,ZMod.val_intCast]
  omega

theorem W_unit_at_five {n m : ℤ} (h : Coeff.form n m=1) (unit : ¬(5:ℤ)∣m) :
    ∃ r : Coeff ℤ, Near 5 ((W n m h:Order)^624) (E r) ∧ (r.b:ZMod 5)≠r.d := by
  let q:=Coeff.power624 (Coeff.initial n m)
  let f:=Int.castRingHom (ZMod 25)
  have key : Coeff.map f q=Coeff.power624 (Coeff.initial (n:ZMod 25) (m:ZMod 25)) := by
    rw [show q=Coeff.power624 (Coeff.initial n m) by rfl,Coeff.map_power624]
    simp [Coeff.map,Coeff.initial,f,map_ofNat]
  have hf:=congrArg (fun a:ℤ => (a:ZMod 25)) h
  simp only [Coeff.form,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_one] at hf
  have m5:=val_mod m
  have state:=Coeff.finite_rows n m hf (by intro eq; rw [eq] at m5; exact unit (by omega))
  rw [←key] at state
  change (q.a:ZMod 25).val%5=1 ∧ (q.b:ZMod 25).val%5=0 ∧ (q.c:ZMod 25).val%5=0 ∧
    (q.d:ZMod 25).val%5=0 ∧ (q.b:ZMod 25)≠q.d at state
  obtain ⟨ha,hb,hc,hd,ne⟩:=state
  have A:=val_mod q.a
  have B:=val_mod q.b
  have C:=val_mod q.c
  have D:=val_mod q.d
  rw [ha] at A
  rw [hb] at B
  rw [hc] at C
  rw [hd] at D
  refine ⟨divided q,?_,?_⟩
  · rw [←W_initial,←E_power]
    have reduce (x:ℤ) (h:x%5=0) : x%25=5*((x/5)%5) := by omega
    exact near_coeff (v:=q) (r:=divided q) rfl (by omega) (reduce _ (by omega))
      (reduce _ (by omega)) (reduce _ (by omega))
  · intro eq
    apply ne
    apply (ZMod.intCast_eq_intCast_iff' ..).mpr
    change ((q.b/5:ℤ):ZMod 5)=((q.d/5:ℤ):ZMod 5) at eq
    have t:=(ZMod.intCast_eq_intCast_iff' ..).mp eq
    omega

end

end A227864.ThreeCubeQuartic

/-! All integral solutions of the quartic norm equation have second coordinate zero. -/

namespace A227864.ThreeCubeQuartic

open FiveAdic

noncomputable section

private theorem five_part {m : ℤ} (nz : m≠0) :
    ∃ j : ℕ, ∃ h : ℤ, ¬(5:ℤ)∣h ∧ m=5^j*h := by
  obtain ⟨j,q,hq,eq⟩:=Nat.exists_eq_pow_mul_and_not_dvd (show m.natAbs≠0 by simpa using nz) 5 (by decide)
  have notQ : ¬(5:ℤ)∣(q:ℤ) := by exact_mod_cast hq
  have size : (m.natAbs:ℤ)=5^j*(q:ℤ) := by exact_mod_cast eq
  rw [Int.natCast_natAbs] at size
  rcases le_or_gt 0 m with pos|neg
  · exact ⟨j,q,notQ,by rwa [abs_of_nonneg pos] at size⟩
  · exact ⟨j,-(q:ℤ),by simpa using notQ,by rw [abs_of_neg neg] at size; rw [mul_neg]; omega⟩

private theorem W_near_multiple {n m h : ℤ} (eq : Coeff.form n m=1) (j : ℕ)
    (unit : ¬(5:ℤ)∣h) (value : m=(5*5^j)*h) :
    ∃ r : Coeff ℤ, Near (5*5^j) ((W n m eq:Order)^4) (E r) ∧ (r.b:ZMod 5)≠r.d := by
  have mv : (m:ZMod 5)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr ⟨5^j*h,by rw [value]; ring⟩
  have H:=congrArg (fun z : ℤ => (z:ZMod 5)) eq
  unfold Coeff.form at H
  push_cast at H
  rw [mv] at H
  simp at H
  have modn : n^4%5=1 := (ZMod.intCast_eq_intCast_iff' (n^4) 1 5).mp (by simpa using H)
  let c:ℤ:= -4*n^3*h
  let r : Coeff ℤ:=⟨-6*c,-3*c,-c,c⟩
  have er : E r=(c:Order)*delta := by dsimp [E,r,Coeff.value,Coeff.map,delta]; push_cast; ring
  refine ⟨r,?_,?_⟩
  · let d:ℤ:=5^j
    have ha : n^4=1+5*((n^4-1)/5) := by omega
    have ha':=congrArg (fun k : ℤ => (k:Order)) ha
    push_cast at ha'
    refine ⟨(n^4-1)/5,6*(n:Order)^2*d*h^2*delta^2-20*n*d^2*h^3*delta^3+25*d^3*h^4*delta^4,?_⟩
    change ((n:Order)-m*delta)^4=_
    rw [er,value]
    dsimp [c,d]
    push_cast
    linear_combination ha'
  · have N : (n:ZMod 5)≠0 := by intro z; simp [z] at H
    have hZ : (h:ZMod 5)≠0 := fun zero => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero)
    have cZ : (c:ZMod 5)≠0 := by
      dsimp [c]; push_cast
      exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ N)) hZ
    change ((-3*c:ℤ):ZMod 5)≠(c:ZMod 5)
    push_cast
    intro bad
    have z : (4:ZMod 5)*(c:ZMod 5)=0 := by linear_combination -bad
    exact (mul_ne_zero (by decide) cZ) z

theorem quartic_trivial (n m : ℤ) (eq : Coeff.form n m=1) : m=0 := by
  by_contra nz
  by_cases five : (5:ℤ)∣m
  · obtain ⟨k,hk⟩:=five
    have knz : k≠0 := by rintro rfl; simp [hk] at nz
    obtain ⟨j,h,unit,value⟩:=five_part knz
    have mval : m=5*5^j*h := by rw [hk,value]; ring
    obtain ⟨r,near,off⟩:=W_near_multiple eq j unit mval
    apply no_three_units (D:=5*5^j) (u:=(U^624)^(5^j:ℕ)) (v:=(V^624)^(5^j:ℕ)) (w:=(W n m eq)^4)
      (by positivity) (dvd_mul_right ..) (r:=E dirA) (s:=E dirB) (t:=E r)
    · simpa only [Units.val_pow_eq_pow_val] using U_near.raise j
    · simpa only [Units.val_pow_eq_pow_val] using V_near.raise j
    · simpa only [Units.val_pow_eq_pow_val] using near
    · exact off_plane off
  · obtain ⟨r,near,off⟩:=W_unit_at_five eq five
    apply no_three_units (D:=5) (u:=U^624) (v:=V^624) (w:=(W n m eq)^624)
      (by decide) (dvd_refl _) (r:=E dirA) (s:=E dirB) (t:=E r)
    · exact U_near
    · exact V_near
    · exact near
    · exact off_plane off

end

end A227864.ThreeCubeQuartic

/-! Integer solutions of 3y³=2x²+1 and the exclusion of cube complements in A227864. -/

namespace A227864.NormThreeCubic

open NormThreeCubeConic

theorem cube_classification {x y : ℤ} (eq : 3*y^3=2*x^2+1) :
    y=1 ∧ (x=1 ∨ x= -1) := by
  have lhs : root*(y:O)-1=E (-1) y 0 := by simp [E]; ring
  have piVal : pi=E (-1) 1 0 := by simp [pi,E,sub_eq_add_neg,add_comm]
  have epsVal : pi*(epsilon:O)=E 5 (-2) (-1) := by
    change pi*E (-2) 0 1=_
    rw [piVal,E_mul]
    norm_num
  have square (u h k : ℤ) : (E u h k)^2=E (c0 u h k) (c1 u h k) (c2 u h k) := E_square ..
  have one : y=1 := by
    rcases lift eq with ⟨z,val⟩|⟨z,val⟩ <;> obtain ⟨u,h,k,rfl⟩:=exists_E z
    · rw [lhs,piVal,square,E_mul] at val
      obtain ⟨s,l,q⟩:=E_inj val
      exact untwisted (u:=u) (h:=h) (k:=k) (by linarith only [s]) (by linarith only [q])
        (by linarith only [l]) ThreeCubeQuartic.quartic_trivial
    · rw [lhs,epsVal,square,E_mul] at val
      obtain ⟨s,l,q⟩:=E_inj val
      exact (twisted (u:=u) (h:=h) (k:=k) (by linarith only [s]) (by linarith only [q])).elim
  refine ⟨one,sq_eq_one_iff.mp ?_⟩
  rw [one] at eq
  linarith only [eq]

theorem no_cube_complement {x v : ℕ} (large : 2000<2*x+1) : 2*x^2+1≠3*v^3 := by
  intro eq
  have cast : 3*(v:ℤ)^3=2*(x:ℤ)^2+1 := by exact_mod_cast eq.symm
  obtain ⟨_,h|h⟩:=cube_classification cast <;> omega

theorem no_cube_in_mixed {z w : Zsqrtd (-2)} (real : (z*w).re=1)
    (imag : 0<(z*w).im) (small : z.norm.natAbs=3)
    (large : 2000<2*(z*w).im.toNat+1) (v : ℕ) : w.norm.natAbs≠v^3 := by
  intro cube
  let x:=(z*w).im.toNat
  have xi : (x:ℤ)=(z*w).im:=Int.toNat_of_nonneg imag.le
  have norm : (z*w).norm=((2*x^2+1:ℕ):ℤ) := by
    rw [Zsqrtd.norm_def,real,←xi]; push_cast; ring
  have n:=congrArg Int.natAbs norm
  rw [Zsqrtd.norm_mul,Int.natAbs_mul,small,cube,Int.natAbs_natCast] at n
  exact no_cube_complement large n.symm

end A227864.NormThreeCubic
theorem OMA.solution : OMA.R_oeis_a227864_R1_H2_R1_H3_R1.H1 := by
  intro x v eq
  have h : 3*(v:ℤ)^3=2*(x:ℤ)^2+1 := by exact_mod_cast eq
  obtain ⟨hv,hx|hx⟩:=A227864.NormThreeCubic.cube_classification h <;> omega
