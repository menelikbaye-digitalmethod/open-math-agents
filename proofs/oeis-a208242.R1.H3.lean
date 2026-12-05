import OMAReductions.R_oeis_a208242_R1

/-! Cubic repunits of length divisible by three. The descent for X²+3=4Y³ follows N. Tzanakis, On the Diophantine equation x³−3xy²−y³=1 and related equations (1984). The quartic unit argument uses independence at powers of two and Dirichlet’s rank bound. -/

namespace A227864.PureCubicDescent

-- Coefficients of (u+v r+w r²)² in the basis 1,r,r² with r³=6.
def c₀ (u v w : ℤ) := u^2+12*v*w
def c₁ (u v w : ℤ) := 2*u*v+6*w^2
def c₂ (u v w : ℤ) := v^2+2*u*w

/-- The square class represented by (2−r)(1−6r+3r²) always gives Y=7. -/
theorem twisted {u v w y : ℤ}
    (scalar : -16*c₀ u v w-78*c₂ u v w+72*c₁ u v w=2*y)
    (linear : 13*c₀ u v w+16*c₁ u v w-72*c₂ u v w=1)
    (quadratic : 12*c₀ u v w-13*c₁ u v w-16*c₂ u v w=0) : y=7 := by
  let L := -u+4*v-4*w
  let M := -2*u+2*v+3*w
  let N := -2*u-3*v+12*w
  simp only [c₀,c₁,c₂] at scalar linear quadratic
  have conic : L*N+M^2=0 := by dsimp [L,M,N]; linarith only [quadratic]
  have eq : 4*N*M-3*L^2=1 := by dsimp [L,M,N]; linear_combination linear
  have div : L∣1 := by
    refine ⟨-16*N^3-24*N*M*L+9*L^3,?_⟩
    linear_combination 16*N^2*conic-(4*N*M-3*L^2+1)*eq
  have ls : L^2=1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one div) with h|h <;> rw [h] <;> decide
  have nm : N*M=1 := by linarith only [eq,ls]
  have uN : IsUnit N := isUnit_of_dvd_one ⟨M,nm.symm⟩
  have choices : (u=49 ∧ v=27 ∧ w=15) ∨ (u= -49 ∧ v= -27 ∧ w= -15) := by
    rcases Int.isUnit_iff.mp uN with h|h <;> rw [h] at nm conic <;>
      norm_num at nm <;> have hm : M=N := by omega
    all_goals
      rw [hm,h] at conic
      norm_num at conic
      dsimp [L,M,N] at h hm conic
      omega
  rcases choices with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num at scalar <;> omega

def quartic (n m : ℤ) := n^4-6*n^2*m^2-4*n*m^3-3*m^4

private theorem positive_square {P Q d : ℤ} (pos : 0<P)
    (cop : IsCoprime P Q) (eq : P*Q=d^2) : ∃ a : ℤ, P=a^2 := by
  obtain ⟨a,u,hu⟩:=exists_associated_pow_of_mul_eq_pow' cop eq
  rcases Int.isUnit_iff.mp u.isUnit with h|h <;> rw [h] at hu
  · exact ⟨a,by simpa using hu.symm⟩
  · simp only [mul_neg,mul_one] at hu
    nlinarith only [pos,hu,sq_nonneg a]

private theorem untwisted_pos {u v w y : ℤ} (pos : 0<u-2*w)
    (scalar : c₀ u v w-3*c₂ u v w=y)
    (linear : c₀ u v w-2*c₁ u v w=1) (quadratic : c₁ u v w=2*c₂ u v w) :
    ∃ n m : ℤ, quartic n m=1 ∧ y=1+(m^2+2*m*n)^2+2*(m^2+4*m*n+n^2)*(m*n) := by
  simp only [c₀,c₁,c₂] at scalar linear quadratic
  let P:=u-2*w
  let Q:=u-6*w
  let d:=2*v-u
  have cop : IsCoprime P Q := ⟨u-3*v,2*w-v,by dsimp [P,Q]; linear_combination linear⟩
  have prod : P*Q=d^2 := by dsimp [P,Q,d]; linear_combination 2*quadratic
  have nzQ : Q≠0 := by
    intro zero
    dsimp [Q] at zero
    have id : 1=(u-3*v)*(u-2*w)+(2*w-v)*(u-6*w) := by linear_combination -linear
    rw [zero,show u=6*w by omega] at id
    ring_nf at id
    omega
  have qp : 0<Q := by
    by_contra! h
    have := mul_neg_of_pos_of_neg pos (show Q<0 by omega)
    nlinarith only [this,prod,sq_nonneg d]
  obtain ⟨a,ha⟩:=positive_square pos cop prod
  obtain ⟨c,hc⟩:=positive_square qp cop.symm (by simpa only [mul_comm Q P] using prod)
  have squares : (a*c)^2=d^2 := by rw [mul_pow,←ha,←hc,prod]
  obtain ⟨b,hb,hd⟩ : ∃ b : ℤ, Q=b^2 ∧ a*b=d := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with h|h
    · exact ⟨c,hc,h⟩
    · exact ⟨-c,by simpa using hc,by rw [mul_neg,h,neg_neg]⟩
  have pp : a%2=b%2 := by
    change u-2*w=a^2 at ha
    change u-6*w=b^2 at hb
    have eq:=(congrArg (fun i : ℤ => (i:ZMod 2)) (show a^2-b^2=4*w by linarith))
    have rel : (a:ZMod 2)=(b:ZMod 2) := (by decide : ∀ i j : ZMod 2, i^2-j^2=0 → i=j)
      _ _ (by push_cast at eq; simpa [show (4:ZMod 2)=0 by decide] using eq)
    exact (ZMod.intCast_eq_intCast_iff ..).mp rel
  let m:=(a+b)/2
  let n:=(a-b)/2
  have af : a=m+n := by dsimp [m,n]; omega
  have bf : b=m-n := by dsimp [m,n]; omega
  change u-2*w=a^2 at ha
  change u-6*w=b^2 at hb
  change a*b=2*v-u at hd
  rw [af] at ha hd
  rw [bf] at hb hd
  have W : w=m*n := by linarith [ha,hb]
  have U : u=m^2+4*m*n+n^2 := by linarith [ha,W]
  have V : v=m^2+2*m*n := by linarith [hd,U]
  rw [U,V,W] at scalar linear quadratic
  refine ⟨n,m,?_,?_⟩
  · dsimp [quartic]; linear_combination linear
  · linear_combination -scalar+linear+2*quadratic

theorem untwisted {u v w y : ℤ} (scalar : c₀ u v w-3*c₂ u v w=y)
    (linear : c₀ u v w-2*c₁ u v w=1) (quadratic : c₁ u v w=2*c₂ u v w) :
    ∃ n m : ℤ, quartic n m=1 ∧ y=1+(m^2+2*m*n)^2+2*(m^2+4*m*n+n^2)*(m*n) := by
  rcases lt_trichotomy 0 (u-2*w) with pos|zero|neg
  · exact untwisted_pos pos scalar linear quadratic
  · unfold c₀ c₁ at linear
    rw [show u=2*w by omega] at linear
    ring_nf at linear
    omega
  · apply untwisted_pos (u:=-u) (v:=-v) (w:=-w) (by omega)
    · simp only [c₀,c₂] at scalar ⊢; linear_combination scalar
    · simp only [c₀,c₁] at linear ⊢; linear_combination linear
    · simp only [c₁,c₂] at quadratic ⊢; linear_combination quadratic

end A227864.PureCubicDescent

namespace A227864.QuarticField

open Polynomial
open scoped Polynomial

noncomputable section

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def poly (R : Type*) [CommRing R] : R[X] := X^4-6*X^2-4*X-3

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
    have nonzero : ∀ t : ZMod 5, t^4-6*t^2-4*t-3 ≠ 0 := by decide
    exact nonzero (-a) (by simpa [IsRoot,poly] using h)
  · let a := g.coeff 1
    let b := g.coeff 0
    have lead : g.coeff 2=1 := d ▸ hg.coeff_natDegree
    have form : g=X^2+C a*X+C b := by
      have h:=g.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
      simpa [Finset.sum_range_succ,lead,a,b,add_comm,add_left_comm,add_assoc] using h
    let A := -a^3+2*a*b+6*a-4
    let B := b^2-a^2*b+6*b-3
    have remEq : C A*X+C B=poly (ZMod 5)-g*(X^2-C a*X+(C a^2-C b-6)) := by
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
      -a^3+2*a*b+6*a-4=0 → b^2-a^2*b+6*b-3≠0) a b A0 B0

theorem irreducible_int : Irreducible (poly ℤ) := by
  apply Monic.irreducible_of_irreducible_map (φ:=Int.castRingHom (ZMod 5)) _ (monic ℤ)
  simpa [poly] using irreducible_five

theorem irreducible_rat : Irreducible (poly ℚ) := by
  have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (monic ℤ).isPrimitive).mp irreducible_int
  simpa [poly] using h

end

end A227864.QuarticField

namespace A227864.QuarticField

open NumberField Polynomial Module
open scoped Polynomial

noncomputable section

instance : Fact (Irreducible (poly ℚ)) := ⟨irreducible_rat⟩

abbrev K := AdjoinRoot (poly ℚ)

def t : K := AdjoinRoot.root (poly ℚ)

theorem relation : t^4-6*t^2-4*t-3=0 := by
  have h := AdjoinRoot.aeval_eq (f:=poly ℚ) (poly ℚ)
  rw [AdjoinRoot.mk_self] at h
  change aeval t ((X:ℚ[X])^4-6*X^2-4*X-3)=0 at h
  simpa only [map_sub,map_mul,map_pow,map_ofNat,aeval_X] using h

def basis : Basis (Fin 4) ℚ K :=
  (AdjoinRoot.powerBasis (monic ℚ).ne_zero).basis.reindex (finCongr (degree_four ℚ))

theorem basis_pow (i : Fin 4) : basis i=t^(i:ℕ) := by
  rw [basis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

def reciprocal : K := t^3-6*t-4

theorem trace_square : Algebra.trace ℚ K (reciprocal^2)= -20 := by
  have c0 : reciprocal^2*basis 0=(-2:ℚ) • basis 0+(24:ℚ) • basis 1+
      (3:ℚ) • basis 2-(4:ℚ) • basis 3 := by
    norm_num [basis_pow,reciprocal,Algebra.smul_def]
    linear_combination (t^2-6)*relation
  have c1 : reciprocal^2*basis 1=(-12:ℚ) • basis 0-(18:ℚ) • basis 1+(3:ℚ) • basis 3 := by
    norm_num [basis_pow,reciprocal,Algebra.smul_def]
    linear_combination (t^3-6*t-4)*relation
  have c2 : reciprocal^2*basis 2=(9:ℚ) • basis 0 := by
    norm_num [basis_pow,reciprocal,Algebra.smul_def]
    linear_combination (t*(t^3-6*t-4)+3)*relation
  have c3 : reciprocal^2*basis 3=(9:ℚ) • basis 1 := by
    norm_num [basis_pow,reciprocal,Algebra.smul_def]
    linear_combination t*(t*(t^3-6*t-4)+3)*relation
  rw [Algebra.trace_eq_matrix_trace basis,Matrix.trace,Fin.sum_univ_four]
  simp only [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,c0,c1,c2,c3]
  norm_num [Module.Basis.repr_self,Finsupp.single_apply]
  norm_num [show (2:Fin 4)≠0 by decide,show (3:Fin 4)≠0 by decide,
    show (3:Fin 4)≠1 by decide,show (0:Fin 4)≠2 by decide,show (1:Fin 4)≠3 by decide]

theorem unit_rank_le_two : NumberField.Units.rank K≤2 := by
  classical
  have nonreal : InfinitePlace.nrComplexPlaces K≠0 := by
    intro zero
    let := NumberField.nrComplexPlaces_eq_zero_iff.mp zero
    have tr := trace_eq_sum_embeddings (K:=ℚ) (L:=K) ℂ (x:=reciprocal^2)
    have pos : 0≤∑ σ : K →ₐ[ℚ] ℂ, (σ (reciprocal^2)).re := by
      apply Finset.sum_nonneg
      intro σ _
      have real := NumberField.IsTotallyReal.complexEmbedding_isReal σ.toRingHom
      have imag : (σ reciprocal).im=0 := Complex.conj_eq_iff_im.mp (RingHom.congr_fun real reciprocal)
      simpa [map_pow,pow_two,Complex.mul_re,imag] using sq_nonneg (σ reciprocal).re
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

end A227864.QuarticField

namespace A227864.QuarticField

open Polynomial NumberField Module
open scoped Polynomial NumberField

noncomputable section

abbrev Order := AdjoinRoot (poly ℤ)
def delta : Order := AdjoinRoot.root (poly ℤ)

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

theorem order_relation : delta^4-6*delta^2-4*delta-3=0 := by
  apply toField_injective
  simpa [toField,delta,t,map_ofNat] using relation

def intBasis : Basis (Fin 4) ℤ Order :=
  (AdjoinRoot.powerBasis' (monic ℤ)).basis.reindex (finCongr (degree_four ℤ))

theorem intBasis_pow (i : Fin 4) : intBasis i=delta^(i:ℕ) := by
  rw [intBasis,Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]
  rfl

theorem square_ne_neg_one (x : Order) : x^2≠ -1 := by
  let f : Order →+* ZMod 3 := AdjoinRoot.lift (Int.castRingHom _) 0 (by
    simp [poly,show (3:ZMod 3)=0 by decide])
  intro eq
  have h:=congrArg f eq
  exact (by decide : ∀ a : ZMod 3, a^2≠ -1) (f x) (by simpa using h)

end

end A227864.QuarticField

namespace A227864.TwoAdic

variable {R : Type*} [CommRing R]

/-- Modulo `2D`, the first term after an odd integer scalar is `D*r`. -/
def Near (D : ℤ) (x r : R) : Prop :=
  ∃ c : ℤ, Odd c ∧ ∃ w : R, x=(c:R)+(D:R)*(r+2*w)

theorem Near.mul {D : ℤ} {x y r s : R} (even : 2∣D)
    (hx : Near D x r) (hy : Near D y s) : Near D (x*y) (r+s) := by
  obtain ⟨a,ao,z,hx⟩:=hx
  obtain ⟨b,bo,w,hy⟩:=hy
  obtain ⟨k,hk⟩:=even
  obtain ⟨i,hi⟩:=ao
  obtain ⟨j,hj⟩:=bo
  refine ⟨a*b,(show Odd a from ⟨i,hi⟩).mul ⟨j,hj⟩,
    i*s+j*r+a*w+b*z+k*(r+2*z)*(s+2*w),?_⟩
  rw [hx,hy,hi,hj,hk]
  push_cast
  ring

theorem Near.double {D : ℤ} {x r : R} (four : 4∣D) (hx : Near D x r) :
    Near (2*D) (x^2) r := by
  obtain ⟨a,ao,z,hx⟩:=hx
  obtain ⟨k,hk⟩:=four
  obtain ⟨i,hi⟩:=ao
  refine ⟨a^2,(show Odd a from ⟨i,hi⟩).pow,
    i*r+a*z+k*(r+2*z)^2,?_⟩
  rw [hx,hi,hk]
  push_cast
  ring

theorem Near.raise {x r : R} (hx : Near 4 x r) (j : ℕ) :
    Near (4*2^j) (x^(2^j)) r := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have h:=ih.double (dvd_mul_right ..)
    rw [pow_succ (2:ℤ),pow_succ (2:ℕ),pow_mul]
    simpa only [show 2*(4*(2:ℤ)^j)=4*(2^j*2) by ring] using h

theorem Near.pow {D : ℤ} {x r : R} (even : 2∣D) (hx : Near D x r) (n : ℕ) :
    Near D (x^n) (n • r) := by
  induction n with
  | zero => exact ⟨1,odd_one,0,by simp⟩
  | succ n ih => simpa only [pow_succ,succ_nsmul] using ih.mul even hx

theorem Near.neg_direction {D : ℤ} {x r : R} (h : Near D x r) : Near D x (-r) := by
  obtain ⟨a,ao,z,h⟩:=h
  exact ⟨a,ao,z+r,by rw [h]; ring⟩

theorem Near.zpow {D : ℤ} {u : Rˣ} {r : R} (even : 2∣D)
    (hu : Near D (u:R) r) (hi : Near D (↑u⁻¹:R) r) (a : ℤ) :
    Near D (↑(u^a):R) (a • r) := by
  cases a with
  | ofNat n => simpa using hu.pow even n
  | negSucc n =>
    rw [zpow_negSucc,←inv_pow]
    simpa [Int.negSucc_eq,add_mul,neg_add,add_comm] using (hi.pow even (n+1)).neg_direction

end A227864.TwoAdic

namespace A227864.QuarticField

open TwoAdic PureCubicDescent

noncomputable section

def U : Orderˣ := Units.mkOfMulEqOne
  (2701+2368*delta+4320*delta^2-1972*delta^3)
  (229+384*delta+592*delta^2+212*delta^3) (by
    linear_combination (-418064*delta^2-251584*delta-206176)*order_relation)

def V : Orderˣ := Units.mkOfMulEqOne
  (438277+392560*delta+711316*delta^2-303200*delta^3)
  (1275325+2622032*delta+38252*delta^2-407584*delta^3) (by
    linear_combination (123579468800*delta^2-301519026944*delta-186315205008)*order_relation)

theorem near_U : Near 4 (U:Order) (delta^3) ∧ Near 4 (↑U⁻¹:Order) (delta^3) := by
  constructor
  · refine ⟨2701,by decide,-247*delta^3+540*delta^2+296*delta,?_⟩
    change 2701+2368*delta+4320*delta^2-1972*delta^3=_
    push_cast
    ring
  · refine ⟨229,by decide,26*delta^3+74*delta^2+48*delta,?_⟩
    change 229+384*delta+592*delta^2+212*delta^3=_
    push_cast
    ring

theorem near_V : Near 4 (V:Order) (delta^2) ∧ Near 4 (↑V⁻¹:Order) (delta^2) := by
  constructor
  · refine ⟨438277,by decide,-37900*delta^3+88914*delta^2+49070*delta,?_⟩
    change 438277+392560*delta+711316*delta^2-303200*delta^3=_
    push_cast
    ring
  · refine ⟨1275325,by decide,-50948*delta^3+4781*delta^2+327754*delta,?_⟩
    change 1275325+2622032*delta+38252*delta^2-407584*delta^3=_
    push_cast
    ring

def W (n m : ℤ) (eq : quartic n m=1) : Orderˣ := Units.mkOfMulEqOne
  ((n:Order)-(m:Order)*delta)
  ((n:Order)^3+n^2*m*delta+n*m^2*delta^2+m^3*delta^3-6*m^2*(n+m*delta)-4*m^3) (by
    have h:=congrArg (fun s : ℤ => (s:Order)) eq
    simp only [quartic,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_one] at h
    linear_combination h-(m:Order)^4*order_relation)

theorem near_W {n m D h : ℤ} (eq : quartic n m=1) (no : Odd n) (ho : Odd h)
    (even : 2∣D) (mh : m=D*h) :
    Near D (W n m eq:Order) delta ∧ Near D (↑(W n m eq)⁻¹:Order) delta := by
  obtain ⟨d,hd⟩:=even
  constructor
  · obtain ⟨j,hj⟩:=ho
    refine ⟨n,no,(-j-1:ℤ)*delta,?_⟩
    change (n:Order)-(m:Order)*delta=_
    rw [mh,hj]
    push_cast
    ring
  · obtain ⟨l,hl⟩:=(no.pow (n:=2)).mul ho
    refine ⟨n^3,no.pow,(l:Order)*delta+(d:Order)*
      (n*h^2*delta^2+D*h^3*delta^3-6*h^2*n-6*D*h^3*delta-4*D*h^3),?_⟩
    change (n:Order)^3+n^2*m*delta+n*m^2*delta^2+m^3*delta^3-6*m^2*(n+m*delta)-4*m^3=_
    have hc:=congrArg (fun s : ℤ => (s:Order)) hl
    rw [mh,hd]
    push_cast at hc ⊢
    linear_combination 2*(d:Order)*delta*hc

end

end A227864.QuarticField

namespace A227864.QuarticField

open TwoAdic NumberField Module
open scoped NumberField

noncomputable section

private theorem scalar_parity {D a b c z : ℤ} (nz : D≠0)
    (h : Near D (z:Order) (a • delta^3+b • delta^2+c • delta)) :
    2∣a ∧ 2∣b ∧ 2∣c := by
  obtain ⟨k,_,w,h⟩:=h
  have eq : z • intBasis 0=k • intBasis 0+D •
      (a • intBasis 3+b • intBasis 2+c • intBasis 1+(2:ℤ) • w) := by
    simpa [intBasis_pow,zsmul_eq_mul,mul_add] using h
  have atCoord (i : Fin 4) := congrArg (fun y : Order => intBasis.repr y i) eq
  have e1:=atCoord 1
  have e2:=atCoord 2
  have e3:=atCoord 3
  simp only [map_add,map_zsmul,Finsupp.add_apply,Finsupp.smul_apply,Module.Basis.repr_self_apply] at e1 e2 e3
  norm_num [Fin.ext_iff,nz] at e1 e2 e3
  omega

def Direction (D : ℤ) (u : Orderˣ) (r : Order) : Prop :=
  Near D (u:Order) r ∧ Near D (↑u⁻¹:Order) r

private def signed (u v w : Orderˣ) (a b c : ℤ) : Prop :=
  (↑(u^a*v^b*w^c):Order)=1 ∨ (↑(u^a*v^b*w^c):Order)= -1

private theorem relation_zero {D : ℤ} {u v w : Orderˣ} (nz : D≠0) (even : 2∣D)
    (hu : Direction D u (delta^3)) (hv : Direction D v (delta^2)) (hw : Direction D w delta)
    (a b c : ℤ) (rel : signed u v w a b c) : a=0 ∧ b=0 ∧ c=0 := by
  generalize hs : a.natAbs+b.natAbs+c.natAbs=s
  induction s using Nat.strong_induction_on generalizing a b c with
  | h s ih =>
    by_cases zero : a=0 ∧ b=0 ∧ c=0
    · exact zero
    have near := ((hu.1.zpow even hu.2 a).mul even (hv.1.zpow even hv.2 b)).mul even
      (hw.1.zpow even hw.2 c)
    change Near D (↑(u^a*v^b*w^c):Order) _ at near
    obtain ⟨ea,eb,ec⟩ : 2∣a ∧ 2∣b ∧ 2∣c := by
      rcases rel with r|r <;> rw [r] at near
      · exact scalar_parity (z:=1) nz (by simpa using near)
      · exact scalar_parity (z:= -1) nz (by simpa using near)
    obtain ⟨i,ai⟩:=ea
    obtain ⟨j,bj⟩:=eb
    obtain ⟨k,ck⟩:=ec
    have decomp : u^a*v^b*w^c=(u^i*v^j*w^k)^2 := by
      rw [ai,bj,ck,two_mul,two_mul,two_mul,zpow_add,zpow_add,zpow_add,pow_two]
      ac_rfl
    have small : i.natAbs+j.natAbs+k.natAbs<s := by
      rw [←hs,ai,bj,ck,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul]
      have nonzero : i.natAbs+j.natAbs+k.natAbs≠0 := by
        intro h
        have hi : i=0 := Int.natAbs_eq_zero.mp (by omega)
        have hj : j=0 := Int.natAbs_eq_zero.mp (by omega)
        have hk : k=0 := Int.natAbs_eq_zero.mp (by omega)
        exact zero ⟨by omega,by omega,by omega⟩
      norm_num
      omega
    have sub : signed u v w i j k := by
      unfold signed at rel ⊢
      rw [decomp,Units.val_pow_eq_pow_val] at rel
      have h2:=rel.resolve_right (square_ne_neg_one _)
      exact sq_eq_one_iff.mp h2
    obtain ⟨h1,h2,h3⟩:=ih _ small i j k sub rfl
    omega

theorem no_three_directions {D : ℤ} {u v w : Orderˣ} (nz : D≠0) (even : 2∣D)
    (hu : Direction D u (delta^3)) (hv : Direction D v (delta^2)) (hw : Direction D w delta) :
    False := by
  let f : Orderˣ →* (𝓞 K)ˣ := Units.map toIntegers.toMonoidHom
  have inj : Function.Injective f := Units.map_injective toIntegers_injective
  let B : Fin 3 → Additive ((𝓞 K)ˣ) := ![Additive.ofMul (f u),Additive.ofMul (f v),Additive.ofMul (f w)]
  have ind : LinearIndependent ℤ B := by
    apply Fintype.linearIndependent_iff.mpr
    intro g eq i
    have rel : f (u^(g 0)*v^(g 1)*w^(g 2))=1 := by
      simpa [Fin.sum_univ_three,B,map_mul,map_zpow] using congrArg Additive.toMul eq
    have triv := inj (rel.trans (map_one f).symm)
    have z:=relation_zero nz even hu hv hw (g 0) (g 1) (g 2) (Or.inl (by rw [triv]; rfl))
    fin_cases i <;> tauto
  have bound:=ind.fintype_card_le_finrank
  rw [Fintype.card_fin,NumberField.Units.finrank_eq] at bound
  have := unit_rank_le_two
  omega

end

end A227864.QuarticField

namespace A227864.QuarticField

open PureCubicDescent TwoAdic

private theorem parity {n m : ℤ} (eq : quartic n m=1) : Odd n ∧ 4∣m := by
  have finite : ∀ a b : ZMod 16, a^4-6*a^2*b^2-4*a*b^3-3*b^4=1 →
      (a.val:ℤ)%2=1 ∧ (b.val:ℤ)%4=0 := by decide
  have h:=congrArg (fun z : ℤ => (z:ZMod 16)) eq
  simp only [quartic,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,Int.cast_one] at h
  have mods:=finite _ _ h
  rw [ZMod.val_intCast,ZMod.val_intCast] at mods
  exact ⟨⟨n/2,by omega⟩,⟨m/4,by omega⟩⟩

private theorem two_part {a : ℤ} (nz : a≠0) : ∃ j : ℕ, ∃ v : ℤ, Odd v ∧ a=2^j*v := by
  obtain ⟨j,b,⟨i,hi⟩,h⟩:=Nat.exists_eq_two_pow_mul_odd (show a.natAbs≠0 by simpa using nz)
  have hh : (a.natAbs:ℤ)=2^j*(b:ℤ) := by exact_mod_cast h
  have bo : Odd (b:ℤ) := ⟨i,by exact_mod_cast hi⟩
  rw [Int.natCast_natAbs] at hh
  rcases le_or_gt 0 a with pos|neg
  · exact ⟨j,b,bo,by simpa [abs_of_nonneg pos] using hh⟩
  · exact ⟨j,-(b:ℤ),bo.neg,by simpa [abs_of_neg neg] using congrArg Neg.neg hh⟩

private theorem raise_dir {u : Orderˣ} {r : Order} (h : Direction 4 u r) (j : ℕ) :
    Direction (4*2^j) (u^(2^j)) r :=
  ⟨h.1.raise j,by rw [←inv_pow]; exact h.2.raise j⟩

theorem quartic_trivial {n m : ℤ} (eq : quartic n m=1) : m=0 := by
  by_contra nz
  obtain ⟨no,⟨a,ma⟩⟩:=parity eq
  obtain ⟨j,h,ho,ah⟩:=two_part (a:=a) (by intro h; rw [h,mul_zero] at ma; exact nz ma)
  have even : (2:ℤ)∣4*2^j := dvd_mul_of_dvd_left (by decide) _
  have mh : m=(4*2^j)*h := by rw [ma,ah]; ring
  exact no_three_directions (by positivity) even (raise_dir near_U j) (raise_dir near_V j)
    (near_W eq no ho even mh)

theorem untwisted_one {u v w y : ℤ} (scalar : c₀ u v w-3*c₂ u v w=y)
    (linear : c₀ u v w-2*c₁ u v w=1) (quadratic : c₁ u v w=2*c₂ u v w) : y=1 := by
  obtain ⟨n,m,eq,hy⟩:=untwisted scalar linear quadratic
  simpa [quartic_trivial eq] using hy

end A227864.QuarticField

namespace A227864.CubicField

open Polynomial Module
open scoped Polynomial

noncomputable section

def poly (R : Type*) [CommRing R] : R[X] := X^3-6

theorem monic (R : Type*) [CommRing R] [Nontrivial R] : (poly R).Monic := by
  unfold poly
  monicity!

theorem degree_three (R : Type*) [CommRing R] [Nontrivial R] : (poly R).natDegree=3 := by
  unfold poly
  compute_degree!

instance : Fact (Irreducible (poly ℚ)) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have finite : Irreducible (poly (ZMod 13)) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [degree_three]; decide
    · intro t
      have := (by decide : ∀ t : ZMod 13, t^3-6≠0) t
      simpa [IsRoot,poly] using this
  have ints : Irreducible (poly ℤ) := by
    apply Monic.irreducible_of_irreducible_map (φ:=Int.castRingHom (ZMod 13)) _ (monic ℤ)
    simpa [poly] using finite
  exact ⟨by simpa [poly] using
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (monic ℤ).isPrimitive).mp ints⟩

abbrev K := AdjoinRoot (poly ℚ)
def r : K := AdjoinRoot.root (poly ℚ)

theorem cube : r^3=6 := by
  have h:=AdjoinRoot.aeval_eq (f:=poly ℚ) (poly ℚ)
  rw [AdjoinRoot.mk_self] at h
  change aeval r ((X:ℚ[X])^3-6)=0 at h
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

theorem mul_r (a b c : ℚ) : elt a b c*r=elt (6*c) a b := by
  unfold elt
  push_cast
  linear_combination (c:K)*cube

theorem mul_sq (a b c : ℚ) : elt a b c*r^2=elt (6*b) (6*c) a := by
  rw [pow_two,←mul_assoc,mul_r,mul_r]

theorem matrix (a b c : ℚ) : Algebra.leftMulMatrix basis (elt a b c)=
    !![a,6*c,6*b;b,a,6*c;c,b,a] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,basis_pow]
  fin_cases j <;> norm_num [mul_r,mul_sq,coord] <;> fin_cases i <;> rfl

theorem trace_elt (a b c : ℚ) : Algebra.trace ℚ K (elt a b c)=3*a := by
  rw [Algebra.trace_eq_matrix_trace basis,matrix,Matrix.trace,Fin.sum_univ_three]
  simp [Matrix.diag_apply]
  ring

theorem norm_elt (a b c : ℚ) : Algebra.norm ℚ (elt a b c)=a^3+6*b^3+36*c^3-18*a*b*c := by
  rw [Algebra.norm_eq_matrix_det basis,matrix,Matrix.det_fin_three]
  simp
  ring

end

end A227864.CubicField

namespace A227864.CubicField

noncomputable section

def det (a b c : ℤ) : ℤ := a^3+6*b^3+36*c^3-18*a*b*c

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

theorem ramified_divides {p a b c : ℤ} (pr : p=2 ∨ p=3) (div : p^3∣det a b c) :
    p∣a ∧ p∣b ∧ p∣c := by
  obtain ⟨k,eq⟩:=div
  unfold det at eq
  rcases pr with rfl|rfl
  · exact ramified (s:=3) (k:=k) (by norm_num) (by decide) (by linear_combination eq)
  · exact ramified (s:=2) (k:=k) (by norm_num) (by decide) (by linear_combination eq)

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

private theorem initial {x : K} (hx : IsIntegral ℤ x) : Represents 18 x := by
  obtain ⟨a,ha⟩:=trace_integer hx
  obtain ⟨c,hc⟩:=trace_integer (hx.mul integral_r)
  obtain ⟨b,hb⟩:=trace_integer (hx.mul (integral_r.pow 2))
  rw [repr_elt x,trace_elt] at ha
  rw [repr_elt x,mul_r,trace_elt] at hc
  rw [repr_elt x,mul_sq,trace_elt] at hb
  refine ⟨6*a,b,c,?_⟩
  change ((18:ℚ):K)*x=elt _ _ _
  rw [repr_elt x,scale]
  congr 1 <;> push_cast <;> linarith

private theorem descend {p d : ℤ} {x : K} (pr : p=2 ∨ p=3) (hx : IsIntegral ℤ x)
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
  have nz : (p:K)≠0 := by rcases pr with rfl|rfl <;> norm_num
  apply mul_left_cancel₀ nz
  calc (p:K)*((d:K)*x)=(↑(p*d:ℤ):K)*x := by push_cast; ring
       _=elt a b c := h
       _=(p:K)*elt A B C := by rw [ha,hb,hc]; simp [elt]; ring

theorem integral_coordinates {x : K} (hx : IsIntegral ℤ x) : ∃ a b c : ℤ, x=elt a b c := by
  have h9:=descend (p:=2) (d:=9) (Or.inl rfl) hx (initial hx)
  have h3:=descend (p:=3) (d:=3) (Or.inr rfl) hx h9
  simpa [Represents] using descend (p:=3) (d:=1) (Or.inr rfl) hx h3

end

end A227864.CubicField

namespace A227864.CubicField

open NumberField Module
open scoped NumberField

noncomputable section

abbrev O := 𝓞 K
def root : O := ⟨r,integral_r⟩

theorem root_cube : root^3=6 := by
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
    E (a*d+6*(b*f+c*e)) (a*e+b*d+6*c*f) (a*f+b*e+c*d) := by
  unfold E
  push_cast
  linear_combination ((b:O)*f+c*e+c*f*root)*root_cube

theorem E_norm (a b c : ℤ) : Algebra.norm ℤ (E a b c)=det a b c := by
  apply Rat.intCast_inj.mp
  rw [Algebra.coe_norm_int,coe_E,norm_elt]
  simp [det]

theorem E_square (a b c : ℤ) : (E a b c)^2=E (a^2+12*b*c) (2*a*b+6*c^2) (b^2+2*a*c) := by
  rw [pow_two,E_mul]
  congr 1 <;> ring

theorem E_neg (a b c : ℤ) : -E a b c=E (-a) (-b) (-c) := by
  simp [E]
  ring

end

end A227864.CubicField

namespace A227864.CubicField

open NumberField Module InfinitePlace
open scoped NumberField Real

noncomputable section

theorem dimension : finrank ℚ K=3 := by simpa using finrank_eq_card_basis basis

private theorem discr_basis : Algebra.discr ℚ basis= -972 := by
  have t0 : Algebra.trace ℚ K 1=3 := by simpa [elt] using trace_elt 1 0 0
  have t1 : Algebra.trace ℚ K r=0 := by simpa [elt] using trace_elt 0 1 0
  have t2 : Algebra.trace ℚ K (r^2)=0 := by simpa [elt] using trace_elt 0 0 1
  have t3 : Algebra.trace ℚ K (r^3)=18 := by
    rw [cube]
    have h:=trace_elt 6 0 0
    norm_num [elt] at h
    exact h
  have t4 : Algebra.trace ℚ K (r^4)=0 := by
    rw [show r^4=6*r by rw [←cube]; ring]
    simpa [elt] using trace_elt 0 6 0
  have mat : Algebra.traceMatrix ℚ basis=!![3,0,0;0,0,18;0,18,0] := by
    ext i j
    rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,basis_pow,basis_pow,←pow_add]
    fin_cases i <;> fin_cases j <;> norm_num [t0,t1,t2,t3,t4]
  rw [Algebra.discr_def,mat,Matrix.det_fin_three]
  norm_num
  change (3:ℚ)*18*18=972
  norm_num

theorem discriminant : NumberField.discr K= -972 := by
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
  rw [zero,pow_zero,show (-972:ℤ).sign= -1 by decide] at sign
  omega

theorem unit_rank : NumberField.Units.rank K=1 := by
  have h:=card_add_two_mul_card_eq_rank K
  rw [complex_places,dimension] at h
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,complex_places]
  omega

theorem minkowski : ⌊(4/Real.pi)^nrComplexPlaces K*
    ((finrank ℚ K).factorial/(finrank ℚ K:ℝ)^(finrank ℚ K)*Real.sqrt |(NumberField.discr K:ℝ)|)⌋₊≤8 := by
  rw [dimension,complex_places,discriminant]
  norm_num
  have bound : Real.sqrt 972 < 157/5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤972),Real.sqrt_nonneg 972]
  apply Nat.lt_succ_iff.mp
  apply (Nat.floor_lt (by positivity)).2
  have pi:=Real.pi_gt_d2
  have pp:=Real.pi_pos
  field_simp
  norm_num [Nat.succ_eq_add_one]
  nlinarith

end

end A227864.CubicField

namespace A227864.CubicField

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

private theorem two {P : Ideal O} (hp : P.IsPrime) (h : (2:O)∈P) : Submodule.IsPrincipal P := by
  apply principal_of_generator (a:=2) (b:= -1) (c:=0) hp (by decide)
  apply hp.mem_of_pow_mem 3
  have factor : (E 2 (-1) 0)^3=(2:O)*E 1 (-6) 3 := by
    rw [show (2:O)=E 2 0 0 by simp [E]]
    norm_num [pow_succ,E_mul]
  rw [factor]
  exact P.mul_mem_right _ h

private theorem three {P : Ideal O} (hp : P.IsPrime) (h : (3:O)∈P) : Submodule.IsPrincipal P := by
  apply principal_of_generator (a:=3) (b:=2) (c:=1) hp (by decide)
  apply hp.mem_of_pow_mem 3
  have factor : (E 3 2 1)^3=(3:O)*E 109 60 33 := by
    rw [show (3:O)=E 3 0 0 by simp [E]]
    norm_num [pow_succ,E_mul]
  rw [factor]
  exact P.mul_mem_right _ h

private theorem seven {P : Ideal O} (hp : P.IsPrime) (h : (7:O)∈P) : Submodule.IsPrincipal P := by
  have factor : E (-5) 1 1*E 1 1 0*E 7 4 2=7 := by
    rw [show (7:O)=E 7 0 0 by simp [E]]
    norm_num [E_mul]
  rw [←factor] at h
  rcases hp.mem_or_mem h with h|h
  · rcases hp.mem_or_mem h with h|h <;> exact principal_of_generator hp (by decide) h
  · exact principal_of_generator hp (by decide) h

private theorem five {P : Ideal O} [P.IsMaximal] (h : (5:O)∈P) (norm : P.absNorm=5) :
    Submodule.IsPrincipal P := by
  classical
  let : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by omega)
  let := Fintype.ofFinite (O ⧸ P)
  let := Ideal.Quotient.field P
  have card : Fintype.card (O ⧸ P)=5 := by
    rwa [Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card] at norm
  let f:=Ideal.Quotient.mk P
  let z:=f root
  have zero : (5:O ⧸ P)=0 := by simpa [f,map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have z3 : z^3=1 := by
    have c:=congrArg f root_cube
    change (f (root^3))=f 6 at c
    rw [map_pow,map_ofNat] at c
    change (f root)^3=1
    linear_combination c+zero
  have nz : z≠0 := by intro hm; simp [hm] at z3
  have z4:=FiniteField.pow_card_sub_one_eq_one z nz
  rw [card] at z4
  have z1 : z=1 := by
    change z^4=1 at z4
    rwa [pow_succ,z3,one_mul] at z4
  apply principal_of_generator (a:= -1) (b:=1) (c:=0) (P:=P) (Ideal.IsMaximal.isPrime inferInstance) (by decide)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa [E,z,f,sub_eq_add_neg,add_comm] using sub_eq_zero.mpr z1

instance principal : IsPrincipalIdealRing O := by
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hp bound
  let P:= (I:Ideal O)
  have small : P.absNorm≤8 := (Nat.le_floor bound).trans minkowski
  let : P.IsMaximal := hp.isMaximal (nonZeroDivisors.coe_ne_zero I)
  obtain ⟨p,n,np,mem,pp,pn⟩:=Ideal.exists_prime_and_absNorm_eq_pow P
  have le : p≤8 := (le_self_pow₀ pp.one_le (by omega : n≠0)).trans (pn ▸ small)
  have ps : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by interval_cases p <;> norm_num at *
  rcases ps with rfl|rfl|rfl|rfl
  · exact two hp mem
  · exact three hp mem
  · have n1 : n=1 := by
      by_contra ne
      have hh : (5:ℕ)^2≤5^n := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact five mem (by simpa [n1] using pn)
  · exact seven hp mem

end

end A227864.CubicField

namespace A227864.CubicField

open NumberField
open scoped NumberField

noncomputable section

def epsilon : Oˣ := Units.mkOfMulEqOne (E 1 (-6) 3) (E 109 60 33) (by
  rw [E_mul]
  norm_num
  simp [E])

private theorem nonsquare_mod_five {s t q : ℤ}
    (non : ∀ z : ZMod 5, z^2≠(s:ZMod 5)+t+q) (x : O) : E s t q≠x^2 := by
  obtain ⟨a,b,c,rfl⟩:=exists_E x
  intro eq
  rw [E_square] at eq
  obtain ⟨h1,h2,h3⟩:=E_inj eq
  have sum : s+t+q=(a+b+c)^2+5*(2*b*c+c^2) := by rw [h1,h2,h3]; ring
  have h:=congrArg (fun i : ℤ => (i:ZMod 5)) sum
  push_cast at h
  exact non _ (by simpa [show (5:ZMod 5)=0 by decide] using h.symm)

theorem epsilon_nonsquare (x : O) : (epsilon:O)≠x^2 ∧ (epsilon:O)≠ -(x^2) := by
  constructor
  · exact nonsquare_mod_five (s:=1) (t:= -6) (q:=3) (by decide) x
  · intro h
    change E 1 (-6) 3= -(x^2) at h
    have H:=congrArg Neg.neg h
    rw [E_neg,neg_neg] at H
    exact nonsquare_mod_five (s:= -1) (t:=6) (q:= -3) (by decide) x (by simpa using H)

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

end A227864.CubicField

namespace A227864.CubicField

noncomputable section

def pi : O := 2-root
private def lam : O := 4+2*root+root^2
private def A (y : ℤ) : O := 1+lam*((y:O)-1)
private def B (y : ℤ) : O := 1+pi*((y:O)-1)*(2*(y:O)+2+root)

private theorem cancel_two : pi*lam=2 := by unfold pi lam; linear_combination -root_cube

private theorem left_factor (y : ℤ) : pi*A y=2*(y:O)-root := by
  unfold A
  rw [mul_add,mul_one,←mul_assoc,cancel_two]
  unfold pi
  ring

private theorem right_factor (y : ℤ) : lam*B y=4*(y:O)^2+2*(y:O)*root+root^2 := by
  unfold B
  rw [mul_add,mul_one,←mul_assoc,←mul_assoc,mul_comm lam pi,cancel_two]
  unfold lam
  ring

private theorem three_free {x y : ℤ} (eq : x^2+3=4*y^3) : ¬(3:ℤ)∣x := by
  have h:=congrArg (fun i : ℤ => (i:ZMod 9)) eq
  push_cast at h
  have t:=(by decide : ∀ a b : ZMod 9, a^2+3=4*b^3 → (a.val:ℤ)%3≠0) _ _ h
  rw [ZMod.val_intCast] at t
  omega

private theorem product {x y : ℤ} (eq : x^2+3=4*y^3) : A y*B y=(x:O)^2 := by
  have rel:=congrArg (fun i : ℤ => (i:O)) eq
  push_cast at rel
  apply mul_left_cancel₀ (by norm_num : (2:O)≠0)
  calc 2*(A y*B y)=(pi*A y)*(lam*B y) := by rw [←cancel_two]; ring
       _=2*(x:O)^2 := by rw [left_factor,right_factor]; linear_combination -2*rel-root_cube

private theorem coprime {x y : ℤ} (eq : x^2+3=4*y^3) : IsCoprime (A y) (B y) := by
  have cop : IsCoprime (3:ℤ) x := (Prime.coprime_iff_not_dvd (by norm_num : Prime (3:ℤ))).mpr (three_free eq)
  obtain ⟨u,v,uv⟩:= (IsCoprime.pow_iff (x:=x) (y:=(3:ℤ)) (by decide : 0<2) (by decide : 0<2)).mpr cop.symm
  have scalar : (u-3*v)*x^2+v*y*(12*y^2)=1 := by linear_combination uv-3*v*eq
  have id:=congrArg (fun i : ℤ => (i:O)) scalar
  push_cast at id
  have mix : lam*B y+(4*(y:O)+root)*(pi*A y)=12*(y:O)^2 := by rw [left_factor,right_factor]; ring
  refine ⟨((u:O)-3*v)*B y+v*y*(4*(y:O)+root)*pi,(v:O)*y*lam,?_⟩
  linear_combination id+((u:O)-3*v)*(product eq)+(v:O)*y*mix

private theorem pi_E : pi=E 2 (-1) 0 := by simp [pi,E,sub_eq_add_neg]

private theorem oriented {x y : ℤ} (eq : x^2+3=4*y^3) {e z : O} (ne : Algebra.norm ℤ e=1)
    (h : 2*(y:O)-root=(pi*e)*z^2 ∨ 2*(y:O)-root= -((pi*e)*z^2)) :
    2*(y:O)-root=(pi*e)*z^2 := by
  rcases h with h|h
  · exact h
  have nz : x≠0 := by intro h; apply three_free eq; simp [h]
  have lhs : 2*(y:O)-root=E (2*y) (-1) 0 := by simp [E,sub_eq_add_neg]
  have pnorm : Algebra.norm ℤ pi=2 := by rw [pi_E,E_norm]; decide
  have neg : Algebra.norm ℤ (-1:O)= -1 := by rw [show (-1:O)=E (-1) 0 0 by simp [E],E_norm]; decide
  rw [lhs,show -((pi*e)*z^2)=(-1:O)*((pi*e)*z^2) by ring] at h
  have N:=congrArg (Algebra.norm ℤ) h
  simp only [E_norm,det,map_mul,map_pow,pnorm,ne,neg] at N
  have X : 0<x^2 := sq_pos_of_ne_zero nz
  nlinarith only [N,eq,X,sq_nonneg (Algebra.norm ℤ z)]

theorem lift {x y : ℤ} (eq : x^2+3=4*y^3) :
    (∃ z : O, 2*(y:O)-root=pi*z^2) ∨ (∃ z : O, 2*(y:O)-root=(pi*(epsilon:O))*z^2) := by
  obtain ⟨z,u,hu⟩:=exists_associated_pow_of_mul_eq_pow' (coprime eq) (product eq)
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
    · change Algebra.norm ℤ (E 1 (-6) 3)=1
      rw [E_norm]; decide
  have H : 2*(y:O)-root=(pi*e)*(z*w)^2 := by
    apply oriented eq ne
    rw [←left_factor,←hu]
    rcases he with h|h <;> rw [h]
    · left; ring
    · right; ring
  rcases choice with rfl|rfl
  · exact Or.inl ⟨z*w,by simpa using H⟩
  · exact Or.inr ⟨z*w,H⟩

end

end A227864.CubicField

namespace A227864.CubicField

open PureCubicDescent

theorem nagell {x y : ℤ} (eq : x^2+3=4*y^3) : y=1 ∨ y=7 := by
  have lhs : 2*(y:O)-root=E (2*y) (-1) 0 := by simp [E,sub_eq_add_neg]
  have P : pi=E 2 (-1) 0 := by simp [pi,E,sub_eq_add_neg]
  have eps : pi*(epsilon:O)=E (-16) (-13) 12 := by
    change pi*E 1 (-6) 3=_
    rw [P,E_mul]
    norm_num
  have sq (u v w : ℤ) : (E u v w)^2=E (c₀ u v w) (c₁ u v w) (c₂ u v w) := E_square ..
  rcases lift eq with ⟨z,h⟩|⟨z,h⟩ <;> obtain ⟨u,v,w,rfl⟩:=exists_E z
  · rw [lhs,P,sq,E_mul] at h
    obtain ⟨s,l,q⟩:=E_inj h
    left
    apply QuarticField.untwisted_one (u:=u) (v:=v) (w:=w) <;> linarith
  · rw [lhs,eps,sq,E_mul] at h
    obtain ⟨s,l,q⟩:=E_inj h
    right
    apply twisted (u:=u) (v:=v) (w:=w) <;> linarith

private theorem phi_injective {k l : ℕ} (eq : k^2+k+1=l^2+l+1) : k=l := by
  rcases le_total k l with h|h <;> have := Nat.pow_le_pow_left h 2 <;> omega

theorem cube_classification {k y : ℕ} (eq : k^2+k+1=y^3) :
    (k=0 ∧ y=1) ∨ (k=18 ∧ y=7) := by
  have h : (2*(k:ℤ)+1)^2+3=4*(y:ℤ)^3 := by
    have z : (k:ℤ)^2+k+1=(y:ℤ)^3 := by exact_mod_cast eq
    linear_combination 4*z
  rcases nagell h with h|h
  · have hy : y=1 := by exact_mod_cast h
    exact Or.inl ⟨phi_injective (l:=0) (by simpa [hy] using eq),hy⟩
  · have hy : y=7 := by exact_mod_cast h
    exact Or.inr ⟨phi_injective (l:=18) (by rw [hy] at eq; norm_num at eq ⊢; exact eq),hy⟩

end A227864.CubicField

namespace A208242

open OMA.S_oeis_a208242

def phi (k : ℕ) := k^2+k+1
def gap (u : ℕ) := 3*u^2+3*u+1

def OnlyThree (a b : ℕ) : Prop := ∀ q : ℕ, q.Prime → q∣a → q∣b → q=3

private theorem append (b m n : ℕ) :
    repunit b (m+n)=repunit b m+b^m*repunit b n := by
  simp [repunit,Finset.sum_range_add,pow_add,Finset.mul_sum]

theorem triple (b m : ℕ) : repunit b (3*m)=phi (b^m)*repunit b m := by
  rw [show 3*m=m+(m+m) by omega,append b m (m+m),append b m m]
  unfold phi; ring

theorem isolate {b : ℕ} (big : 1<b) (m : ℕ) :
    OnlyThree (phi (b^m)) (repunit b m) := by
  intro q prime dq df
  have id : repunit b m*(b-1)+1=b^m := by
    simpa only [repunit,show b-1+1=b by omega] using geom_sum_mul_add (b-1) m
  have f:=(ZMod.natCast_eq_zero_iff _ q).mpr df
  have one:=(congrArg (fun n : ℕ => (n:ZMod q)) id).symm
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,f,zero_mul,zero_add] at one
  have zero:=(ZMod.natCast_eq_zero_iff _ q).mpr dq
  simp only [phi,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at zero
  have v : (b:ZMod q)^m=1 := by exact_mod_cast one
  rw [v] at zero
  have d : q∣3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by norm_num at zero ⊢; exact zero)
  exact (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp d

theorem unscaled {a b y e : ℕ} (iso : OnlyThree a b) (free : ¬3∣a)
    (eq : a*b=y^e) : ∃ z : ℕ, a=z^e := by
  have cop : a.Coprime b := by
    by_contra h
    obtain ⟨q,prime,da,db⟩:=Nat.Prime.not_coprime_iff_dvd.mp h
    exact free (iso q prime da db ▸ da)
  apply exists_eq_pow_of_mul_eq_pow _ eq
  change IsUnit (a.gcd b)
  rw [show a.gcd b=1 from cop]
  exact isUnit_one

theorem scaled {t b y e : ℕ} (iso : OnlyThree (phi t) b) (ram : 3∣phi t)
    (eq : phi t*b=y^e) : ∃ u z : ℕ, t=3*u+1 ∧ gap u=z^e := by
  have zero:=(ZMod.natCast_eq_zero_iff _ 3).mpr ram
  have one : (t:ZMod 3)=1 := (by decide : ∀ v : ZMod 3, v^2+v+1=0 → v=1)
    _ (by simpa [phi] using zero)
  have rem : t%3=1 := (ZMod.natCast_eq_natCast_iff t 1 3).mp one
  obtain ⟨u,rfl⟩ : ∃ u, t=3*u+1 := ⟨t/3,by omega⟩
  have split : phi (3*u+1)=3*gap u := by unfold phi gap; ring
  have other : OnlyThree (gap u) (3*b) := by
    intro q prime dg db
    rcases prime.dvd_mul.mp db with h|h
    · exact (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp h
    · exact iso q prime (split.symm ▸ dvd_mul_of_dvd_right dg 3) h
  have free : ¬3∣gap u := by rintro ⟨k,h⟩; unfold gap at h; omega
  have prod : gap u*(3*b)=y^e := by rw [split] at eq; convert eq using 1; ring
  obtain ⟨z,zpow⟩:=unscaled other free prod
  exact ⟨u,z,rfl,zpow⟩

end A208242

namespace A208242

theorem no_cube {s y : ℕ} (pos : 0<s) : gap s≠y^3 := by
  intro eq
  have yp : y≠0 := by rintro rfl; unfold gap at eq; norm_num at eq
  apply fermatLastTheoremThree s y (s+1) pos.ne' yp (by omega)
  rw [←eq]
  unfold gap; ring

end A208242

namespace A208242.TripleCube

open OMA.S_oeis_a208242

theorem classify {b m y : ℕ} (base : 1<b) (len : 0 < m) (eq : repunit b (3*m)=y^3) :
    b=18 ∧ m=1 ∧ y^3=343 := by
  have prod:=eq
  rw [triple] at prod
  have size := Nat.one_lt_pow len.ne' base
  have value : b^m=18 := by
    by_cases ram : 3∣phi (b^m)
    · obtain ⟨u,z,h,pow⟩:=scaled (isolate base m) ram prod
      exact (no_cube (by omega : 0<u) pow).elim
    · obtain ⟨z,pow⟩:=unscaled (isolate base m) ram prod
      rcases A227864.CubicField.cube_classification pow with h|h
      · omega
      · exact h.1
  have even : 2∣b := Nat.prime_two.dvd_of_dvd_pow (n:=m) (by rw [value]; decide)
  have one : m=1 := by
    by_contra h
    have twice : 4∣b^2 := by simpa using pow_dvd_pow_of_dvd even 2
    have impossible : 4∣b^m := dvd_trans twice (pow_dvd_pow b (by omega))
    rw [value] at impossible
    omega
  subst m
  simp only [pow_one] at value
  subst b
  exact ⟨rfl,rfl,by rw [←eq]; decide⟩

end A208242.TripleCube

theorem OMA.solution : OMA.R_oeis_a208242_R1.H3 := by
  intro b m y base odd _ eq
  have value := (A208242.TripleCube.classify base odd.pos eq).2.2
  simp [value]
