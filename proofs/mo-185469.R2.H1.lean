import OMAReductions.R_mo_185469_R2

-- Step mo-185469.R2.H1: hypothesis H1 of reduction mo-185469.R2
-- Credit: @apullin
-- The discriminant and cubic obstruction are suggested in Will Jagy's original question:
-- https://mathoverflow.net/questions/185469
-- Here the obstruction follows from explicit norms and the Minkowski bound.

open OMA.S_mo_185469

namespace LucasObstruction

def cubic {R : Type*} [CommRing R] (z : R) := z^3 + 3*z

def parNorm {R : Type*} [CommRing R] (a b : R) := a^2-a*b-b^2

def target {R : Type*} [CommRing R] (a b : R) := a^3+6*a^2*b-3*a*b^2+3*b^3

/-- Keeping the two adjacent Lucas values makes the six-step update polynomial. -/
theorem coordinates (j : ℕ) : ∃ a b : ℤ, parNorm a b = 1 ∧
    lucas (6*j) = 2*a^3-3*a^2*b+9*a*b^2-4*b^3 ∧
    lucas (6*j+1) = target a b := by
  induction j with
  | zero => exact ⟨1, 0, by decide, by decide, by decide⟩
  | succ j ih =>
    obtain ⟨a,b,h0,h1,h2⟩ := ih
    refine ⟨2*a+b,a+b,?_,?_,?_⟩
    · unfold parNorm at *; linear_combination h0
    · simp only [Nat.mul_succ, lucas, h1, h2, target]; ring
    · simp only [Nat.mul_succ, lucas, h1, h2, target]; ring

/-- Both unsigned exceptional subsequences come from the same norm-one conic. -/
theorem family (n : ℕ) :
    (∃ a b : ℤ, parNorm a b = 1 ∧ lucas (6*n+1) = target a b) ∧
    (∃ a b : ℤ, parNorm a b = 1 ∧ lucas (6*n+5) = target a b) := by
  obtain ⟨a,b,h0,h1,h2⟩ := coordinates n
  refine ⟨⟨a,b,h0,h2⟩,⟨-a,a+b,?_,?_⟩⟩
  · unfold parNorm at *; linear_combination h0
  · simp only [lucas, h1, h2, target]; ring

/-- Inverting the change of cubic generator. When the determinant vanishes,
its vanishing equation already gives a root, and the conic ensures `b ≠ 0`. -/
theorem root_change {K : Type*} [Field K] {a b z : K}
    (hn : parNorm a b = 1) (hz : cubic z = target a b) : ∃ t : K, cubic t = 1 := by
  let d := a^3+3*a*b^2-b^3
  by_cases h : d = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      have ha : a = 0 := by simpa [d] using h
      simp [parNorm,ha] at hn
    refine ⟨a/b,?_⟩
    unfold cubic
    field_simp [hb]
    dsimp [d] at h
    linear_combination h
  · let u := -b
    let v := a^2+b^2
    let c := -2*b*parNorm a b
    let w := u*z^2+v*z+c
    let N := parNorm a b
    let M := target a b
    have e : z^3+3*N*z-M=0 := by
      dsimp [N,M]; rw [hn]; simpa [cubic] using sub_eq_zero.mpr hz
    let q := u^3*z^3+3*u^2*v*z^2+(3*u^2*c+3*u*v^2-3*N*u^3)*z+
      v^3+6*u*v*c-9*N*u^2*v+M*u^3
    have hw : w^3+3*w*d^2-d^3=0 := by
      linear_combination (norm := (dsimp [w,d,q,u,v,c,N,M,parNorm,target]; ring)) q*e
    refine ⟨w/d,?_⟩
    unfold cubic
    field_simp [h]
    linear_combination hw

theorem no_mod_two : ∀ a b z : ZMod 2, parNorm a b = 1 → cubic z ≠ target a b := by
  decide

theorem no_mod_nine : ∀ a b z : ZMod 9, parNorm a b = 1 → cubic z ≠ target a b := by
  decide

end LucasObstruction

namespace LucasObstruction

/-- The uniform prime obstruction for the base cubic implies R2's H1. The
modulus nine covers the part of the quadratic form divisible by three. -/
theorem finish
    (obstruction : ∀ x y : ℤ, ¬(3:ℤ) ∣ x →
      (∀ p : ℕ, p.Prime → (p:ℤ) ∣ 4*x^2+3*x*y+9*y^2 → ∃ t : ZMod p, t^3+3*t=1) → False) :
    OMA.R_mo_185469_R2.H1 := by
  have localRoot (p : ℕ) (a b z : ℤ) (hn : parNorm a b = 1)
      (hd : (p:ℤ) ∣ cubic z - target a b) :
      parNorm (a : ZMod p) (b : ZMod p) = 1 ∧
      cubic (z : ZMod p) = target (a : ZMod p) (b : ZMod p) := by
    have hN := congrArg (Int.cast : ℤ → ZMod p) hn
    have hR := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    unfold parNorm at hN ⊢
    unfold cubic target at hR ⊢
    push_cast at hN hR
    exact ⟨hN, sub_eq_zero.mp hR⟩
  have impossible (x y z a b : ℤ) (hn : parNorm a b = 1)
      (hd : (4*x^2+3*x*y+9*y^2) ∣ cubic z - target a b) : False := by
    by_cases hx : (3:ℤ) ∣ x
    · obtain ⟨k,rfl⟩ := hx
      have h9 : (9:ℤ) ∣ 4*(3*k)^2+3*(3*k)*y+9*y^2 := ⟨4*k^2+k*y+y^2,by ring⟩
      have h := localRoot 9 a b z hn (h9.trans hd)
      exact no_mod_nine a b z h.1 h.2
    · apply obstruction x y hx
      intro p hp hq
      letI : Fact p.Prime := ⟨hp⟩
      have h := localRoot p a b z hn (hq.trans hd)
      exact root_change h.1 h.2
  have unsigned (x y z a b : ℤ) (hn : parNorm a b = 1) :
      f x y z ≠ target a b ∧ f x y z ≠ -target a b := by
    constructor
    · intro h
      apply impossible x y z a b hn
      exact ⟨-1,by unfold f cubic at *; linear_combination h⟩
    · intro h
      apply impossible x y (-z) a b hn
      exact ⟨1,by unfold f cubic at *; linear_combination -h⟩
  rintro m ⟨n, e | e | e | e⟩ ⟨x,y,z,hz⟩
  · obtain ⟨a,b,hn,hm⟩ := (family n).1
    exact (unsigned x y z a b hn).1 (hz.trans (e.trans hm))
  · obtain ⟨a,b,hn,hm⟩ := (family n).1
    exact (unsigned x y z a b hn).2 (hz.trans (e.trans (congrArg Neg.neg hm)))
  · obtain ⟨a,b,hn,hm⟩ := (family n).2
    exact (unsigned x y z a b hn).1 (hz.trans (e.trans hm))
  · obtain ⟨a,b,hn,hm⟩ := (family n).2
    exact (unsigned x y z a b hn).2 (hz.trans (e.trans (congrArg Neg.neg hm)))

end LucasObstruction

noncomputable section
open Polynomial Matrix Module
open scoped NumberField nonZeroDivisors

namespace JagyObstruction

abbrev QI := QuadraticAlgebra ℤ (-4) 1
abbrev QF := QuadraticAlgebra ℚ (-4) 1

instance : Fact (∀ r : ℚ, r ^ 2 ≠ (-4) + 1 * r) :=
  ⟨fun r h => by nlinarith [sq_nonneg (2 * r - 1)]⟩

instance : NumberField QF where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

def wI : QI := ⟨0,1⟩
def wF : QF := ⟨0,1⟩
def sI : QI := 2*wI-1

theorem wF_eq : wF ^ 2 = wF - 4 := by
  apply QuadraticAlgebra.ext <;> simp [wF, pow_two, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

theorem wF_integral : IsIntegral ℤ wF := by
  refine ⟨X^2-X+C 4, by monicity <;> norm_num, ?_⟩
  simpa [aeval_def, eval₂_sub, eval₂_add, eval₂_pow] using
    (show wF ^ 2 - wF + 4 = 0 by linear_combination wF_eq)

def g : QI[X] := X^3 + C sI * X^2 - C 6 * X - C sI
theorem g_monic : g.Monic := by unfold g; monicity <;> norm_num
theorem g_degree : g.natDegree = 3 := by unfold g; compute_degree <;> norm_num

abbrev A := AdjoinRoot g
def rA : QI →+* A := algebraMap QI A
def uA : A := AdjoinRoot.root g
def wA : A := rA wI
def sA : A := rA sI

theorem sA_eq : sA = 2*wA-1 := by simp [sA,sI,wA, map_ofNat rA]
theorem evalg {S : Type*} [CommRing S] (f : QI →+* S) (u : S) :
    g.eval₂ f u = u^3 + f sI * u^2 - 6*u - f sI := by
  unfold g
  simp [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, map_ofNat f]

theorem uA_eq : uA^3+sA*uA^2-6*uA-sA=0 := by
  have h := AdjoinRoot.eval₂_root g
  rw [evalg] at h
  exact h
theorem wA_eq : wA^2-wA+4=0 := by
  rw [wA, ← map_pow, ← map_sub, ← map_ofNat rA, ← map_add]
  rw [show wI ^ 2 - wI + 4 = 0 by decide, map_zero]

def sextic {Z : Type*} [CommRing Z] (z : Z) : Z :=
  z^6 - 9*z^5 + 33*z^4 - 63*z^3 + 69*z^2 - 45*z + 15

/-- The minimal polynomial of the integral generator `θ = w*u + u²`. -/
def F : ℤ[X] := X^6 - C 9*X^5 + C 33*X^4 - C 63*X^3 + C 69*X^2 - C 45*X + C 15

theorem F_monic : F.Monic := by unfold F; monicity <;> norm_num
theorem F_degree : F.natDegree = 6 := by unfold F; compute_degree <;> norm_num

theorem F_eis : F.IsEisensteinAt (Ideal.span {(3 : ℤ)}) := by
  apply F_monic.isEisensteinAt_of_mem_of_notMem
  · exact fun h => (by rw [Int.isUnit_iff]; decide : ¬ IsUnit (3 : ℤ)) (Ideal.span_singleton_eq_top.mp h)
  · intro n hn
    rw [F_degree] at hn
    interval_cases n <;> norm_num [F, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Ideal.mem_span_singleton]
  · rw [Ideal.span_singleton_pow]
    norm_num [F, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Ideal.mem_span_singleton]

theorem F_irr : Irreducible F := by
  refine F_eis.irreducible ((Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).2 ?_)
    F_monic.isPrimitive (by simp [F_degree])
  exact Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)

abbrev FQ := F.map (Int.castRingHom ℚ)
abbrev L := AdjoinRoot FQ

instance : Fact (Irreducible FQ) := ⟨(F_monic.irreducible_iff_irreducible_map_fraction_map).mp F_irr⟩
instance : NumberField L where
  to_charZero := inferInstance
  to_finiteDimensional := (F_monic.map (Int.castRingHom ℚ)).finite_adjoinRoot

def thL : L := AdjoinRoot.root FQ

theorem evalF {S : Type*} [CommRing S] (f : ℤ →+* S) (z : S) : F.eval₂ f z = sextic z := by
  unfold F sextic
  simp [eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, map_ofNat f]

theorem thL_eq : sextic thL = 0 := by
  have h := AdjoinRoot.eval₂_root FQ
  rw [Polynomial.eval₂_map, evalF] at h
  exact h

theorem thL_int : IsIntegral ℤ thL := by
  refine ⟨F,F_monic,?_⟩
  rw [evalF]; exact thL_eq
def PB : PowerBasis ℚ L := AdjoinRoot.powerBasis' (F_monic.map (Int.castRingHom ℚ))
theorem PB_dim : PB.dim = 6 := by
  change FQ.natDegree = 6
  rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)), F_degree]
theorem L_degree : finrank ℚ L = 6 := PB.finrank.trans PB_dim

def B : Basis (Fin 6) ℚ L := PB.basis.reindex (finCongr PB_dim)
theorem B_apply (j : Fin 6) : B j = thL ^ (j : ℕ) := by
  rw [B, Basis.reindex_apply, PB.basis_eq_pow]
  rfl


def wL : L := -2*thL^5 + 15*thL^4 - 44*thL^3 + 63*thL^2 - 51*thL + 23
def uL : L := thL^5 - 8*thL^4 + 25*thL^3 - 38*thL^2 + 32*thL - 15
theorem wL_eq : wL^2-wL+4=0 := by
  unfold wL
  have h := thL_eq
  unfold sextic at h
  linear_combination (4*thL^4 - 24*thL^3 + 53*thL^2 - 51*thL + 34)*h
theorem uL_eq : uL^3+(2*wL-1)*uL^2-6*uL-(2*wL-1)=0 := by
  unfold wL uL
  have h := thL_eq
  unfold sextic at h
  linear_combination (-3*thL^9 + 43*thL^8 - 271*thL^7 + 985*thL^6 - 2299*thL^5 + 3659*thL^4 - 4103*thL^3 + 3200*thL^2 - 1617*thL + 453)*h
theorem thL_gen : wL*uL+uL^2=thL := by
  unfold wL uL
  have h := thL_eq
  unfold sextic at h
  linear_combination (-thL^4 + 6*thL^3 - 13*thL^2 + 12*thL - 8)*h

def derivL : L := 6*thL^5 - 45*thL^4 + 132*thL^3 - 189*thL^2 + 138*thL - 45

theorem derivL_eq : aeval thL FQ.derivative = derivL := by
  simp [F, derivL, Polynomial.derivative_sub, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_X_pow, aeval_def, eval₂_mul, eval₂_add,
    eval₂_sub, eval₂_ofNat, eval₂_X_pow, eval₂_X]
  <;> ring

def dMat : Matrix (Fin 6) (Fin 6) ℚ := !![-45, -90, -135, -225, -405, -585;
  138, 225, 315, 540, 990, 1350;
  -189, -276, -396, -720, -1323, -1701;
  132, 189, 291, 549, 981, 1134;
  -45, -66, -108, -204, -342, -306;
  6, 9, 15, 27, 39, 9]

theorem dMat_eq : Algebra.leftMulMatrix B derivL = dMat := by
  have col (j : Fin 6) : derivL * B j = ∑ i, dMat i j • B i := by
    have h := thL_eq
    unfold sextic at h
    fin_cases j <;> simp [B_apply, dMat, Fin.sum_univ_succ, Algebra.smul_def, derivL]
    · ring
    · linear_combination (6)*h
    · linear_combination (6*thL + 9)*h
    · linear_combination (6*thL^2 + 9*thL + 15)*h
    · linear_combination (6*thL^3 + 9*thL^2 + 15*thL + 27)*h
    · linear_combination (6*thL^4 + 9*thL^3 + 15*thL^2 + 27*thL + 39)*h
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, col]
  simp [Finsupp.single_apply]

def dLower : Matrix (Fin 6) (Fin 6) ℚ := !![1, 0, 0, 0, 0, 0;
  -46/15, 1, 0, 0, 0, 0;
  21/5, -2, 1, 0, 0, 0;
  -44/15, 25/17, -230/153, 1, 0, 0;
  1, -8/17, 37/51, -246/161, 1, 0;
  -2/15, 1/17, -16/153, 103/161, -34/39, 1]
def dUpper : Matrix (Fin 6) (Fin 6) ℚ := !![-45, -90, -135, -225, -405, -585;
  0, -51, -99, -150, -252, -444;
  0, 0, -27, -75, -126, -132;
  0, 0, 0, -161/51, -439/17, -6502/51;
  0, 0, 0, 0, -585/161, -4665/161;
  0, 0, 0, 0, 0, -5/13]

set_option maxHeartbeats 1200000 in
theorem dMat_det : dMat.det = 273375 := by
  have decomp : dLower * dUpper = dMat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [dLower, dUpper, dMat, Matrix.mul_apply, Fin.sum_univ_succ]
  have hl : dLower.IsLowerTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
  have hu : dUpper.IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
  rw [← decomp, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hl,
    Matrix.det_of_isUpperTriangular hu]
  norm_num [dLower, dUpper, Fin.prod_univ_succ]

theorem F_discr : Algebra.discr ℚ PB.basis = -273375 := by
  have eqMin : minpoly ℚ PB.gen = FQ := AdjoinRoot.minpoly_powerBasis_gen_of_monic (F_monic.map _)
  rw [Algebra.discr_powerBasis_eq_norm, eqMin, L_degree]
  change (-1 : ℚ)^ (6 * (6 - 1) / 2 : ℕ) * Algebra.norm ℚ (aeval thL FQ.derivative) = _
  rw [derivL_eq, Algebra.norm_eq_matrix_det B, dMat_eq, dMat_det]
  norm_num

def qfMap : QF →ₐ[ℚ] L := QuadraticAlgebra.lift ⟨wL, by
  simp only [Algebra.smul_def, map_neg, map_ofNat, map_one, mul_one, one_mul]
  linear_combination wL_eq⟩

instance qAlgebra : Algebra QF L := qfMap.toRingHom.toAlgebra
instance : IsScalarTower ℚ QF L := IsScalarTower.of_algebraMap_eq fun x =>
  (qfMap.commutes x).symm

theorem QF_degree : finrank ℚ QF = 2 := by
  rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis (-4 : ℚ) 1), Fintype.card_fin]

theorem Lrel_degree : finrank QF L = 3 := by
  have h := Module.finrank_mul_finrank ℚ QF L
  rw [QF_degree, L_degree] at h
  omega



end JagyObstruction

open Polynomial Matrix Module
open scoped NumberField nonZeroDivisors
namespace JagyObstruction
open NumberField in
/-- A full lattice of integral elements has discriminant index squared and
its determinant clears the denominators of all integral elements. -/
theorem integralIndex {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℚ K) (hb : ∀ i, IsIntegral ℤ (b i)) :
    ∃ d : ℤ, Algebra.discr ℚ b = ((d^2 * discr K : ℤ) : ℚ) ∧
      ∀ z : 𝓞 K, d • (z : K) ∈ Submodule.span ℤ (Set.range b) := by
  classical
  let e := (integralBasis K).indexEquiv b
  let c (i : ι) : 𝓞 K := ⟨b i, hb i⟩
  let jb := (RingOfIntegers.basis K).reindex e
  let jbQ := (integralBasis K).reindex e
  let m := jb.toMatrix c
  have hm : jbQ.toMatrix b = m.map (Int.castRingHom ℚ) := by
    ext i j
    change (integralBasis K).repr (b j) (e.symm i) =
      (Int.castRingHom ℚ) ((RingOfIntegers.basis K).repr (c j) (e.symm i))
    exact integralBasis_repr_apply K (c j) (e.symm i)
  refine ⟨m.det, ?_, ?_⟩
  · conv_lhs => rw [← jbQ.toMatrix_map_vecMul b]
    rw [Algebra.discr_of_matrix_vecMul, hm]
    change ((Int.castRingHom ℚ).mapMatrix m).det ^ 2 * Algebra.discr ℚ ⇑jbQ = _
    rw [← RingHom.map_det, Basis.coe_reindex, Algebra.discr_reindex, ← coe_discr]
    simp only [Int.cast_mul,Int.cast_pow]
    rfl
  · intro z
    let v := m.adjugate *ᵥ (fun i => jb.repr z i)
    have eqz : (∑ i, v i • c i) = m.det • z := by
      apply jb.equivFun.injective
      ext i
      change (jb.repr (∑ j, v j • c j) i) = jb.repr (m.det • z) i
      simp only [map_sum, map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply]
      change (∑ j, v j • m i j) = m.det • jb.repr z i
      simp only [smul_eq_mul, mul_comm (v _)]
      change (m *ᵥ v) i = _
      simp [v, Matrix.mulVec_mulVec, Matrix.mul_adjugate]
    have ez := congrArg (algebraMap (𝓞 K) K) eqz
    simp only [map_sum, map_zsmul] at ez
    rw [← show (∑ i, v i • b i) = m.det • (z : K) from ez]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

abbrev QB := QuadraticAlgebra.basis (-4 : ℚ) 1

theorem QB_zero : QB 0 = (1 : QF) := by
  apply QB.repr.injective
  ext i
  fin_cases i <;> simp [QuadraticAlgebra.basis_repr_apply, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem QB_one : QB 1 = wF := by
  apply QB.repr.injective
  ext i
  fin_cases i <;> simp [QuadraticAlgebra.basis_repr_apply, wF]

theorem quadraticTrace (x : QF) : Algebra.trace ℚ QF x = 2*x.re+x.im := by
  rw [Algebra.trace_eq_matrix_trace QB]
  simp [Matrix.trace, Fin.sum_univ_two, Algebra.leftMulMatrix_eq_repr_mul,
    QB_zero, QB_one, QuadraticAlgebra.basis_repr_apply, wF, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  ring

theorem QB_discr : Algebra.discr ℚ QB = -15 := by
  have hmat : Algebra.traceMatrix ℚ QB = !![2,1;1,-7] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Algebra.traceMatrix_apply, Algebra.traceForm_apply, quadraticTrace, QB_zero,
        QB_one, wF, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  rw [Algebra.discr_def, hmat, Matrix.det_fin_two]
  norm_num

theorem QF_discr : NumberField.discr QF = -15 := by
  classical
  have h (i : Fin 2) : IsIntegral ℤ (QB i) := by
    fin_cases i
    · change IsIntegral ℤ (QB 0); rw [QB_zero]; exact isIntegral_one
    · change IsIntegral ℤ (QB 1); rw [QB_one]; exact wF_integral
  obtain ⟨d,hd,_⟩ := integralIndex QB h
  rw [QB_discr] at hd
  have de : (-15 : ℤ) = d^2 * NumberField.discr QF := by exact_mod_cast hd
  have dn := congrArg Int.natAbs de
  simp only [Int.natAbs_mul, Int.natAbs_pow] at dn
  change 15 = d.natAbs^2 * (NumberField.discr QF).natAbs at dn
  have dv : d.natAbs^2 ∣ 15 := ⟨_,dn⟩
  have le := Nat.le_of_dvd (by decide : 0 < 15) dv
  have bound : d.natAbs ≤ 3 := by nlinarith
  have d1 : d.natAbs = 1 :=
    (by decide : ∀ k : Fin 4, k.val^2 ∣ 15 → k.val=1) ⟨d.natAbs, Nat.lt_succ_of_le bound⟩ dv
  have ds : d^2 = 1 := by
    have h := (Int.natAbs_eq_iff_sq_eq (a := d) (b := 1)).mp d1
    simpa using h
  simpa [ds] using de.symm

theorem L_discr_mul : 3375 ∣ (NumberField.discr L).natAbs := by
  have hh := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    QF (𝓞 QF) L (𝓞 L)
  rw [Lrel_degree, QF_discr] at hh
  rw [hh]
  exact dvd_mul_left _ _

set_option maxHeartbeats 500000 in
theorem theta_nine (z : 𝓞 L) : (3 : ℤ)^2 • (z : L) ∈ Algebra.adjoin ℤ {PB.gen} := by
  obtain ⟨d,hd,hmem⟩ := integralIndex PB.basis
    (fun i => by rw [PB.basis_eq_pow]; exact thL_int.pow _)
  rw [F_discr] at hd
  have de : (-273375 : ℤ) = d^2 * NumberField.discr L := by exact_mod_cast hd
  have dn := congrArg Int.natAbs de
  simp only [Int.natAbs_mul, Int.natAbs_pow] at dn
  change 273375 = d.natAbs^2 * (NumberField.discr L).natAbs at dn
  obtain ⟨c,hc⟩ := L_discr_mul
  rw [hc, ← mul_left_comm, show (273375 : ℕ) = 3375 * 81 by decide] at dn
  have dn' : 81 = d.natAbs^2*c := Nat.eq_of_mul_eq_mul_left (by decide) dn
  have div : d.natAbs^2 ∣ 81 := ⟨_,dn'⟩
  have le := Nat.le_of_dvd (by decide : 0 < 81) div
  have bound : d.natAbs ≤ 9 := by nlinarith
  have ddiv : d.natAbs ∣ 9 :=
    (by decide : ∀ k : Fin 10, k.val^2 ∣ 81 → k.val ∣ 9) ⟨d.natAbs, Nat.lt_succ_of_le bound⟩ div
  obtain ⟨k,hk⟩ := Int.dvd_natCast.mpr ddiv
  change (9 : ℤ) = d*k at hk
  have hh : d • (z : L) ∈ Algebra.adjoin ℤ {PB.gen} := by
    have sub : Submodule.span ℤ (Set.range PB.basis) ≤ (Algebra.adjoin ℤ {PB.gen}).toSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [PB.basis_eq_pow]
      exact (Algebra.adjoin ℤ {PB.gen}).pow_mem (Algebra.self_mem_adjoin_singleton _ _) _
    exact sub (hmem z)
  rw [show (3 : ℤ)^2 = k*d by rw [mul_comm, ← hk]; norm_num, mul_smul]
  exact (Algebra.adjoin ℤ {PB.gen}).smul_mem hh _

set_option maxHeartbeats 500000 in
theorem theta_integral_adjoin (z : 𝓞 L) : (z : L) ∈ Algebra.adjoin ℤ {thL} := by
  have hi : IsIntegral ℤ PB.gen := thL_int
  have hm : F = minpoly ℤ PB.gen := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
    have hf : minpoly ℚ PB.gen = FQ :=
      AdjoinRoot.minpoly_powerBasis_gen_of_monic (F_monic.map (Int.castRingHom ℚ))
    exact hf.symm.trans (minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (S := L) ℚ hi)
  have hp : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)
  have hh : (minpoly ℤ PB.gen).IsEisensteinAt (Ideal.span {(3:ℤ)}) := hm ▸ F_eis
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt (R := ℤ) (K := ℚ) (L := L)
    (p := (3:ℤ)) (B := PB) (n := 2) (z := (z : L)) hp hi (NumberField.RingOfIntegers.isIntegral_coe z) (theta_nine z) hh

end JagyObstruction

open Polynomial Matrix Module
open scoped NumberField nonZeroDivisors
namespace JagyObstruction
open NumberField

theorem qiCoords (a b : ℤ) : (⟨a,b⟩ : QI) = (a : QI) + (b : QI)*wI := by
  apply QuadraticAlgebra.ext <;> simp [wI]

def wO : 𝓞 QF := ⟨wF,wF_integral⟩

def qHom : QI →ₐ[ℤ] (𝓞 QF) := QuadraticAlgebra.lift ⟨wO, by
  apply (IsFractionRing.injective (𝓞 QF) QF)
  change wF*wF = (-4 : ℤ) • (1 : QF) + (1 : ℤ) • wF
  simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_one, mul_one, one_mul]
  linear_combination wF_eq⟩

@[simp] theorem qHom_w : qHom wI = wO := by simp [qHom,wI,QuadraticAlgebra.lift]

theorem qHom_inj : Function.Injective qHom := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  rw [qiCoords a b, qiCoords c d] at eq
  simp only [map_add, map_mul, map_intCast, qHom_w] at eq
  have ee := congrArg (algebraMap (𝓞 QF) QF) eq
  simp only [map_add, map_mul, map_intCast] at ee
  change (a : QF)+(b : QF)*wF = (c : QF)+(d : QF)*wF at ee
  have h1 := congrArg QuadraticAlgebra.re ee
  have h2 := congrArg QuadraticAlgebra.im ee
  simp [wF] at h1 h2
  exact by congr <;> exact_mod_cast (by assumption)

theorem qHom_surj : Function.Surjective qHom := by
  intro z
  let k : QI →ₐ[ℤ] QF := (algebraMap (𝓞 QF) QF).toIntAlgHom.comp qHom
  have hz (i : Fin 2) : IsIntegral ℤ (QB i) := by
    fin_cases i
    · change IsIntegral ℤ (QB 0); rw [QB_zero]; exact isIntegral_one
    · change IsIntegral ℤ (QB 1); rw [QB_one]; exact wF_integral
  obtain ⟨d, hd, hmem⟩ := integralIndex QB hz
  rw [QB_discr, QF_discr] at hd
  have de : (-15 : ℤ) = d^2 * -15 := by exact_mod_cast hd
  have ds : d^2 = 1 := by omega
  have spanle : Submodule.span ℤ (Set.range QB) ≤ k.range.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change QB 0 ∈ k.range.toSubmodule
      exact ⟨1, by simp [k,QB_zero]⟩
    · change QB 1 ∈ k.range.toSubmodule
      exact ⟨wI, by simp [k,QB_one]; rfl⟩
  have h := spanle (hmem z)
  replace h := k.range.toSubmodule.smul_mem d h
  rw [smul_smul, ← sq, ds, one_smul] at h
  obtain ⟨r,hr⟩ := h
  refine ⟨r,(IsFractionRing.injective (𝓞 QF) QF) ?_⟩
  exact hr

def eqQ : QI ≃+* (𝓞 QF) := RingEquiv.ofBijective qHom.toRingHom ⟨qHom_inj,qHom_surj⟩

@[simp] theorem eqQ_w : eqQ wI = wO := qHom_w

@[simp] theorem qfMap_w : qfMap wF = wL := by
  change (0:ℚ) • (1:L) + (1:ℚ) • wL = wL
  simp

def thO : 𝓞 L := ⟨thL,thL_int⟩
def uO : 𝓞 L := thO ^ 5 - 8 * thO ^ 4 + 25 * thO ^ 3 - 38 * thO ^ 2 + 32 * thO - 15

theorem uO_coe : (uO:L) = uL := by
  simp only [uO,uL,map_pow,map_mul,map_add,map_sub,map_ofNat]
  change thL ^ 5 - 8 * thL ^ 4 + 25 * thL ^ 3 - 38 * thL ^ 2 + 32 * thL - 15 = _
  ring

def oMap : QI →+* (𝓞 L) := (algebraMap (𝓞 QF) (𝓞 L)).comp eqQ

theorem oMap_w : ((oMap wI : 𝓞 L) : L) = wL := by
  change qfMap ((eqQ wI : 𝓞 QF) : QF) = wL
  rw [eqQ_w]; exact qfMap_w

theorem oMap_s : ((oMap sI : 𝓞 L) : L) = 2*wL-1 := by
  simp only [sI,map_mul,map_sub,map_one,map_ofNat,oMap_w]

def aHom : A →+* (𝓞 L) := AdjoinRoot.lift oMap uO (by
  rw [evalg]
  apply (IsFractionRing.injective (𝓞 L) L)
  simpa only [map_pow,map_mul,map_add,map_sub,map_zero,map_ofNat,uO_coe,oMap_s] using uL_eq)

@[simp] theorem aHom_r (r : QI) : aHom (rA r) = oMap r := by
  exact AdjoinRoot.lift_of _

@[simp] theorem aHom_u : aHom uA = uO := by simp [aHom,uA]

theorem aHom_theta : aHom (wA*uA+uA^2) = thO := by
  apply (IsFractionRing.injective (𝓞 L) L)
  simpa only [map_mul,map_add,map_pow,wA,aHom_r,aHom_u,oMap_w,uO_coe, show (thO:L)=thL from rfl] using thL_gen

def aAB : Basis (Fin 3) QI A := (AdjoinRoot.powerBasis' g_monic).basis.reindex (finCongr g_degree)

theorem aAB_apply (i : Fin 3) : aAB i = uA ^ (i : ℕ) := by
  rw [aAB,Basis.reindex_apply,(AdjoinRoot.powerBasis' g_monic).basis_eq_pow]
  rfl

instance : Module.Free QI A := .of_basis aAB
instance : Module.Finite QI A := .of_basis aAB

def aIntBasis := (QuadraticAlgebra.basis (-4 : ℤ) 1).smulTower aAB
instance : Module.Free ℤ A := .of_basis aIntBasis
instance : Module.Finite ℤ A := .of_basis aIntBasis

theorem A_rank : Module.finrank ℤ A=6 := by
  rw [Module.finrank_eq_card_basis aIntBasis]
  decide

theorem aHom_surj : Function.Surjective aHom := by
  intro z
  have hh := theta_integral_adjoin z
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hh
  obtain ⟨p,hp⟩ := hh
  refine ⟨Polynomial.aeval (wA*uA+uA^2) p, (IsFractionRing.injective (𝓞 L) L) ?_⟩
  let k := ((algebraMap (𝓞 L) L).comp aHom).toIntAlgHom
  change k (aeval (wA*uA+uA^2) p) = (z : L)
  rw [← Polynomial.aeval_algHom_apply]
  change aeval ((algebraMap (𝓞 L) L) (aHom (wA*uA+uA^2))) p = _
  rwa [aHom_theta]

def eqA : A ≃+* (𝓞 L) := RingEquiv.ofBijective aHom
  (OrzechProperty.bijective_of_surjective_of_finrank_le aHom.toIntAlgHom.toLinearMap aHom_surj
    (by rw [A_rank, NumberField.RingOfIntegers.rank, L_degree]))

theorem eq_compat : (algebraMap (𝓞 QF) (𝓞 L)).comp eqQ =
    (eqA : A →+* 𝓞 L).comp (algebraMap QI A) := by
  apply RingHom.ext
  intro r
  exact (aHom_r r).symm


end JagyObstruction

open Polynomial Matrix Module
open scoped NumberField nonZeroDivisors
namespace JagyObstruction
open NumberField

def av (a b c : QI) : A := rA a + rA b*uA + rA c*uA^2

theorem av_repr (a b c : QI) (i : Fin 3) : aAB.repr (av a b c) i = ![a,b,c] i := by
  have h : av a b c = ∑ j : Fin 3, (![a,b,c] : Fin 3 → QI) j • aAB j := by
    simp [av,aAB_apply, Fin.sum_univ_succ, Algebra.smul_def, rA, add_assoc]
  rw [h]
  simp [Finsupp.single_apply]

theorem av_all (x : A) : ∃ a b c, av a b c = x := by
  refine ⟨aAB.repr x 0, aAB.repr x 1, aAB.repr x 2, aAB.repr.injective ?_⟩
  apply Finsupp.ext
  intro i
  rw [av_repr]
  fin_cases i <;> rfl

theorem ui_mul (a b c : QI) : av a b c * uA = av (sI*c) (a+6*c) (b-sI*c) := by
  unfold av
  simp only [map_mul, map_add, map_sub, map_ofNat]
  have he : rA sI = sA := rfl
  rw [he]
  linear_combination (rA c)*uA_eq

theorem ui_mul_sq (a b c : QI) : av a b c * uA^2 =
    av (sI*b-sI^2*c) (6*b-5*sI*c) (a-sI*b+(6+sI^2)*c) := by
  rw [pow_two, ← mul_assoc, ui_mul, ui_mul]
  unfold av
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat]
  ring

theorem sI_sq : sI^2 = -15 := by decide

def normC {S : Type*} [CommRing S] (s a b c : S) : S :=
  a^3 - 3*a^2*c - 6*a*b^2 + 6*a*c^2 + 15*b^2*c - 15*c^3 +
    s*(-a^2*b+3*a*b*c+b^3-6*b*c^2)

theorem relativeNorm (a b c : QI) : Algebra.norm QI (av a b c) = normC sI a b c := by
  let M : Matrix (Fin 3) (Fin 3) QI :=
    !![a,sI*c,sI*b-sI^2*c; b,a+6*c,6*b-5*sI*c; c,b-sI*c,a-sI*b+(6+sI^2)*c]
  have hM : Algebra.leftMulMatrix aAB (av a b c) = M := by
    apply Matrix.ext
    intro i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, aAB_apply]
    fin_cases j
    · change aAB.repr (av a b c * uA^0) i = M i 0
      rw [pow_zero,mul_one,av_repr]
      fin_cases i <;> rfl
    · change aAB.repr (av a b c * uA^1) i = M i 1
      rw [pow_one,ui_mul,av_repr]
      fin_cases i <;> rfl
    · change aAB.repr (av a b c * uA^2) i = M i 2
      rw [ui_mul_sq,av_repr]
      fin_cases i <;> rfl
  rw [Algebra.norm_eq_matrix_det aAB, hM, Matrix.det_fin_three]
  change a*(a+6*c)*(a-sI*b+(6+sI^2)*c)-a*(6*b-5*sI*c)*(b-sI*c)
    -(sI*c)*b*(a-sI*b+(6+sI^2)*c)+(sI*c)*(6*b-5*sI*c)*c
    +(sI*b-sI^2*c)*b*(b-sI*c)-(sI*b-sI^2*c)*(a+6*c)*c = _
  unfold normC
  linear_combination (a^2*c+2*a*c^2-b^2*c+c^3)*sI_sq

theorem normQ (x : QI) : Algebra.norm ℤ x = QuadraticAlgebra.norm x := by
  exact QuadraticAlgebra.det_toLinearMap_eq_norm x

theorem normQ_coords (x : QI) : QuadraticAlgebra.norm x = x.re^2+x.re*x.im+4*x.im^2 := by
  rw [QuadraticAlgebra.norm_def]; ring

theorem normQ_nonneg (x : QI) : 0 ≤ QuadraticAlgebra.norm x := by
  rw [normQ_coords]
  nlinarith [sq_nonneg (2*x.re+x.im), sq_nonneg x.im]

theorem normQ_unit {x : QI} (h : IsUnit x) : x = 1 ∨ x = -1 := by
  have hn := h.map (QuadraticAlgebra.norm : QI →* ℤ)
  rcases Int.isUnit_iff.mp hn with eq | eq
  · rw [normQ_coords] at eq
    have hi : x.im = 0 := by
      by_contra hi
      have hI : 1 ≤ x.im^2 := by
        rcases lt_or_gt_of_ne hi with hn | hp
        · have hh : (1:ℤ) ≤ -x.im := by omega
          nlinarith [mul_self_le_mul_self (by norm_num : (0:ℤ) ≤ 1) hh]
        · have hh : (1:ℤ) ≤ x.im := by omega
          nlinarith [mul_self_le_mul_self (by norm_num : (0:ℤ) ≤ 1) hh]
      nlinarith [sq_nonneg (2*x.re+x.im)]
    rw [hi] at eq
    have ea : x.re^2=1 := by simpa using eq
    rcases sq_eq_one_iff.mp ea with e | e
    · exact Or.inl (QuadraticAlgebra.ext e hi)
    · exact Or.inr (QuadraticAlgebra.ext e (by simpa only [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one, neg_zero] using hi))
  · have := normQ_nonneg x
    omega

theorem absoluteNorm (z : A) : Algebra.norm ℤ z = QuadraticAlgebra.norm (Algebra.norm QI z) := by
  rw [← normQ, Algebra.norm_norm]

abbrev Q3 := QuadraticAlgebra (ZMod 3) (-4) 1

def reduce3 : QI →+* Q3 where
  toFun x := ⟨x.re,x.im⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp

theorem normC_mod3 : ∀ a b c d e f : ZMod 3,
    let n := normC (⟨-1,2⟩ : Q3) ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    n.re^2+n.re*n.im+4*n.im^2 ≠ 0 → n.im = 0 := by decide

/-- A relative norm prime to 3 has zero `w` coordinate modulo 3. -/
theorem norm_scalar (z : A) (h : ¬ (3:ℤ) ∣ QuadraticAlgebra.norm (Algebra.norm QI z)) :
    (3 : ℤ) ∣ (Algebra.norm QI z).im := by
  obtain ⟨a,b,c,rfl⟩ := av_all z
  rw [relativeNorm, normQ_coords] at *
  let n := normC sI a b c
  have hn : reduce3 n = normC (⟨-1,2⟩ : Q3) (reduce3 a) (reduce3 b) (reduce3 c) := by
    simp only [n,normC,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
    rfl
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd n.im 3).mp
  change (reduce3 n).im = 0
  rw [hn]
  refine normC_mod3 _ _ _ _ _ _ ?_
  let k := normC (⟨-1,2⟩ : Q3) (reduce3 a) (reduce3 b) (reduce3 c)
  change k.re^2+k.re*k.im+4*k.im^2 ≠ 0
  dsimp only [k]
  rw [← hn]
  intro he
  apply h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  push_cast
  exact he

lemma rAw : rA wI = wA := rfl
lemma rAs : rA sI = sA := rfl

def c0 : A := av (4) (1 - 2*wI) (-1)
theorem c0_root : c0^3+3*c0-1=0 := by
  unfold c0 av
  simp only [map_intCast,map_ofNat,map_one,map_add,map_sub,map_neg,map_mul, rAw,rAs,sA_eq]
  have h := uA_eq
  rw [sA_eq] at h
  linear_combination (-uA^3 + uA^2*(2 - 4*wA) + uA*(-4*wA^2 + 4*wA + 5) + 10*wA - 5)*h+(-4*uA^2 - 8*uA*wA + 4*uA + 20)*wA_eq

def c1 : A := av (2*wI - 3) (wI + 4) (1 - wI)
theorem c1_root : c1^3+3*c1-1=0 := by
  unfold c1 av
  simp only [map_intCast,map_ofNat,map_one,map_add,map_sub,map_neg,map_mul, rAw,rAs]
  have h := uA_eq
  rw [sA_eq] at h
  linear_combination (uA^3*(-wA^3 + 3*wA^2 - 3*wA + 1) + uA^2*(2*wA^4 - 4*wA^3 + 15*wA^2 - 26*wA + 13) + uA*(-4*wA^5 + 10*wA^4 - 37*wA^3 + 43*wA^2 - 70*wA + 58) + 8*wA^6 - 24*wA^5 + 94*wA^4 - 151*wA^3 + 258*wA^2 - 187*wA + 127)*h+(87*uA^2 + 206*uA + wA^5*(16 - 16*uA^2) + wA^4*(40*uA^2 + 40*uA - 40) + wA^3*(-128*uA^2 - 80*uA + 108) + wA^2*(158*uA^2 + 240*uA - 128) + wA*(-191*uA^2 - 211*uA + 115) - 41)*wA_eq

def c2 : A := av (-2*wI - 1) (wI - 5) (wI)
theorem c2_root : c2^3+3*c2-1=0 := by
  unfold c2 av
  simp only [map_intCast,map_ofNat,map_one,map_add,map_sub,map_neg,map_mul, rAw,rAs]
  have h := uA_eq
  rw [sA_eq] at h
  linear_combination (uA^3*wA^3 + uA^2*(-2*wA^4 + 4*wA^3 - 15*wA^2) + uA*(4*wA^5 - 10*wA^4 + 37*wA^3 - 48*wA^2 + 75*wA) - 8*wA^6 + 24*wA^5 - 94*wA^4 + 145*wA^3 - 249*wA^2 + 180*wA - 125)*h+(-50*uA^2 - 195*uA + wA^5*(16*uA^2 - 16) + wA^4*(-40*uA^2 - 40*uA + 40) + wA^3*(128*uA^2 + 80*uA - 108) + wA^2*(-146*uA^2 - 240*uA + 116) + wA*(179*uA^2 + 189*uA - 103) + 30)*wA_eq


end JagyObstruction

open Polynomial Matrix Module
open scoped NumberField nonZeroDivisors
namespace JagyObstruction

open Ideal NumberField UniqueFactorizationMonoid
open scoped Real
abbrev SO := 𝓞 L
abbrev RO := 𝓞 QF

lemma absoluteNormO (x : A) : Algebra.norm ℤ (eqA x) =
    QuadraticAlgebra.norm (Algebra.norm QI x) := by
  exact (Algebra.norm_eq_of_algEquiv eqA.toIntAlgEquiv x).trans (absoluteNorm x)

lemma av_add_int (a b c : QI) (m : ℤ) : av a b c + (m:A) = av (a+(m:QI)) b c := by
  simp only [av,map_add,map_intCast]; ring

lemma named_norms :
    Algebra.norm ℤ (eqA wA) = 64 ∧ Algebra.norm ℤ (1-eqA wA) = 64 ∧
    Algebra.norm ℤ (eqA c0-1) = 9 ∧ Algebra.norm ℤ (eqA c0+1) = 25 ∧
    Algebra.norm ℤ (eqA c1+1) = 25 ∧ Algebra.norm ℤ (eqA c2+1) = 25 := by
  have w0 : wA = av wI 0 0 := by simp [wA,av]
  have w1 : 1-wA = av (1-wI) 0 0 := by simp [wA,av]
  have normv (a b c : QI) : Algebra.norm ℤ (eqA (av a b c)) =
      QuadraticAlgebra.norm (normC sI a b c) := by rw [absoluteNormO,relativeNorm]
  have normv' (a b c : QI) (m : ℤ) : Algebra.norm ℤ (eqA (av a b c) + (m:SO)) =
      QuadraticAlgebra.norm (normC sI (a+(m:QI)) b c) := by
    rw [← map_intCast eqA m,← map_add,av_add_int,normv]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [w0,normv]; decide
  · rw [← map_one eqA,← map_sub,w1,normv]; decide
  · have h : Algebra.norm ℤ (eqA c0 + ((-1:ℤ):SO)) = 9 := by
      rw [c0,normv']; decide
    simpa only [Int.cast_neg, Int.cast_one, sub_eq_add_neg] using h
  · change Algebra.norm ℤ (eqA c0 + ((1:ℤ):SO)) = 25
    rw [c0,normv']; decide
  · change Algebra.norm ℤ (eqA c1 + ((1:ℤ):SO)) = 25
    rw [c1,normv']; decide
  · change Algebra.norm ℤ (eqA c2 + ((1:ℤ):SO)) = 25
    rw [c2,normv']; decide

lemma absNorm_equal_of_le {T : Type*} [CommRing T] [IsDedekindDomain T]
    [Module.Free ℤ T] [Module.Finite ℤ T] {I J : Ideal T} (h : I ≤ J)
    (he : I.absNorm = J.absNorm) (hn : J.absNorm ≠ 0) : I=J := by
  obtain ⟨K,hK⟩ := Ideal.dvd_iff_le.mpr h
  have e := congrArg Ideal.absNorm hK
  rw [he,map_mul] at e
  have ek : K.absNorm = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
    simpa using e.symm
  rw [Ideal.absNorm_eq_one_iff.mp ek,mul_top] at hK
  exact hK

lemma square_principal (P : Ideal SO) (hN : P.absNorm ≠ 0) (a : SO)
    (ha : a ∈ P^2) (h : (Algebra.norm ℤ a).natAbs = P.absNorm^2) :
    (P^2).IsPrincipal := by
  have e : Ideal.span {a} = P^2 := absNorm_equal_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr ha)
    (by rw [Ideal.absNorm_span_singleton,map_pow,h]) (by rw [map_pow]; positivity)
  rw [← e]
  infer_instance

lemma discr_abs_bound : (NumberField.discr L).natAbs ≤ 273375 := by
  obtain ⟨d,hd,_⟩ := integralIndex PB.basis (fun i => by rw [PB.basis_eq_pow]; exact thL_int.pow _)
  rw [F_discr] at hd
  have de : (-273375 : ℤ) = d^2*NumberField.discr L := by exact_mod_cast hd
  have e := congrArg Int.natAbs de
  simp only [Int.natAbs_mul, Int.natAbs_pow] at e
  change 273375 = d.natAbs^2*(NumberField.discr L).natAbs at e
  exact Nat.le_of_dvd (by decide) ⟨d.natAbs^2, e.trans (Nat.mul_comm _ _)⟩

lemma minkowski_small (C : ClassGroup SO) : ∃ I : (Ideal SO)⁰,
    ClassGroup.mk0 I = C ∧ (I : Ideal SO).absNorm ≤ 16 := by
  obtain ⟨I,hI,hB⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  refine ⟨I,hI,?_⟩
  rw [L_degree] at hB
  have hplaces := InfinitePlace.card_add_two_mul_card_eq_rank (K := L)
  rw [L_degree] at hplaces
  have hc : InfinitePlace.nrComplexPlaces L ≤ 3 := by omega
  have hb : (4 / Real.pi : ℝ) ≤ 200 / 157 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_gt_d2]
  have hpow : (4 / Real.pi : ℝ) ^ InfinitePlace.nrComplexPlaces L ≤ (200 / 157 : ℝ)^3 :=
    (pow_le_pow_left₀ (by positivity) hb _).trans (pow_le_pow_right₀ (by norm_num) hc)
  have hs : Real.sqrt |(NumberField.discr L : ℝ)| ≤ 523 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h : ((NumberField.discr L).natAbs : ℝ) ≤ (273375 : ℝ) := by exact_mod_cast discr_abs_bound
    simpa [show (523:ℝ)^2 = 273529 by norm_num, Nat.cast_natAbs, Int.cast_abs] using h.trans (by norm_num : (273375:ℝ) ≤ 273529)
  have h17 : ((I : Ideal SO).absNorm : ℝ) < 17 := hB.trans_lt (calc
    _ ≤ (200 / 157 : ℝ)^3 * ((Nat.factorial 6 : ℝ)/ (6:ℝ)^6 * 523) := by gcongr <;> norm_num
    _ < 17 := by norm_num)
  exact Nat.lt_succ_iff.mp (by exact_mod_cast h17)

lemma res_card (P : Ideal SO) : Nat.card (SO ⧸ P) = P.absNorm := rfl

lemma normTwo {T : Type*} [Field T] [Fintype T] [CharP T 2] (v : T)
    (hv : v^3+3*v-1=0) : 7 ∣ Fintype.card T - 1 := by
  have h2 : (2:T)=0 := CharP.cast_eq_zero T 2
  have vt : v^3+v+1=0 := by
    linear_combination hv + (1-v)*h2
  have vne0 : v ≠ 0 := by rintro rfl; simpa using vt
  have vne1 : v ≠ 1 := by
    rintro rfl
    have : (1 : T) = 0 := by linear_combination vt-h2
    exact one_ne_zero this
  have v7 : v^7=1 := by
    linear_combination (v^4-v^2-v+1)*vt+(v^2-1)*h2
  have ho : orderOf v = 7 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_of_pow_eq_one v7) with h|h
    · exact (vne1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  rw [← ho]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one v vne0)

lemma resGen (P : Ideal SO) [P.IsMaximal] {p : ℕ} [CharP (SO ⧸ P) p]
    (hw : ∃ z : ℤ, Ideal.Quotient.mk P (eqA wA) = (z : SO ⧸ P))
    (hu : Ideal.Quotient.mk P (eqA uA) = 0) :
    Function.Surjective (ZMod.castHom (dvd_refl p) (SO ⧸ P)) := by
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a,b,c,he⟩ := av_all (eqA.symm x)
  have he' : x = eqA (av a b c) := by rw [he,RingEquiv.apply_symm_apply]
  obtain ⟨v,hv⟩ := hw
  rcases a with ⟨a,b'⟩
  refine ⟨(a+b'*v : ℤ),?_⟩
  rw [map_intCast,he',qiCoords a b']
  simp only [Int.cast_add,Int.cast_mul,av,map_add,map_mul,map_pow,map_intCast,rAw,hu,hv,
    zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]

lemma norm_excludes {p : ℕ} (hp : Nat.Prime p) (P : Ideal SO) [P.IsMaximal]
    (hn : P.absNorm = p) (hc : (p : SO) ∈ P)
    (h : ∀ v : ZMod p, v^2-v+4 ≠ 0) : False := by
  letI : CharP (SO ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr
    (by simpa using (Ideal.Quotient.eq_zero_iff_mem).mpr hc)
  letI : Finite (SO ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp (hn ▸ hp.ne_zero)
  letI : Fintype (SO ⧸ P) := Fintype.ofFinite _
  have card : Fintype.card (SO ⧸ P) = p := by rw [← Nat.card_eq_fintype_card,res_card,hn]
  let e := ZMod.ringEquiv (SO ⧸ P) card
  let w := Ideal.Quotient.mk P (eqA wA)
  have hw : w^2-w+4=0 := by
    simpa only [w,map_pow,map_sub,map_add,map_zero,map_ofNat,RingHom.comp_apply] using
      congrArg (fun x : A => Ideal.Quotient.mk P (eqA x)) wA_eq
  exact h (e.symm w) (by simpa only [map_pow,map_sub,map_add,map_zero,map_ofNat] using congrArg e.symm hw)

end JagyObstruction

open Polynomial Matrix Module
open scoped NumberField nonZeroDivisors
namespace JagyObstruction
open Ideal NumberField UniqueFactorizationMonoid

lemma residueRoots (P : Ideal SO) [P.IsMaximal] (p : ℕ) [CharP (SO ⧸ P) p] :
    let f : A →+* SO ⧸ P := (Ideal.Quotient.mk P).comp eqA
    (f wA)^2-f wA+4=0 ∧ (f sA)^2 = -15 ∧
    f sA = 2*f wA-1 ∧ (f uA)^3+f sA*(f uA)^2-6*f uA-f sA=0 := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [map_pow,map_sub,map_add,map_ofNat,map_zero,RingHom.comp_apply] using
      congrArg (fun x : A => Ideal.Quotient.mk P (eqA x)) wA_eq
  · have e : sA^2 = -15 := by simp [sA, ← map_pow, sI_sq, map_neg, map_ofNat]
    simpa only [map_pow,map_neg,map_ofNat,RingHom.comp_apply] using congrArg (fun x : A => Ideal.Quotient.mk P (eqA x)) e
  · simpa only [map_mul,map_sub,map_ofNat,map_one,RingHom.comp_apply] using
      congrArg (fun x : A => Ideal.Quotient.mk P (eqA x)) sA_eq
  · simpa only [map_pow,map_sub,map_add,map_mul,map_ofNat,map_zero,RingHom.comp_apply] using
      congrArg (fun x : A => Ideal.Quotient.mk P (eqA x)) uA_eq

lemma res_char (P : Ideal SO) [P.IsMaximal] {p : ℕ} (hp : p.Prime) (h : (p:SO) ∈ P) :
    CharP (SO ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr
    (by simpa using (Ideal.Quotient.eq_zero_iff_mem).mpr h)

lemma square_nat_mem (P : Ideal SO) {n m : ℕ} (h : n^2=m) (hn : (n:SO) ∈ P) : (m:SO) ∈ P^2 := by
  have e := Ideal.pow_mem_pow hn 2
  rw [← Nat.cast_pow,h] at e
  exact e

lemma square_2 (P : Ideal SO) [P.IsMaximal] {n : ℕ} (hn : 0<n) (h4 : n≤4)
    (h : P.absNorm = 2^n) (hp : (2 : SO) ∈ P) : (P^2).IsPrincipal := by
  letI : Field (SO ⧸ P) := Ideal.Quotient.field P
  letI := res_char P (by decide : Nat.Prime 2) hp
  have nc : P.absNorm ≠ 0 := by rw [h]; positivity
  letI : Finite (SO ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp nc
  letI : Fintype (SO ⧸ P) := Fintype.ofFinite _
  let f : A →+* SO ⧸ P := (Ideal.Quotient.mk P).comp eqA
  have hc : Fintype.card (SO ⧸ P) = 2^n := by rw [← Nat.card_eq_fintype_card,res_card,h]
  have rt : (f c0)^3+3*f c0-1=0 := by simpa only [map_pow,map_add,map_sub,map_mul,
      map_ofNat,map_one,map_zero] using congrArg f c0_root
  have d := normTwo (f c0) rt
  rw [hc] at d
  have nn : n=3 := (by decide : ∀ k : Fin 5, 0<k.val → 7 ∣ 2^k.val-1 → k.val=3)
    ⟨n,Nat.lt_succ_of_le h4⟩ hn d
  rw [nn] at h
  have w := (residueRoots P 2).1
  change (f wA)^2-f wA+4=0 at w
  have h2 : (2 : SO ⧸ P)=0 := CharP.cast_eq_zero _ 2
  have wprod : f wA*(f wA-1)=0 := by linear_combination w-2*h2
  have eqw : (eqA wA : SO)*(1-eqA wA)=4 := by
    have h0 := congrArg eqA wA_eq
    simp only [map_pow,map_sub,map_add,map_ofNat,map_zero,RingHom.comp_apply] at h0
    linear_combination -h0
  have four : (4:SO) ∈ P^2 := square_nat_mem P (by decide) hp
  rcases mul_eq_zero.mp wprod with w0 | w1
  · have ha : eqA wA ∈ P := (Ideal.Quotient.eq_zero_iff_mem).mp w0
    have hsq := Ideal.pow_mem_pow ha 2
    have he : eqA wA = 4+(eqA wA)^2 := by linear_combination eqw
    refine square_principal P nc (eqA wA) ?_ (by norm_num [named_norms.1,h])
    rw [he]; exact (P^2).add_mem four hsq
  · have ha : 1-eqA wA ∈ P := by
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      simp only [map_sub,map_one]
      change 1-f wA=0
      linear_combination -w1
    have hsq := Ideal.pow_mem_pow ha 2
    have he : 1-eqA wA = 4+(1-eqA wA)^2 := by linear_combination eqw
    refine square_principal P nc (1-eqA wA) ?_ (by norm_num [named_norms.2.1,h])
    rw [he]; exact (P^2).add_mem four hsq

lemma s_mem_square_aux (P : Ideal SO) (h : eqA sA ∈ P) : (15 : SO) ∈ P^2 := by
  have e : sA^2 = -15 := by simp [sA,← map_pow,sI_sq,map_neg,map_ofNat]
  have q := Ideal.pow_mem_pow h 2
  rw [← map_pow,e,map_neg,map_ofNat] at q
  exact (P^2).neg_mem_iff.mp q

lemma square_3 (P : Ideal SO) [P.IsMaximal] (hp : (3 : SO) ∈ P) : (P^2).IsPrincipal := by
  letI : Field (SO ⧸ P) := Ideal.Quotient.field P
  letI := res_char P (by decide : Nat.Prime 3) hp
  let f : A →+* SO ⧸ P := (Ideal.Quotient.mk P).comp eqA
  have h3 : (3 : SO ⧸ P)=0 := CharP.cast_eq_zero _ 3
  obtain ⟨_, hs, hw, hu⟩ := residueRoots P 3
  change (f sA)^2 = -15 at hs
  change f sA = 2*f wA-1 at hw
  change (f uA)^3+f sA*(f uA)^2-6*f uA-f sA=0 at hu
  have hs0 : f sA=0 := by
    by_contra hn
    exact pow_ne_zero 2 hn (by linear_combination hs-5*h3)
  have hw2 : f wA=2 := by linear_combination -2*hw+2*hs0-(f wA)*h3
  have hu0 : f uA=0 := by
    by_contra hn
    rw [hs0] at hu
    exact pow_ne_zero 3 hn (by linear_combination hu+2*(f uA)*h3)
  have nn : P.absNorm=3 := by
    let m := ZMod.castHom (dvd_refl 3) (SO ⧸ P)
    have surj := resGen P ⟨2, by exact hw2⟩ hu0
    let E := Equiv.ofBijective m ⟨ZMod.castHom_injective (SO ⧸ P), surj⟩
    rw [← res_card, ← Nat.card_congr E]
    simp
  have S3 : (3 : SO) ∈ P^2 := by
    have q := s_mem_square_aux P ((Ideal.Quotient.eq_zero_iff_mem).mp hs0)
    have h9 : (9:SO) ∈ P^2 := square_nat_mem P (by decide) hp
    have h := (P^2).sub_mem (Ideal.mul_mem_left _ 2 h9) q
    norm_num at h
    exact h
  have e : eqA c0-1 = 3-(eqA uA)^2-(eqA sA)*(eqA uA) := by
    simp only [c0,av,rAw,sA_eq,map_one,map_ofNat,map_neg,map_pow,map_mul,map_add,map_sub] <;> ring
  have mu : eqA uA ∈ P := (Ideal.Quotient.eq_zero_iff_mem).mp hu0
  have ms : eqA sA ∈ P := (Ideal.Quotient.eq_zero_iff_mem).mp hs0
  refine square_principal P (by rw [nn]; decide) (eqA c0-1) ?_ (by norm_num [named_norms.2.2.1,nn])
  rw [e]
  exact (P^2).sub_mem ((P^2).sub_mem S3 (Ideal.pow_mem_pow mu 2))
    (by simpa [pow_two] using Ideal.mul_mem_mul ms mu)

lemma square_5 (P : Ideal SO) [P.IsMaximal] (hp : (5 : SO) ∈ P) (nn : P.absNorm=5) :
    (P^2).IsPrincipal := by
  letI : Field (SO ⧸ P) := Ideal.Quotient.field P
  letI := res_char P (by decide : Nat.Prime 5) hp
  let f : A →+* SO ⧸ P := (Ideal.Quotient.mk P).comp eqA
  have h5 : (5 : SO ⧸ P)=0 := CharP.cast_eq_zero _ 5
  obtain ⟨_, hs, hw, hu⟩ := residueRoots P 5
  change (f sA)^2 = -15 at hs
  change f sA = 2*f wA-1 at hw
  change (f uA)^3+f sA*(f uA)^2-6*f uA-f sA=0 at hu
  have hs0 : f sA=0 := by
    by_contra hn
    exact pow_ne_zero 2 hn (by linear_combination hs-3*h5)
  have hw3 : f wA=3 := by linear_combination -3*hw+3*hs0-(f wA)*h5
  have hsplit : (f uA)*(f uA-1)*(f uA+1)=0 := by
    rw [hs0] at hu
    linear_combination hu+(f uA)*h5
  have S5 : (5 : SO) ∈ P^2 := by
    have q := s_mem_square_aux P ((Ideal.Quotient.eq_zero_iff_mem).mp hs0)
    have h25 : (25:SO) ∈ P^2 := square_nat_mem P (by decide) hp
    have h := (P^2).sub_mem (Ideal.mul_mem_left _ 2 q) h25
    norm_num at h
    exact h
  have gen (t : A) (ht : t^3+3*t-1=0) (hv : f t+1=0) (h25 : Algebra.norm ℤ (eqA t+1)=25) :
      (P^2).IsPrincipal := by
    let a := eqA t+1
    have ha : a ∈ P := (Ideal.Quotient.eq_zero_iff_mem).mp (by simpa [a,f] using hv)
    have h0 := congrArg eqA ht
    simp only [map_pow,map_sub,map_mul,map_add,map_ofNat,map_one,map_zero] at h0
    have eq : a*(a^2-3*a)+6*a=5 := by dsimp [a]; linear_combination h0
    have h1 : a^2-3*a ∈ P := P.sub_mem (by simpa only [pow_two] using P.mul_mem_left a ha)
      (Ideal.mul_mem_left _ 3 ha)
    have h2 : a*(a^2-3*a) ∈ P^2 := by simpa [pow_two] using Ideal.mul_mem_mul ha h1
    have hh := (P^2).sub_mem S5 h2
    rw [← eq,add_sub_cancel_left] at hh
    have h3 := (P^2).sub_mem hh (Ideal.mul_mem_right a _ S5)
    have h4 : 6*a-5*a=a := by ring
    rw [h4] at h3
    exact square_principal P (by rw [nn]; decide) _ h3 (by simp [a,h25,nn])
  have vals (a b c : QI) : f (av a b c) = f (rA a)+f (rA b)*f uA+f (rA c)*(f uA)^2 := by simp [av]
  rcases mul_eq_zero.mp hsplit with h | h
  · rcases mul_eq_zero.mp h with h | h
    · refine gen c0 c0_root ?_ named_norms.2.2.2.1
      simp [c0,vals,h,map_ofNat]
      linear_combination h5
    · refine gen c2 c2_root ?_ named_norms.2.2.2.2.2
      have hv := sub_eq_zero.mp h
      simp only [c2,vals,map_ofNat,map_sub,map_mul,map_add,map_neg,map_one,rAw,hv,hw3]
      linear_combination -h5
  · refine gen c1 c1_root ?_ named_norms.2.2.2.2.1
    have hv : f uA = -1 := eq_neg_of_add_eq_zero_left h
    simp only [c1,vals,map_ofNat,map_sub,map_mul,map_add,map_neg,map_one,rAw,hv,hw3]
    linear_combination -h5

lemma smallPrimeSquare (P : Ideal SO) [P.IsMaximal] (hP : P.absNorm ≤ 16) :
    (P^2).IsPrincipal := by
  obtain ⟨p,n,hn,hp,hprime,hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have bd : p^n ≤ 16 := hN ▸ hP
  have pbd : p ≤ 16 := (Nat.le_self_pow (by omega) _).trans bd
  have nbd : n ≤ 4 := by
    by_contra! h
    have he : (2 : ℕ)^5 ≤ p^n :=
      (Nat.pow_le_pow_right (by decide) (show 5≤n by omega)).trans
      (Nat.pow_le_pow_left hprime.two_le n)
    omega
  have possibilities : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 :=
    (by decide : ∀ k : Fin 17, k.val.Prime → k.val=2 ∨ k.val=3 ∨ k.val=5 ∨
      k.val=7 ∨ k.val=11 ∨ k.val=13) ⟨p,Nat.lt_succ_of_le pbd⟩ hprime
  have normp (hh : 5 ≤ p) : P.absNorm=p := by
    have e : n=1 := by
      by_contra! h
      have e' : (5:ℕ)^2 ≤ p^n :=
        (Nat.pow_le_pow_right (by decide) (show 2≤n by omega)).trans (Nat.pow_le_pow_left hh n)
      omega
    simpa [e] using hN
  rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl
  · exact square_2 P hn nbd hN hp
  · exact square_3 P hp
  · exact square_5 P hp (normp (by decide))
  · exact (norm_excludes hprime P (normp (by decide)) hp (by decide)).elim
  · exact (norm_excludes hprime P (normp (by decide)) hp (by decide)).elim
  · exact (norm_excludes hprime P (normp (by decide)) hp (by decide)).elim

lemma ideal_square_from_small_primes {T : Type*} [CommRing T]
    [IsDedekindDomain T] [Module.Free ℤ T] [Module.Finite ℤ T]
    (J : (Ideal T)⁰) (bound : ℕ) (hB : (J : Ideal T).absNorm ≤ bound)
    (hs : ∀ P : Ideal T, P.IsMaximal → P.absNorm ≤ bound → (P^2).IsPrincipal) :
    ((J : Ideal T)^2).IsPrincipal := by
  have hJz : (J : Ideal T) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
  rw [← Ideal.prod_normalizedFactors_eq_self hJz]
  refine Multiset.prod_induction (fun K : Ideal T => (K^2).IsPrincipal) _ ?_ ?_ ?_
  · intro a b ha hb
    rw [mul_pow]
    obtain ⟨u,hu⟩ := ha.principal
    obtain ⟨v,hv⟩ := hb.principal
    rw [hu,hv,Ideal.span_singleton_mul_span_singleton]
    infer_instance
  · rw [one_pow,Ideal.one_eq_top]; exact top_isPrincipal
  · intro P hP
    obtain ⟨prime,le⟩ := ((Ideal.mem_normalizedFactors_iff hJz).mp hP)
    have nz : P ≠ ⊥ := by
      intro e
      exact hJz (le_bot_iff.mp (e ▸ le))
    exact hs P (prime.isMaximal nz) ((Nat.le_of_dvd
      (Ideal.absNorm_pos_of_nonZeroDivisors J) (Ideal.absNorm_dvd_absNorm_of_le le)).trans hB)

lemma principal_square_of_class {T : Type*} [CommRing T] [IsDedekindDomain T]
    (I J : (Ideal T)⁰) (hJ : ClassGroup.mk0 J = ClassGroup.mk0 I)
    (pJ : ((J : Ideal T)^2).IsPrincipal) : ((I : Ideal T)^2).IsPrincipal := by
  obtain ⟨i,hi⟩ := I
  obtain ⟨j,hj⟩ := J
  have qi : i^2 ∈ (Ideal T)⁰ := pow_mem hi 2
  have qj : j^2 ∈ (Ideal T)⁰ := pow_mem hj 2
  let mk : (Ideal T)⁰ →* ClassGroup T := ClassGroup.mk0
  have cj : mk ⟨j^2,qj⟩ = 1 := (ClassGroup.mk0_eq_one_iff (I := j^2) qj).2 pJ
  apply (ClassGroup.mk0_eq_one_iff (I := i^2) qi).1
  change mk ⟨i^2,qi⟩ = 1
  calc
    mk ⟨i^2,qi⟩ = mk ⟨i,hi⟩ ^ 2 := by
      simpa only [SubmonoidClass.mk_pow] using mk.map_pow ⟨i,hi⟩ 2
    _ = mk ⟨j,hj⟩ ^ 2 := congrArg (fun z : ClassGroup T => z^2) hJ.symm
    _ = mk ⟨j^2,qj⟩ := by
      simpa only [SubmonoidClass.mk_pow] using (mk.map_pow ⟨j,hj⟩ 2).symm
    _ = 1 := cj

/-- Minkowski reduces the class group to small prime ideals, whose squares are principal. -/
lemma every_square (I : (Ideal SO)⁰) : ((I : Ideal SO)^2).IsPrincipal := by
  obtain ⟨J,hJ,hB⟩ := minkowski_small (ClassGroup.mk0 I)
  apply principal_square_of_class I J hJ
  apply ideal_square_from_small_primes J 16 hB
  intro P hP hN
  letI : P.IsMaximal := hP
  exact smallPrimeSquare P hN

end JagyObstruction

open Polynomial Matrix Module
open scoped NumberField nonZeroDivisors
namespace JagyObstruction
open Ideal NumberField UniqueFactorizationMonoid

lemma eq_smul (a : QI) (z : A) : eqA (a • z) = eqQ a • eqA z := by
  simp only [Algebra.smul_def,map_mul]
  congr 1
  exact (RingHom.congr_fun eq_compat a).symm

def compositeBasis : Basis (Fin 3) RO SO := Basis.ofEquivFun {
  toFun z i := eqQ (aAB.equivFun (eqA.symm z) i)
  invFun b := eqA (aAB.equivFun.symm (fun i => eqQ.symm (b i)))
  left_inv z := by simp
  right_inv b := by
    funext i
    simp only [RingEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply,RingEquiv.apply_symm_apply]
  map_add' x y := by funext i; simp
  map_smul' a z := by
    have he : eqA.symm (a • z) = eqQ.symm a • eqA.symm z := by
      apply eqA.injective
      simp [eq_smul]
    funext i
    simp [he,Pi.smul_apply,smul_eq_mul] }

instance : Module.Free RO SO := .of_basis compositeBasis

lemma relNormO (z : SO) : Algebra.intNorm RO SO z = eqQ (Algebra.norm QI (eqA.symm z)) := by
  rw [Algebra.intNorm_eq_norm]
  have q := Algebra.norm_eq_of_equiv_equiv eqQ eqA eq_compat (eqA.symm z)
  rw [RingEquiv.apply_symm_apply] at q
  rw [q,RingEquiv.apply_symm_apply]

lemma explicitRoot {T : Type*} [Field T] {s z : T} (hs : s^2 = -15) (hn : s ≠ 0)
    (hz : z^3+3*z-1=0) : ∃ v : T, v^3+s*v^2-6*v-s=0 := by
  refine ⟨(z^2-2*z+7)/s,?_⟩
  field_simp [hn]
  rw [show s^4=(s^2)^2 by ring,hs,mul_zero]
  linear_combination (z^3 - 6*z^2 + 15*z - 13)*hz

/-- A cubic root lifts a prime ideal with relative norm equal to the original ideal. -/
lemma lift_norm_prime (P : Ideal RO) [P.IsMaximal] {p : ℕ}
    (hp : p.Prime) (hc : (p : RO) ∈ P) (h3 : p ≠ 3)
    (hv : p ≠ 5 → ∃ z : ZMod p, z^3+3*z=1) :
    ∃ J : Ideal SO, Ideal.relNorm RO J = P := by
  letI : Field (RO ⧸ P) := Ideal.Quotient.field P
  letI : CharP (RO ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr
    (by simpa using (Ideal.Quotient.eq_zero_iff_mem).mpr hc)
  let f : QI →+* (RO ⧸ P) := (Ideal.Quotient.mk P).comp eqQ
  let s := f sI
  have hs : s^2 = -15 := by simp [s, ← map_pow, sI_sq, map_ofNat]
  obtain ⟨v,he⟩ : ∃ v : RO ⧸ P, v^3+s*v^2-6*v-s=0 := by
    by_cases h5 : p=5
    · subst p
      have h := CharP.cast_eq_zero (RO ⧸ P) 5
      have ns : s = 0 := by
        by_contra hn
        exact pow_ne_zero 2 hn (by linear_combination hs-3*h)
      exact ⟨0, by simp [ns]⟩
    · have sn : s ≠ 0 := by
        intro e
        rw [e,zero_pow (by decide),eq_comm,neg_eq_zero] at hs
        have hd : p ∣ 15 := (CharP.cast_eq_zero_iff (RO ⧸ P) p 15).mp hs
        rcases hp.dvd_mul.mp (show p ∣ 3*5 from hd) with hh | hh
        · exact h3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hh)
        · exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hh)
      obtain ⟨t,ht⟩ := hv h5
      let j := ZMod.castHom (dvd_refl p) (RO ⧸ P)
      apply explicitRoot hs sn (z := j t)
      simpa only [map_pow,map_add,map_mul,map_ofNat,map_one,sub_eq_zero] using congrArg j ht
  let f1 : A →+* (RO ⧸ P) := AdjoinRoot.lift f v (by rw [evalg]; exact he)
  let m : SO →+* (RO ⧸ P) := f1.comp eqA.symm
  have cm : m.comp (algebraMap RO SO) = Ideal.Quotient.mk P := by
    ext r
    obtain ⟨z,rfl⟩ := eqQ.surjective r
    change m ((algebraMap RO SO) (eqQ z)) = _
    rw [show (algebraMap RO SO) (eqQ z) = eqA (rA z) from RingHom.congr_fun eq_compat z]
    simp [m,f1,rA,AdjoinRoot.algebraMap_eq,f]
  have surj : Function.Surjective m := by
    intro x
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨algebraMap RO SO r,RingHom.congr_fun cm r⟩
  let J := RingHom.ker m
  have le : Ideal.relNorm RO J ≤ P := by
    refine (Ideal.relNorm_le_comap RO J).trans ?_
    intro r hr
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rw [← RingHom.congr_fun cm r]
    exact hr
  have e : J.absNorm = P.absNorm := Nat.card_congr (m.quotientKerEquivOfSurjective surj).toEquiv
  have nz : P.absNorm ≠ 0 := by
    exact Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.IsMaximal.ne_bot_of_isIntegral_int P))
  exact ⟨J, absNorm_equal_of_le le ((Ideal.absNorm_relNorm RO SO J).trans e) nz⟩

lemma formNorm (x y : ℤ) :
    QuadraticAlgebra.norm (⟨x+3*y,-x⟩ : QI) = 4*x^2+3*x*y+9*y^2 := by
  rw [normQ_coords]; change (x+3*y)^2+(x+3*y)*(-x)+4*(-x)^2=_; ring

lemma beta_props (x y : ℤ) (hx : ¬(3:ℤ) ∣ x) :
    ¬ (3:ℤ) ∣ QuadraticAlgebra.norm (⟨x+3*y,-x⟩ : QI) ∧
    ¬ (3:ℤ) ∣ ((⟨x+3*y,-x⟩ : QI)^2).im := by
  have x0 : (x:ZMod 3) ≠ 0 := fun h => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp h)
  constructor
  · rw [formNorm]
    intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
    push_cast at hz
    have he : (x:ZMod 3)^2=0 := by
      simpa only [show (4:ZMod 3)=1 by decide, show (3:ZMod 3)=0 by decide,
        show (9:ZMod 3)=0 by decide, one_mul, zero_mul, add_zero] using hz
    exact (pow_ne_zero 2 x0) he
  · rw [pow_two,QuadraticAlgebra.im_mul]
    change ¬ (3:ℤ) ∣ (x+3*y)*(-x)+(-x)*(x+3*y)+1*(-x)*(-x)
    intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h
    push_cast at hz
    simp only [show (3:ZMod 3)=0 by decide, zero_mul, add_zero, one_mul] at hz
    exact (pow_ne_zero 2 x0) (by linear_combination -hz)

lemma norm_mem_beta {x y : ℤ} (hx : ¬ (3:ℤ) ∣ x)
    (hr : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ 4*x^2+3*x*y+9*y^2 → ∃ t : ZMod p, t^3+3*t=1) :
    ∃ I : Ideal SO, Ideal.relNorm RO I = Ideal.span {eqQ (⟨x+3*y,-x⟩ : QI)} := by
  classical
  let b : QI := ⟨x+3*y,-x⟩
  let B : Ideal RO := Ideal.span {eqQ b}
  have hq : ¬ (3:ℤ) ∣ QuadraticAlgebra.norm b := (beta_props x y hx).1
  have hz : B ≠ ⊥ := by
    rw [ne_eq,Ideal.span_singleton_eq_bot, map_eq_zero_iff _ eqQ.injective]
    intro h; exact hq (by simp [h])
  have hB : B.absNorm = (QuadraticAlgebra.norm b).natAbs := by
    rw [Ideal.absNorm_span_singleton]
    exact congrArg Int.natAbs ((Algebra.norm_eq_of_algEquiv eqQ.toIntAlgEquiv b).trans (normQ b))
  change ∃ I : Ideal SO, Ideal.relNorm RO I=B
  rw [← Ideal.prod_normalizedFactors_eq_self hz]
  refine Multiset.prod_induction (fun Q : Ideal RO => ∃ I : Ideal SO, Ideal.relNorm RO I=Q)
    _ ?_ ?_ ?_
  · rintro a b ⟨I,hI⟩ ⟨J,hJ⟩
    exact ⟨I*J, by rw [map_mul,hI,hJ]⟩
  · exact ⟨1, map_one _⟩
  · intro P hp
    obtain ⟨pp,le⟩ := (Ideal.mem_normalizedFactors_iff hz).mp hp
    have hn : P ≠ ⊥ := by intro h; exact hz (le_bot_iff.mp (h ▸ le))
    letI : P.IsMaximal := pp.isMaximal hn
    obtain ⟨p,n,hnp,hp0,hpprime,hpow⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have hpd : (p:ℤ) ∣ QuadraticAlgebra.norm b := by
      apply Int.natCast_dvd.mpr
      rw [← hB]
      exact (dvd_pow_self p hnp.ne').trans (hpow ▸ Ideal.absNorm_dvd_absNorm_of_le le)
    have h3 : p ≠ 3 := by intro e; subst p; exact hq hpd
    refine lift_norm_prime P hpprime hp0 h3 (fun _ => hr p hpprime ?_)
    exact (formNorm x y) ▸ hpd

/-- At least one prime divisor of the quadratic form obstructs the base cubic. -/
lemma obstruction {x y : ℤ} (hx : ¬ (3:ℤ) ∣ x)
    (hr : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ 4*x^2+3*x*y+9*y^2 → ∃ t : ZMod p, t^3+3*t=1) : False := by
  let b : QI := ⟨x+3*y,-x⟩
  obtain ⟨I,hI⟩ := norm_mem_beta hx hr
  change Ideal.relNorm RO I = Ideal.span {eqQ b} at hI
  have hqw := beta_props x y hx
  change ¬ (3:ℤ) ∣ QuadraticAlgebra.norm b ∧ ¬ (3:ℤ) ∣ (b^2).im at hqw
  have hi : I ≠ 0 := by
    intro h
    rw [h,map_zero,Ideal.zero_eq_bot,eq_comm,Ideal.span_singleton_eq_bot, map_eq_zero_iff _ eqQ.injective] at hI
    exact hqw.1 (by simp [hI])
  obtain ⟨a,ha⟩ := (every_square ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩).principal
  change I^2 = Ideal.span {a} at ha
  have hh : Ideal.span {eqQ (Algebra.norm QI (eqA.symm a))} = Ideal.span {eqQ (b^2)} := by
    rw [← relNormO, ← Ideal.relNorm_singleton,← ha,map_pow,hI,map_pow eqQ b 2,← Ideal.span_singleton_pow]
  have ass := Ideal.span_singleton_eq_span_singleton.mp hh
  obtain ⟨u,hu⟩ := ass
  have lu : IsUnit (eqQ.symm (u : RO)) := u.isUnit.map eqQ.symm.toMonoidHom
  have he := congrArg eqQ.symm hu
  simp only [map_mul, RingEquiv.symm_apply_apply] at he
  have cases : Algebra.norm QI (eqA.symm a) = b^2 ∨ Algebra.norm QI (eqA.symm a) = -b^2 := by
    rcases normQ_unit lu with e | e <;> simp [e] at he
    · exact Or.inl he
    · right
      first | exact he | linear_combination -he
  have bn : ¬ (3:ℤ) ∣ QuadraticAlgebra.norm (Algebra.norm QI (eqA.symm a)) := by
    rcases cases with e | e <;> rw [e]
    all_goals
      simp only [map_pow,QuadraticAlgebra.norm_neg]
      intro h
      exact hqw.1 ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).dvd_of_dvd_pow h)
  have im := norm_scalar _ bn
  rcases cases with e | e <;> rw [e] at im
  · exact hqw.2 im
  · exact hqw.2 (dvd_neg.mp (by simpa only [QuadraticAlgebra.im_neg] using im))

end JagyObstruction


theorem OMA.solution : OMA.R_mo_185469_R2.H1 := by
  apply LucasObstruction.finish
  intro x y hx h
  exact JagyObstruction.obstruction hx h
