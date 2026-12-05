import OMAStatements.S_mo_500081
import Mathlib

namespace MixedProof
open OMA.S_mo_500081 Polynomial

private theorem stage_iff {S : Type} [CommRing S] (I : Ideal S) (f : S) :
    IsSMulRegular (S ⧸ (I • (⊤ : Submodule S S))) f ↔ elimination I f = ⊥ := by
  let B := S ⧸ I
  let a : B := Ideal.Quotient.mk I f
  let p : Polynomial B := C a * X - 1
  let D := AdjoinRoot p
  let : IsLocalization.Away a D := IsLocalization.adjoin_inv a
  have mem_iff (z : B) : z ∈ elimination I f ↔ algebraMap B D z = 0 := by
    change C z ∈ Ideal.span {p} ↔ AdjoinRoot.mk p (C z) = 0
    rw [Ideal.mem_span_singleton, AdjoinRoot.mk_eq_zero]
  have ht : I • (⊤ : Submodule S S) = I := by
    change I • (⊤ : Ideal S) = I
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  rw [ht, isSMulRegular_iff_right_eq_zero_of_smul]
  change (∀ z : B, a * z = 0 → z = 0) ↔ _
  constructor
  · intro h
    apply le_antisymm _ bot_le
    intro z hz
    change z = 0
    have hp : Submonoid.powers a ≤ nonZeroDivisors B :=
      Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_left.mpr h)
    exact (IsLocalization.to_map_eq_zero_iff D hp).mp ((mem_iff z).mp hz)
  · intro h z hz
    have hm : algebraMap B D z = 0 :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers a) D z).mpr
        ⟨⟨a, Submonoid.mem_powers a⟩, hz⟩
    have hmem := (mem_iff z).mpr hm
    rwa [h, Ideal.mem_bot] at hmem

open OMA.S_mo_500081

private theorem mixed_constant_zero {R : Type} [CommRing R] {n : ℕ}
    (A : Fin n → Matrix (Fin n) (Fin n) R) (i : Fin n) :
    MvPolynomial.constantCoeff (mixed A i) = 0 := by
  classical
  unfold mixed
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  have hcard := (Finset.mem_powersetCard.mp ht).2
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  rw [map_prod]
  apply Finset.prod_eq_zero hj
  simp

private theorem mixed_regular_criterion {R : Type} [CommRing R] [Nontrivial R]
    {n : ℕ} (A : Fin n → Matrix (Fin n) (Fin n) R) :
    let F := List.ofFn (mixed A)
    RingTheory.Sequence.IsRegular (Poly R n) F ↔
      ∀ (i : ℕ) (h : i < F.length), elimination (Ideal.ofList (F.take i)) F[i] = ⊥ := by
  let F := List.ofFn (mixed A)
  change RingTheory.Sequence.IsRegular (Poly R n) F ↔ _
  have hker : Ideal.ofList F ≤
      RingHom.ker (MvPolynomial.constantCoeff : Poly R n →+* R) := by
    apply Ideal.span_le.mpr
    intro p hp
    change p ∈ List.ofFn (mixed A) at hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact mixed_constant_zero A i
  have hproper : Ideal.ofList F ≠ ⊤ :=
    ne_top_of_le_ne_top (RingHom.ker_ne_top _) hker
  constructor
  · intro h i hi
    exact (stage_iff (Ideal.ofList (F.take i)) F[i]).mp (h.regular_mod_prev i hi)
  · intro h
    refine ⟨⟨fun i hi => (stage_iff (Ideal.ofList (F.take i)) F[i]).mpr (h i hi)⟩, ?_⟩
    change (⊤ : Ideal (Poly R n)) ≠ Ideal.ofList F • ⊤
    rwa [Ideal.smul_eq_mul, Ideal.mul_top, ne_comm]

end MixedProof


/-! A dimension-four example separating regularity over ℚ from regularity over ℤ.
The characteristic-zero fiber consists of the origin. A nonzero integral class
annihilated by the fourth form proves failure of regularity directly. -/

namespace OMA.S_mo_500081.Example

open Matrix MvPolynomial

def basisMatrices : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![1,0,0,0; 0,1,0,0; 0,0,0,1; -1,0,-1,-1],
    1,
    !![1,0,0,0; 0,1,0,0; 0,-1,1,0; 0,-1,0,1],
    !![3,-1,0,1; 1,0,0,-1; 1,0,-1,-1; 1,0,0,-2]]

theorem determinants (i : Fin 4) : (basisMatrices i).det = 1 := by
  fin_cases i <;> norm_num [basisMatrices, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix, Fin.succAbove] <;> decide +kernel

noncomputable def mixedEval {K : Type*} [CommRing K] (i : Fin 4) (x : Fin 4 → K) : K :=
  MvPolynomial.aeval (((basisMatrices i).map (Int.castRingHom K)) *ᵥ x)
    (MvPolynomial.esymm (Fin 4) K (i.val+1))

private lemma evaluate1 {K : Type*} [CommRing K] (v : Fin 4 → K) :
    MvPolynomial.aeval v (MvPolynomial.esymm (Fin 4) K 1) = v 0+v 1+v 2+v 3 := by
  simp [MvPolynomial.esymm_one, Fin.sum_univ_succ]
  ring

private lemma evaluate2 {K : Type*} [CommRing K] (v : Fin 4 → K) :
    MvPolynomial.aeval v (MvPolynomial.esymm (Fin 4) K 2) =
      v 0*v 1+v 0*v 2+v 0*v 3+v 1*v 2+v 1*v 3+v 2*v 3 := by
  classical
  have cert : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide
  simp (disch := decide) [MvPolynomial.esymm, cert, Finset.sum_insert, Finset.prod_insert]
  ring

private lemma evaluate3 {K : Type*} [CommRing K] (v : Fin 4 → K) :
    MvPolynomial.aeval v (MvPolynomial.esymm (Fin 4) K 3) =
      v 0*v 1*v 2+v 0*v 1*v 3+v 0*v 2*v 3+v 1*v 2*v 3 := by
  classical
  have cert : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
      {{0,1,2},{0,1,3},{0,2,3},{1,2,3}} := by decide
  simp (disch := decide) [MvPolynomial.esymm, cert, Finset.sum_insert, Finset.prod_insert]
  ring

private lemma evaluate4 {K : Type*} [CommRing K] (v : Fin 4 → K) :
    MvPolynomial.aeval v (MvPolynomial.esymm (Fin 4) K 4) = v 0*v 1*v 2*v 3 := by
  classical
  have cert : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {{0,1,2,3}} := by decide
  simp (disch := decide) [MvPolynomial.esymm, cert, Finset.prod_insert]
  ring

theorem first_equation {K : Type*} [CommRing K] (x : Fin 4 → K) :
    mixedEval 0 x = x 1-x 2 := by
  change MvPolynomial.aeval _ (MvPolynomial.esymm _ _ 1) = _
  rw [evaluate1]
  simp [basisMatrices, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private lemma after_first {K : Type*} [CommRing K] (s t u : K) :
    mixedEval 1 ![s,t,t,u] = 2*s*t+s*u+t^2+2*t*u ∧
    mixedEval 2 ![s,t,t,u] = s*t*(u-t) ∧
    mixedEval 3 ![s,t,t,u] = (3*s-t+u)*(s-u)*(s-t-u)*(s-2*u) := by
  constructor
  · change MvPolynomial.aeval _ (MvPolynomial.esymm _ _ 2) = _
    rw [evaluate2]
    simp [basisMatrices,Matrix.mulVec,dotProduct,Matrix.one_apply]
    ring
  constructor
  · change MvPolynomial.aeval _ (MvPolynomial.esymm _ _ 3) = _
    rw [evaluate3]
    simp [basisMatrices,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    ring_nf
  · change MvPolynomial.aeval _ (MvPolynomial.esymm _ _ 4) = _
    rw [evaluate4]
    simp [basisMatrices,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    ring

/-- Over any field of characteristic zero, all four forms vanish only at zero. -/
theorem common_zero_char_zero {K : Type*} [Field K] [CharZero K] (x : Fin 4 → K)
    (hx : ∀ i, mixedEval i x = 0) : x = 0 := by
  have h1 := hx 0
  rw [first_equation,sub_eq_zero] at h1
  let s := x 0
  let t := x 1
  let u := x 3
  have ex : x = ![s,t,t,u] := by funext i; fin_cases i <;> simp [s,t,u,h1]
  have h2 := hx 1
  have h3 := hx 2
  have h4 := hx 3
  obtain ⟨f2,f3,f4⟩ := after_first s t u
  rw [ex,f2] at h2
  rw [ex,f3] at h3
  rw [ex,f4] at h4
  have ez : s=0 ∧ t=0 ∧ u=0 := by
    rcases (mul_eq_zero.mp h3) with st|ut
    · rcases (mul_eq_zero.mp st) with hs|ht
      · rw [hs] at h2 h4
        have et : t*(t+2*u)=0 := by linear_combination h2
        rcases mul_eq_zero.mp et with ht|ht
        · rw [ht] at h4
          ring_nf at h4
          exact ⟨hs,ht,by simpa using h4⟩
        · have et' : t= -2*u := by linear_combination ht
          rw [et'] at h4
          ring_nf at h4
          have hu : u=0 := by simpa using h4
          simp [hs,et',hu]
      · rw [ht] at h2 h4
        simp at h2
        rcases h2 with hs|hu
        · rw [hs] at h4
          ring_nf at h4
          exact ⟨hs,ht,by simpa using h4⟩
        · rw [hu] at h4
          ring_nf at h4
          exact ⟨by simpa using h4,ht,hu⟩
    · have eu := sub_eq_zero.mp ut
      rw [eu] at h2 h4
      have et : (3:K)*t*(s+t)=0 := by linear_combination h2
      rcases mul_eq_zero.mp et with ht|hs
      · have ht' : t=0 := by simpa using ht
        rw [ht'] at h4
        ring_nf at h4
        exact ⟨by simpa using h4,ht',eu.trans ht'⟩
      · have es : s= -t := by linear_combination hs
        rw [es] at h4
        ring_nf at h4
        have ht : t=0 := by simpa using h4
        simp [es,eu,ht]
  rw [ex,ez.1,ez.2.1,ez.2.2]
  funext i
  fin_cases i <;> rfl


/-- The two-dimensional family of common zeros in the characteristic-three
fiber, as an injective linear map. -/
def badPlane (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 4 → K) where
  toFun v := ![v 0,v 1,v 1,v 1]
  map_add' v w := by funext i; fin_cases i <;> rfl
  map_smul' z v := by funext i; fin_cases i <;> rfl

theorem badPlane_injective (K : Type*) [Field K] : Function.Injective (badPlane K) := by
  intro v w he
  funext i
  fin_cases i
  · exact congrFun he 0
  · exact congrFun he 1

theorem badPlane_zeros (K : Type*) [Field K] [CharP K 3] (v : Fin 2 → K) (i : Fin 4) :
    mixedEval i (badPlane K v) = 0 := by
  change mixedEval i ![v 0,v 1,v 1,v 1]=0
  have h3 : (3:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 3
  obtain ⟨e2,e3,e4⟩ := after_first (v 0) (v 1) (v 1)
  fin_cases i
  · change mixedEval 0 _ = 0
    rw [first_equation]; simp
  · change mixedEval 1 _ = 0
    rw [e2]
    linear_combination ((v 0)*(v 1)+(v 1)^2)*h3
  · change mixedEval 2 _ = 0
    rw [e3]; ring
  · change mixedEval 3 _ = 0
    rw [e4,h3]; ring

/-- Evaluation of the integer mixed forms in any commutative ring. -/
theorem aeval_mixed_integer {K : Type} [CommRing K] (i : Fin 4) (x : Fin 4 → K) :
    MvPolynomial.aeval x (mixed basisMatrices i) = mixedEval i x := by
  classical
  simp [mixed, mixedEval, MvPolynomial.esymm, Matrix.mulVec, dotProduct]

/-- Evaluation of the mixed forms with the matrices reduced to the coefficient ring. -/
theorem aeval_mixed {K : Type} [CommRing K] (i : Fin 4) (x : Fin 4 → K) :
    MvPolynomial.aeval x (mixed (fun j => (basisMatrices j).map (Int.castRingHom K)) i)
      = mixedEval i x := by
  classical
  simp [mixed, mixedEval, MvPolynomial.esymm, Matrix.mulVec, dotProduct]

private lemma annihilator {R : Type} [CommRing R] (s t u : R)
    (hF : 2*s*t+s*u+t^2+2*t*u=0) (hG : s*t*(u-t)=0) :
    mixedEval 3 ![s,t,t,u] * (s*t^2*(s+t))=0 := by
  have ht : (3:R)*(s*t^2*(s+t))=0 := by
    linear_combination s*t*hF-(s+2*t)*hG
  have hu : (u-t)*(s*t^2*(s+t))=0 := by
    linear_combination t*(s+t)*hG
  have hz : (3*s-t+u)*(s*t^2*(s+t))=0 := by
    linear_combination s*ht+hu
  rw [(after_first s t u).2.2]
  linear_combination (s-u)*(s-t-u)*(s-2*u)*hz

private abbrev P := Poly ℤ 4
private noncomputable abbrev f := mixed basisMatrices
private noncomputable abbrev witness : P := X 0 * X 1 ^ 2 * (X 0 + X 1)
private noncomputable abbrev prev : Ideal P := Ideal.ofList [f 0, f 1, f 2]

private lemma hom_mixed (K : Type) [CommRing K] (h : P →+* K) (i : Fin 4) :
    h (f i) = mixedEval i (fun j => h (X j)) := by
  let h' : P →ₐ[ℤ] K := { h with commutes' := by simp }
  exact (DFunLike.congr_fun (MvPolynomial.aeval_unique h') (f i)).trans
    (aeval_mixed_integer i (fun j => h (X j)))

private lemma witness_survives : witness ∉ prev := by
  let ev : P →+* ZMod 3 := (MvPolynomial.aeval (fun _ : Fin 4 => (1 : ZMod 3))).toRingHom
  have van (i : Fin 4) : ev (f i) = 0 := by
    change MvPolynomial.aeval (fun _ : Fin 4 => (1 : ZMod 3)) (f i) = 0
    rw [aeval_mixed_integer]
    have he : badPlane (ZMod 3) ![1,1] = fun _ => 1 := by
      funext j; fin_cases j <;> rfl
    rw [← he]
    exact badPlane_zeros (ZMod 3) ![1,1] i
  have ker : prev ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    intro p hp
    change p ∈ [f 0,f 1,f 2] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> apply van
  intro h
  have h2 : ev witness = 0 := ker h
  have two : ev witness = 2 := by simp [ev,witness]; rfl
  rw [two] at h2
  exact (by decide : (2 : ZMod 3) ≠ 0) h2

private lemma witness_killed : f 3 * witness ∈ prev := by
  let q := Ideal.Quotient.mk prev
  let y : Fin 4 → (P ⧸ prev) := fun j => q (X j)
  have h0 (i : Fin 4) (hi : f i ∈ [f 0,f 1,f 2]) : mixedEval i y = 0 := by
    rw [← hom_mixed _ q i]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hi)
  have h1 := h0 0 (by simp)
  rw [first_equation,sub_eq_zero] at h1
  let s := y 0
  let t := y 1
  let u := y 3
  have ex : y = ![s,t,t,u] := by funext i; fin_cases i <;> simp [s,t,u,h1]
  have h2 := h0 1 (by simp)
  have h3 := h0 2 (by simp)
  rw [ex,(after_first s t u).1] at h2
  rw [ex,(after_first s t u).2.1] at h3
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (f 3 * witness) = 0
  rw [map_mul,hom_mixed _ q 3]
  change mixedEval 3 y * q witness = 0
  have evw : q witness = s*t^2*(s+t) := by simp [witness,s,t,y]
  rw [ex,evw]
  exact annihilator s t u h2 h3

/-- The fourth of these mixed forms annihilates an explicitly nonzero class
modulo its three predecessors over the integers. -/
theorem integer_not_regular :
    ¬ RingTheory.Sequence.IsRegular (Poly ℤ 4) (List.ofFn (mixed basisMatrices)) := by
  intro h
  have inj := h.regular_mod_prev 3 (by decide)
  change IsSMulRegular (P ⧸ (prev • (⊤ : Submodule P P))) (f 3) at inj
  have ht : prev • (⊤ : Submodule P P) = prev := by
    change prev • (⊤ : Ideal P) = prev
    rw [Ideal.smul_eq_mul,Ideal.mul_top]
  rw [ht,isSMulRegular_iff_right_eq_zero_of_smul] at inj
  let q := Ideal.Quotient.mk prev
  change ∀ z : P ⧸ prev, q (f 3)*z=0 → z=0 at inj
  have killed : q (f 3) * q witness = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr witness_killed
  exact witness_survives (Ideal.Quotient.eq_zero_iff_mem.mp (inj (q witness) killed))

end OMA.S_mo_500081.Example

theorem OMA.solution : type_of% @OMA.S_mo_500081.main := by
  intro R _ _ n A
  exact MixedProof.mixed_regular_criterion A
