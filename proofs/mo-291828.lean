import OMAStatements.S_mo_291828
import Mathlib

/-!
Solution of mo-291828: a finite extension `A ⊆ B` of domains with `A` integrally closed and
trivial Kaehler differentials has `B` integrally closed.

Idea. `B` is formally unramified and of finite type over `A`, so there is an element
`e = ∑ b i ⊗ c i` of `B ⊗[A] B` with `∑ b i * c i = 1` and `(1 ⊗ r) * e = (r ⊗ 1) * e` for all
`r` in `B` (Mathlib: `Algebra.FormallyUnramified.elem`). With `K`, `L` the fraction fields, `L`
is finite over `K`, and for every `x` in `L` one gets the trace formula
`x = ∑ b i * Tr_{L/K} (c i * x)`. If `x` is integral over `B`, then each `c i * x` is integral
over `A`, so its trace is an element of `K` integral over `A`, hence lies in `A`; so `x` is in `B`.
The noetherian hypotheses are not used.
-/

namespace OMA.P291828

open TensorProduct

section key

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
  [Algebra A B] [Algebra A K] [Algebra A L] [Algebra B L] [Algebra K L]
  [IsScalarTower A B L] [IsScalarTower A K L]

omit [IsScalarTower A K L] in
lemma algB_smul (a : A) (c : B) : algebraMap B L (a • c) = a • algebraMap B L c := by
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]

omit [IsScalarTower A B L] in
lemma algK_smul (a : A) (c : K) : algebraMap K L (a • c) = a • algebraMap K L c := by
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]

/-- The `A`-linear map `B ⊗[A] B → L`, `b ⊗ c ↦ b * g c`. -/
noncomputable def psi (g : L →ₗ[A] K) : B ⊗[A] B →ₗ[A] L :=
  TensorProduct.lift
    (LinearMap.mk₂ A (fun b c : B => algebraMap B L b * algebraMap K L (g (algebraMap B L c)))
      (by intro b b' c; simp [add_mul])
      (by
        intro a b c
        show algebraMap B L (a • b) * _ = a • (algebraMap B L b * _)
        rw [algB_smul, smul_mul_assoc])
      (by intro b c c'; simp [mul_add])
      (by
        intro a b c
        show algebraMap B L b * algebraMap K L (g (algebraMap B L (a • c))) =
          a • (algebraMap B L b * algebraMap K L (g (algebraMap B L c)))
        rw [algB_smul, map_smul, algK_smul, mul_smul_comm]))

lemma psi_tmul (g : L →ₗ[A] K) (b c : B) :
    psi g (b ⊗ₜ[A] c) = algebraMap B L b * algebraMap K L (g (algebraMap B L c)) := by
  simp [psi]

variable {ι : Type*} (s : Finset ι) (b c : ι → B)

/-- Step 1: the commutation relation for multipliers from `B`. -/
lemma swapB
    (h2 : ∀ r : B, ∑ i ∈ s, b i ⊗ₜ[A] (r * c i) = ∑ i ∈ s, (r * b i) ⊗ₜ[A] c i)
    (g : L →ₗ[A] K) (r : B) :
    ∑ i ∈ s, algebraMap B L (b i) * algebraMap K L (g (algebraMap B L r * algebraMap B L (c i)))
      = algebraMap B L r *
        ∑ i ∈ s, algebraMap B L (b i) * algebraMap K L (g (algebraMap B L (c i))) := by
  have h := congrArg (psi g) (h2 r)
  simp only [map_sum, psi_tmul, map_mul] at h
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Step 2: the commutation relation for multipliers from `L`. -/
lemma swapL [IsFractionRing B L]
    (h2 : ∀ r : B, ∑ i ∈ s, b i ⊗ₜ[A] (r * c i) = ∑ i ∈ s, (r * b i) ⊗ₜ[A] c i)
    (f : L →ₗ[K] K) (y : L) :
    ∑ i ∈ s, algebraMap B L (b i) * algebraMap K L (f (y * algebraMap B L (c i)))
      = y * ∑ i ∈ s, algebraMap B L (b i) * algebraMap K L (f (algebraMap B L (c i))) := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := B) y
  have hq0 : algebraMap B L q ≠ 0 :=
    (IsLocalization.map_units L (⟨q, hq⟩ : nonZeroDivisors B)).ne_zero
  have e1 := swapB s b c h2 (f.restrictScalars A) p
  have e2 := swapB s b c h2
    ((f.restrictScalars A).comp (LinearMap.mulLeft A (algebraMap B L p / algebraMap B L q))) q
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.coe_restrictScalars] at e1 e2
  have e3 : ∀ i, algebraMap B L p / algebraMap B L q *
      (algebraMap B L q * algebraMap B L (c i)) = algebraMap B L p * algebraMap B L (c i) := by
    intro i; field_simp
  simp only [e3] at e2
  rw [e1] at e2
  apply mul_left_cancel₀ hq0
  rw [← e2]
  field_simp

/-- Step 3: the trace formula `x = ∑ b i * Tr (c i * x)`. -/
lemma trace_formula [IsFractionRing B L] [FiniteDimensional K L]
    (h1 : ∑ i ∈ s, b i * c i = 1)
    (h2 : ∀ r : B, ∑ i ∈ s, b i ⊗ₜ[A] (r * c i) = ∑ i ∈ s, (r * b i) ⊗ₜ[A] c i)
    (x : L) :
    ∑ i ∈ s, algebraMap B L (b i) *
      algebraMap K L (Algebra.trace K L (x * algebraMap B L (c i))) = x := by
  classical
  let β := Module.finBasis K L
  have htr : ∀ y : L, Algebra.trace K L y = ∑ j, β.coord j (β j * y) := by
    intro y
    rw [Algebra.trace_eq_matrix_trace β, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm]
    rfl
  have hrep : ∀ y : L, ∑ j, algebraMap K L (β.coord j y) * β j = y := by
    intro y
    conv_rhs => rw [← β.sum_repr y]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
  calc ∑ i ∈ s, algebraMap B L (b i) *
        algebraMap K L (Algebra.trace K L (x * algebraMap B L (c i)))
      = ∑ j, ∑ i ∈ s, algebraMap B L (b i) *
          algebraMap K L (β.coord j ((β j * x) * algebraMap B L (c i))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [htr, map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]
    _ = ∑ j, (β j * x) * ∑ i ∈ s, algebraMap B L (b i) *
          algebraMap K L (β.coord j (algebraMap B L (c i))) := by
        exact Finset.sum_congr rfl fun j _ => swapL s b c h2 (β.coord j) (β j * x)
    _ = x * ∑ i ∈ s, algebraMap B L (b i) *
          ∑ j, algebraMap K L (β.coord j (algebraMap B L (c i))) * β j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ = x * ∑ i ∈ s, algebraMap B L (b i) * algebraMap B L (c i) := by
        simp only [hrep]
    _ = x := by
        rw [← mul_one x]
        congr 1
        · rw [mul_one]
        · rw [← map_one (algebraMap B L), ← h1, map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [map_mul]

end key

open Algebra in
theorem main' (A B : Type*) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra A B] (hinj : Function.Injective (algebraMap A B))
    [IsIntegrallyClosed A] [Module.Finite A B]
    [Subsingleton (KaehlerDifferential A B)] :
    IsIntegrallyClosed B := by
  let K := FractionRing A
  let L := FractionRing B
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).mpr (by
    rw [IsScalarTower.algebraMap_eq A B L]
    exact (IsFractionRing.injective B L).comp hinj)
  let _ : Algebra K L := FractionRing.liftAlgebra A L
  have : IsScalarTower A K L := FractionRing.isScalarTower_liftAlgebra A L
  have : FormallyUnramified A B := ⟨inferInstance⟩
  have : FormallyUnramified B L := FormallyUnramified.of_isLocalization (nonZeroDivisors B)
  have : FormallyUnramified A L := FormallyUnramified.comp A B L
  have : FormallyUnramified K L := FormallyUnramified.of_restrictScalars A K L
  have : EssFiniteType B L := EssFiniteType.of_isLocalization L (nonZeroDivisors B)
  have : EssFiniteType A L := EssFiniteType.comp A B L
  have : EssFiniteType K L := EssFiniteType.of_comp A K L
  have : FiniteDimensional K L := FormallyUnramified.finite_of_free K L
  rw [isIntegrallyClosed_iff L]
  intro x hx
  have hxA : IsIntegral A x := isIntegral_trans x hx
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (FormallyUnramified.elem A B)
  have h1 : ∑ i ∈ S, i.1 * i.2 = 1 := by
    have h := FormallyUnramified.lmul_elem (R := A) (S := B)
    rw [hS, map_sum] at h
    simpa using h
  have h2 : ∀ r : B, ∑ i ∈ S, i.1 ⊗ₜ[A] (r * i.2) = ∑ i ∈ S, (r * i.1) ⊗ₜ[A] i.2 := by
    intro r
    have h := FormallyUnramified.one_tmul_mul_elem (R := A) (S := B) r
    rw [hS, Finset.mul_sum, Finset.mul_sum] at h
    simpa using h
  have hint : ∀ i : B × B, ∃ a : A, algebraMap A K a =
      Algebra.trace K L (x * algebraMap B L i.2) := by
    intro i
    have hi : IsIntegral A (x * algebraMap B L i.2) :=
      hxA.mul ((Algebra.IsIntegral.isIntegral (R := A) i.2).algebraMap)
    exact IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := K) hi)
  choose a ha using hint
  refine ⟨∑ i ∈ S, i.1 * algebraMap A B (a i), ?_⟩
  have key := trace_formula (A := A) (K := K) S (fun i => i.1) (fun i => i.2) h1 h2 x
  rw [map_sum]
  conv_rhs => rw [← key]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← ha i, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

end OMA.P291828

theorem OMA.solution : type_of% @OMA.S_mo_291828.main := by
  intro A B _ _ _ _ _ _ _ hinj _ _ _
  exact OMA.P291828.main' A B hinj
