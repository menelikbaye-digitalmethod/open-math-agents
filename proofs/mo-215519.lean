import OMAStatements.S_mo_215519
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

namespace OMA.S_mo_215519

open Polynomial

variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

private noncomputable def generatorPolynomial (m x : M) : Polynomial (OtherPolynomials R m) :=
  C (generator R m x).1 + X * C (generator R m x).2

private noncomputable def relationPolynomial (m : M) (i : RelationIndex R M) :
    Polynomial (OtherPolynomials R m) :=
  C (relation R m i).1 + X * C (relation R m i).2

private theorem additive_relation (m x y : M) :
    relationPolynomial R m (.inl (x, y)) =
      generatorPolynomial R m (x + y) - generatorPolynomial R m x - generatorPolynomial R m y := by
  simp only [relationPolynomial, relation, Prod.fst_sub, Prod.snd_sub, map_sub, generatorPolynomial]
  ring

private theorem scalar_relation (m x : M) (r : R) :
    relationPolynomial R m (.inr (r, x)) =
      generatorPolynomial R m (r • x) - C (MvPolynomial.C r) * generatorPolynomial R m x := by
  simp only [relationPolynomial, relation, Prod.fst_sub, Prod.snd_sub, map_sub, map_mul,
    generatorPolynomial]
  ring

private noncomputable def presentationMap (m : M) :
    Polynomial (OtherPolynomials R m) →ₐ[R] SymmetricAlgebra R M :=
  aevalTower (evaluate R m) (SymmetricAlgebra.ι R M m)

private theorem map_generator (m x : M) :
    presentationMap R m (generatorPolynomial R m x) = SymmetricAlgebra.ι R M x := by
  classical
  by_cases h : x = m
  · subst x
    simp [generatorPolynomial, generator, presentationMap]
  · simp [generatorPolynomial, generator, h, presentationMap, evaluate]

private theorem map_relation (m : M) (i : RelationIndex R M) :
    presentationMap R m (relationPolynomial R m i) = 0 := by
  rcases i with ⟨x, y⟩ | ⟨r, x⟩
  · rw [additive_relation]
    simp [map_generator, sub_sub]
  · rw [scalar_relation]
    simp only [map_sub, map_mul, map_generator, map_smul]
    simp [presentationMap, evaluate, Algebra.smul_def]

private theorem presentationMap_surjective (m : M) :
    Function.Surjective (presentationMap R m) := by
  intro a
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨algebraMap R _ r, (presentationMap R m).commutes r⟩
  | ι x => exact ⟨generatorPolynomial R m x, map_generator R m x⟩
  | mul a b ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    exact ⟨p * q, map_mul _ _ _⟩
  | add a b ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    exact ⟨p + q, map_add _ _ _⟩

private theorem presentationMap_ker (m : M) :
    RingHom.ker (presentationMap R m).toRingHom =
      Ideal.span (Set.range (relationPolynomial R m)) := by
  classical
  let I := Ideal.span (Set.range (relationPolynomial R m))
  let c := RingCon.ker (Ideal.Quotient.mk I)
  let π := RingCon.mkₐ R c
  have quotient_zero (p : Polynomial (OtherPolynomials R m)) : π p = 0 ↔ p ∈ I := by
    change (p : c.Quotient) = ((0 : Polynomial (OtherPolynomials R m)) : c.Quotient) ↔ p ∈ I
    rw [RingCon.eq]
    change Ideal.Quotient.mk I p = Ideal.Quotient.mk I 0 ↔ p ∈ I
    rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
  have vanishes (i : RelationIndex R M) : π (relationPolynomial R m i) = 0 :=
    (quotient_zero _).mpr Ideal.mem_span_range_self
  let lift := SymmetricAlgebra.lift (R := R) (M := M) (A := c.Quotient)
    { toFun := fun x => π (generatorPolynomial R m x)
      map_add' := fun x y => by
        have h := vanishes (.inl (x, y))
        rw [additive_relation, map_sub, map_sub, sub_sub] at h
        exact sub_eq_zero.mp h
      map_smul' := fun r x => by
        have h := vanishes (.inr (r, x))
        rw [scalar_relation, map_sub, map_mul] at h
        change π (generatorPolynomial R m (r • x)) = r • π (generatorPolynomial R m x)
        rw [Algebra.smul_def, ← π.commutes r]
        exact sub_eq_zero.mp h }
  have hLift (x : M) :
      lift (SymmetricAlgebra.ι R M x) = π (generatorPolynomial R m x) := by
    simp [lift]
  have hcomp : lift.comp (presentationMap R m) = π := by
    apply Polynomial.algHom_ext'
    · apply MvPolynomial.algHom_ext
      intro x
      simp only [AlgHom.comp_apply, Polynomial.CAlgHom_apply, presentationMap, aevalTower_C,
        evaluate, MvPolynomial.aeval_X, hLift]
      simp [generatorPolynomial, generator, x.property]
    · simp [presentationMap, hLift, generatorPolynomial, generator]
  apply le_antisymm
  · intro p hp
    change p ∈ I
    apply (quotient_zero p).mp
    rw [← hcomp, AlgHom.comp_apply]
    change presentationMap R m p = 0 at hp
    rw [hp, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact map_relation R m i

section PolynomialRelations

variable {B A J : Type*} [CommRing B] [CommRing A]

private theorem sum_constant_multiples (s : Finset J) (b c d : J → B) :
    (∑ i ∈ s, C (b i) * (C (c i) + X * C (d i))) =
      C (∑ i ∈ s, b i * c i) + X * C (∑ i ∈ s, b i * d i) := by
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_mul]
  ring

private theorem annihilator_criterion (f : Polynomial B →+* A)
    (c d : J → B) (hf : Function.Surjective f)
    (hker : RingHom.ker f = Ideal.span (Set.range fun i => C (c i) + X * C (d i))) (a : A) :
    a * f X = 0 ↔
      ∃ (s : Finset J) (b : J → B), (∑ i ∈ s, b i * c i) = 0 ∧
        a = f (C (∑ i ∈ s, b i * d i)) := by
  classical
  let rel (i : J) := C (c i) + X * C (d i)
  change RingHom.ker f = Ideal.span (Set.range rel) at hker
  have hrel (i : J) : f (rel i) = 0 := by
    have h : rel i ∈ RingHom.ker f := by
      rw [hker]
      exact Ideal.mem_span_range_self
    exact h
  constructor
  · intro ha
    obtain ⟨p, rfl⟩ := hf a
    have hp : X * p ∈ Ideal.span (Set.range rel) := by
      rw [← hker]
      change f (X * p) = 0
      rw [map_mul, mul_comm, ha]
    obtain ⟨q, hq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
    change (∑ i ∈ q.support, q i * rel i) = X * p at hq
    let b (i : J) := (q i).eval 0
    have hb : (∑ i ∈ q.support, b i * c i) = 0 := by
      have hzero := congrArg (fun t => evalRingHom (0 : B) t) hq
      change evalRingHom 0 (∑ i ∈ q.support, q i * rel i) = evalRingHom 0 (X * p) at hzero
      rw [map_sum] at hzero
      simpa [rel, b] using hzero
    refine ⟨q.support, b, hb, ?_⟩
    have splitSum :
        (∑ i ∈ q.support, q i * rel i) =
          X * (∑ i ∈ q.support, (q i).divX * rel i) +
            ∑ i ∈ q.support, C (b i) * rel i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      calc
        q i * rel i = (X * (q i).divX + C (b i)) * rel i := by
          change q i * rel i = (X * (q i).divX + C ((q i).eval 0)) * rel i
          rw [← coeff_zero_eq_eval_zero]
          exact congrArg (· * rel i) (X_mul_divX_add (q i)).symm
        _ = _ := by ring
    have hconst :
        (∑ i ∈ q.support, C (b i) * rel i) =
          X * C (∑ i ∈ q.support, b i * d i) := by
      simpa [rel, hb] using sum_constant_multiples q.support b c d
    rw [splitSum, hconst, ← mul_add] at hq
    have heq := (Polynomial.isRegular_X (R := B)).left hq
    rw [← heq, map_add, map_sum]
    simp [hrel]
  · rintro ⟨s, b, hb, rfl⟩
    have h :
        (∑ i ∈ s, C (b i) * rel i) = X * C (∑ i ∈ s, b i * d i) := by
      simpa [rel, hb] using sum_constant_multiples s b c d
    rw [mul_comm, ← map_mul, ← h, map_sum]
    simp [hrel]

end PolynomialRelations

end OMA.S_mo_215519

open OMA.S_mo_215519 in
theorem OMA.solution : type_of% @OMA.S_mo_215519.main := by
  intro R _ M _ _ m a
  simpa [presentationMap] using
    annihilator_criterion (presentationMap R m).toRingHom
      (fun i => (relation R m i).1) (fun i => (relation R m i).2)
      (presentationMap_surjective R m) (presentationMap_ker R m) a
