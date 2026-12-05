import OMAReductions.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1_H2_R1

-- Step InvariantSubspaceProblem.Invariant_subspace_problem.R1.H2.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `InvariantSubspaceProblem.Invariant_subspace_problem.R1.H2.R1.H2.R1.H1`

Proves both halves of the polynomial spectral and cyclic-subspace bridge on `ℓ²(ℕ, ℂ)`:
1. By induction on `p.natDegree` using `IsAlgClosed.exists_root` over `ℂ`, every nonzero polynomial
   `p : ℂ[X]` factors into linear terms `X - C r` and a nonzero constant `C c`. Since
   `Polynomial.aeval T (X - C r) = T - r • id` is continuous, injective, and has dense range, and
   nonzero scalar multiples of `id` are bijective, composition preserves both injectivity and
   `DenseRange`.
2. Given `x ≠ 0` whose closed cyclic subspace `W = (Submodule.span ℂ (Set.range fun n => (T ^ n) x)).topologicalClosure`
   satisfies `W ≠ ⊤`, `W` is closed, contains `x = (T ^ 0) x ≠ 0` (so `W ≠ ⊥`), and is
   `T`-invariant by `Submodule.topologicalClosure_map`, giving a `ClosedInvariantSubspace T`.
-/

namespace OMA.InvariantSubspacePolyCyclicH1

open Polynomial
open scoped lp

private lemma aeval_C_inj_dense (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) {c : ℂ} (hc : c ≠ 0) :
    Function.Injective (Polynomial.aeval T (C c)) ∧
      DenseRange (Polynomial.aeval T (C c)) := by
  have heq : Polynomial.aeval T (C c) = c • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ) := by
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
  rw [heq]
  constructor
  · intro x y hxy
    have hsmul : c • x = c • y := hxy
    calc x = c⁻¹ • (c • x) := (inv_smul_smul₀ hc x).symm
      _ = c⁻¹ • (c • y) := congrArg (c⁻¹ • ·) hsmul
      _ = y := inv_smul_smul₀ hc y
  · have hsurj : Function.Surjective (c • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) := fun y =>
      ⟨c⁻¹ • y, by show c • (c⁻¹ • y) = y; exact smul_inv_smul₀ hc y⟩
    show Dense (Set.range _)
    rw [Set.range_eq_univ.mpr hsurj]
    exact dense_univ

private lemma aeval_poly_inj_dense (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))
    (hspec : ∀ z : ℂ, Function.Injective (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) ∧
      DenseRange (T - z • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ))) :
    ∀ d : ℕ, ∀ p : ℂ[X], p ≠ 0 → p.natDegree = d →
      Function.Injective (Polynomial.aeval T p) ∧ DenseRange (Polynomial.aeval T p) := by
  intro d
  induction d with
  | zero =>
    intro p hp0 hdeg
    have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hc0 : p.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hpC
      exact hp0 hpC
    rw [hpC]
    exact aeval_C_inj_dense T hc0
  | succ d ih =>
    intro p hp0 hdeg
    have hdeg_ne0 : p.degree ≠ 0 := by
      intro h0
      have hnd : p.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg_ne0
    obtain ⟨q, hpq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hpq
      exact hp0 hpq
    have hqdeg : q.natDegree = d := by
      have hmul := (Polynomial.monic_X_sub_C r).natDegree_mul' hq0
      rw [← hpq, hdeg, Polynomial.natDegree_X_sub_C] at hmul
      omega
    obtain ⟨hq_inj, hq_dense⟩ := ih q hq0 hqdeg
    have hlin : Polynomial.aeval T (X - C r) = T - r • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ) := by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        ContinuousLinearMap.one_def]
    have hcomp : (Polynomial.aeval T p : ℓ²(ℕ, ℂ) → ℓ²(ℕ, ℂ)) =
        (T - r • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)) ∘ (Polynomial.aeval T q) := by
      ext v
      rw [hpq, map_mul, hlin, ContinuousLinearMap.mul_def]
      rfl
    rw [hcomp]
    exact ⟨(hspec r).1.comp hq_inj,
      (hspec r).2.comp hq_dense (T - r • ContinuousLinearMap.id ℂ ℓ²(ℕ, ℂ)).continuous⟩

private lemma closedInvariantSubspace_of_noncyclic (T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ))
    {x : ℓ²(ℕ, ℂ)} (hx0 : x ≠ 0)
    (hne : (Submodule.span ℂ (Set.range fun n : ℕ => (T ^ n) x)).topologicalClosure ≠ ⊤) :
    Nonempty (InvariantSubspaceProblem.ClosedInvariantSubspace T) := by
  set S : Set ℓ²(ℕ, ℂ) := Set.range (fun n : ℕ => (T ^ n) x)
  set W : Submodule ℂ ℓ²(ℕ, ℂ) := (Submodule.span ℂ S).topologicalClosure
  refine ⟨⟨W, ?_, hne, isClosed_closure, ?_⟩⟩
  · intro hbot
    have hxW : x ∈ W :=
      Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨0, by dsimp only; rw [pow_zero]; rfl⟩)
    rw [hbot, Submodule.mem_bot] at hxW
    exact hx0 hxW
  · calc Submodule.map T.toLinearMap (Submodule.span ℂ S).topologicalClosure
        ≤ (Submodule.map T.toLinearMap (Submodule.span ℂ S)).topologicalClosure :=
          Submodule.topologicalClosure_map T _
      _ ≤ (Submodule.span ℂ S).topologicalClosure := by
          apply Submodule.topologicalClosure_mono
          rw [Submodule.map_span]
          refine Submodule.span_mono ?_
          rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
          exact ⟨n + 1, by dsimp only; rw [pow_succ']; rfl⟩

end OMA.InvariantSubspacePolyCyclicH1

open OMA.InvariantSubspacePolyCyclicH1 in
open scoped lp in
theorem OMA.solution :
    OMA.R_InvariantSubspaceProblem_Invariant_subspace_problem_R1_H2_R1_H2_R1.H1 := by
  intro T hspec
  refine ⟨fun p hp0 => aeval_poly_inj_dense T hspec p.natDegree p hp0 rfl, ?_⟩
  rintro ⟨x, hx0, hne⟩
  exact closedInvariantSubspace_of_noncyclic T hx0 hne
