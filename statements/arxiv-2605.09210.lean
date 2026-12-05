import Mathlib

/-!
# The gap conjecture for generic GSV indices

Conjecture E of https://arxiv.org/html/2605.09210. We use Saito's criterion
(https://doi.org/10.1007/BF01405360) to express non-weighted-homogeneity as
non-membership of the local equation in its Jacobian ideal.

By Section 1, every field with an isolated zero on the hypersurface has an
ambient representative with an isolated zero. By Theorem 2.1 the generic
index is the minimum over those fields. In the two Gómez-Mont formulas,
the Tjurina term cancels against the bound in Conjecture E. Thus in odd
dimension the length of R/(I,f) must be at least three, and in even dimension
the length of R/I must exceed the length of R/(I,k) by at least three.
Here I is the ambient component ideal and k is the cofactor.
-/

namespace OMA.S_arxiv_2605_09210

open Filter Topology

abbrev Ambient (n : ℕ) := Fin (n + 1) → ℂ
abbrev FunctionGerm (n : ℕ) := Germ (𝓝 (0 : Ambient n)) ℂ

noncomputable local instance (n : ℕ) : Algebra ℂ (FunctionGerm n) :=
  (show ℂ →+* FunctionGerm n from
    { toFun := Germ.const
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }).toAlgebra

/-- Germs admitting a holomorphic representative on a neighborhood of zero. -/
def holomorphicGerms (n : ℕ) : Subalgebra ℂ (FunctionGerm n) where
  carrier := {g | ∃ f : Ambient n → ℂ, AnalyticAt ℂ f 0 ∧ (f : FunctionGerm n) = g}
  algebraMap_mem' c := ⟨fun _ => c, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩

abbrev LocalRingAtZero (n : ℕ) := ↥(holomorphicGerms n)

noncomputable def toGerm {n : ℕ} (f : Ambient n → ℂ) (hf : AnalyticAt ℂ f 0) : LocalRingAtZero n :=
  ⟨f, f, hf, rfl⟩

noncomputable def partialGerm {n : ℕ} (f : Ambient n → ℂ) (hf : AnalyticAt ℂ f 0)
    (i : Fin (n + 1)) : LocalRingAtZero n :=
  let evalAt : (Ambient n →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)
  toGerm (fun x => evalAt (fderiv ℂ f x)) ((evalAt.analyticAt (fderiv ℂ f 0)).comp hf.fderiv)

noncomputable def colength {n : ℕ} (I : Ideal (LocalRingAtZero n)) : ℕ :=
  Module.finrank ℂ (LocalRingAtZero n ⧸ I)

theorem main : ∀ n : ℕ, 0 < n → ∀ (f : Ambient n → ℂ) (hf : AnalyticAt ℂ f 0),
    f 0 = 0 → fderiv ℂ f 0 = 0 →
    let equation := toGerm f hf
    let jacobian := Ideal.span (Set.range (partialGerm f hf))
    IsReduced (LocalRingAtZero n ⧸ Ideal.span {equation}) →
    Module.Finite ℂ (LocalRingAtZero n ⧸ jacobian) →
    equation ∉ jacobian →
    ∀ (v : Fin (n + 1) → Ambient n → ℂ) (hv : ∀ i, AnalyticAt ℂ (v i) 0),
      (∀ i, v i 0 = 0) →
      ∀ k : LocalRingAtZero n,
        let component := fun i => toGerm (v i) (hv i)
        let I := Ideal.span (Set.range component)
        Module.Finite ℂ (LocalRingAtZero n ⧸ I) →
        (∑ i, component i * partialGerm f hf i) = k * equation →
        if Even n then colength (I ⊔ Ideal.span {k}) + 3 ≤ colength I
        else 3 ≤ colength (I ⊔ Ideal.span {equation}) := by
  sorry

end OMA.S_arxiv_2605_09210
