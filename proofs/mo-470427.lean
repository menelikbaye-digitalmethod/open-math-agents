import OMAStatements.S_mo_470427
import Mathlib
open scoped TensorProduct
open OMA.S_mo_470427
theorem OMA.solution : type_of% @OMA.S_mo_470427.main := by
  intro k A S _ _ _ _ _ _ _ _ _ _ i j e he _ hn hs
  apply hn
  let U := Env k A
  let F (I : Submodule U U) := Submodule.span S (j '' (I : Set U))
  have reflI (I : Submodule U U) (u : U) (hu : j u ∈ F I) : u ∈ I := by
    let Q := I.restrictScalars k
    let p := (Q.mkQ.lTensor A).comp e.symm.toLinearMap
    have hp (a : A) (y : U) : p (i a * j y) = a ⊗ₜ[k] Q.mkQ y := by simp [p, ← he]
    have vanish (s : S) (y : U) (hy : y ∈ I) : p (s * j y) = 0 := by
      obtain ⟨z,rfl⟩ := e.surjective s
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x z hx hz => simp [add_mul, hx, hz]
      | tmul a v =>
        rw [he, mul_assoc, ← map_mul, hp]
        have h : Q.mkQ (v * y) = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr (I.smul_mem v hy)
        simp [h]
    have H : ∀ s : S, p (s * j u) = 0 := by
      refine Submodule.span_induction (p := fun x _ => ∀ s : S, p (s * x) = 0) ?_ ?_ ?_ ?_ hu
      · intro x hx s
        obtain ⟨y,hy,rfl⟩ := hx
        exact vanish s y hy
      · intro s
        simp
      · intro x y _ _ hx hy s
        simp [mul_add, hx, hy]
      · intro a x _ hx s
        simpa [smul_eq_mul, ← mul_assoc] using hx (s*a)
    have hh := H (i 1)
    rw [hp] at hh
    apply (Submodule.Quotient.mk_eq_zero Q).mp
    exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff k _ (A := A) (Q.mkQ u)).mp hh
  apply isNoetherian_iff.mpr
  apply (InvImage.wf F (isNoetherian_iff.mp hs)).mono
  intro I J h
  apply lt_of_le_not_ge
  · exact Submodule.span_mono (Set.image_mono h.le)
  · intro h'
    apply h.not_ge
    intro u hu
    exact reflI J u (h' (Submodule.subset_span ⟨u,hu,rfl⟩))
