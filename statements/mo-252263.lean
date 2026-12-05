import Mathlib

/-!
# Is a central simple algebra necessarily cyclic if it splits after a cyclic Galois extension?

Source: https://mathoverflow.net/questions/252263
Credit: @Aryan-Poonacha

Suppose $A\times_kK\cong M_n(K)$, does this imply that $A$ is a cyclic algebra?
The second paragraph clarifies the same question. A unital algebra map from a field into A identifies the field with a subalgebra. The tensor product writes the extending field on the left. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_252263

open scoped TensorProduct
universe u v w

theorem main : ∀ {k : Type u} {A : Type v} {K : Type w} [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] [IsSimpleRing A] [Algebra.IsCentral k A]
    [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    [IsCyclic (K ≃ₐ[k] K)] (n : ℕ) (hA : Module.finrank k A = n ^ 2)
    (hK : Module.finrank k K = n)
    (hsplit : Nonempty ((K ⊗[k] A) ≃ₐ[K] Matrix (Fin n) (Fin n) K)),
    ∃ (L : Type w) (fld : Field L),
      letI : Field L := fld
      ∃ alg : Algebra k L,
        letI : Algebra k L := alg
        FiniteDimensional k L ∧ Module.finrank k L = n ∧ IsGalois k L ∧
          IsCyclic (L ≃ₐ[k] L) ∧ Nonempty (L →ₐ[k] A) ∧
          Nonempty ((L ⊗[k] A) ≃ₐ[L] Matrix (Fin n) (Fin n) L) := by
  sorry

end OMA.S_mo_252263
