import Mathlib

/-!
# Does the bidual commute with inductive limits of C*-algebras?

Source: https://mathoverflow.net/questions/405638

The question (MathOverflow 405638) reads:
  Let $(A_n, \phi_n)$ be an inductive system of $C^*$ algebras. It's well known double dual of
  $C^*$-algebra is again a $C^*$ algebra.
  Is it true that $\varinjlim A_n^{**} = (\varinjlim A_n)^{**}$
  Can someone give me any reference?

What is stated: the negative answer, even for an inductive system of unital $C^*$-algebras with
isometric unital $*$-algebra homomorphisms $\phi_n : A_n \to^\star_{\mathbb{C}} A_{n+1}$.
Specifically, there exist:
* an inductive system $(A_n, \phi_n)$ of unital $C^*$-algebras with isometric unital
  $*$-homomorphisms $\phi_n : A_n \to^\star_{\mathbb{C}} A_{n+1}$,
* a unital $C^*$-algebra $A_{\mathrm{lim}}$ realizing the $C^*$-inductive limit $\varinjlim A_n$
  via isometric unital $*$-homomorphisms $\iota_n : A_n \to^\star_{\mathbb{C}} A_{\mathrm{lim}}$
  satisfying $\iota_{n+1} \circ \phi_n = \iota_n$ and dense union
  $\overline{\bigcup_n \operatorname{range}(\iota_n)} = A_{\mathrm{lim}}$,
such that a $C^*$-algebra inductive limit $B$ of the double-dual system $(A_n^{**}, \phi_n^{**})$
exists, and every Banach inductive limit $(B, \psi_n)$ of $(A_n^{**}, \phi_n^{**})$ fails to be
even homeomorphic (hence not isometrically $*$-isomorphic or equal) to
$(\varinjlim A_n)^{**} = \operatorname{StrongDual} \mathbb{C} (\operatorname{StrongDual} \mathbb{C} A_{\mathrm{lim}})$.

Reading choices:
* `CStarAlgebra` in Mathlib models unital complex $C^*$-algebras (`NormedRing`, `StarRing`,
  `CompleteSpace`, `CStarRing`, `NormedAlgebra ℂ`, `StarModule ℂ`). Proving the counterexample
  with unital $C^*$-algebras and unital isometric $*$-homomorphisms settles the question in the
  stronger unital setting as well as the general $C^*$-algebra setting.
* The bidual of a Banach space / $C^*$-algebra `E` is `StrongDual ℂ (StrongDual ℂ E)`, and
  `doubleDualMap` is the induced double-transpose `ContinuousLinearMap.precomp ℂ` applied twice.
* Since Mathlib does not bundle a `CStarAlgebra` instance on `StrongDual ℂ (StrongDual ℂ E)`,
  the inductive limit maps `ψ n : StrongDual ℂ (StrongDual ℂ (A n)) →ₗᵢ[ℂ] B` are stated as
  linear isometries into a Banach space (or `CStarAlgebra` in the existence witness) with dense
  union; any isometric $*$-homomorphism is in particular a linear isometry.
-/

namespace OMA.S_mo_405638

/-- View an isometric unital `*-algebra` homomorphism between `C*`-algebras as a continuous
`ℂ`-linear map. -/
noncomputable def starAlgHomToCLM {E F : Type}
    [CStarAlgebra E] [CStarAlgebra F]
    (f : E →⋆ₐ[ℂ] F) (hf : Isometry f) : E →L[ℂ] F :=
  { toLinearMap := f.toAlgHom.toLinearMap
    cont := hf.continuous }

/-- The induced double-dual continuous linear map `f** : E** →L[ℂ] F**` associated to
`f : E →L[ℂ] F`. -/
noncomputable def doubleDualMap {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E →L[ℂ] F) :
    StrongDual ℂ (StrongDual ℂ E) →L[ℂ] StrongDual ℂ (StrongDual ℂ F) :=
  ContinuousLinearMap.precomp ℂ (ContinuousLinearMap.precomp ℂ f)

/-- The answer NO to MathOverflow 405638: there is an inductive system of unital `C*`-algebras
`(A_n, φ_n)` with isometric unital `*-hom`s and `C*`-inductive limit `A_lim` such that an
inductive limit `(B, ψ_n)` of `(A_n**, φ_n**)` exists, yet no Banach inductive limit `B` of
`(A_n**, φ_n**)` is even homeomorphic to `A_lim**`. -/
theorem main :
    ∃ (A : ℕ → Type) (_ : ∀ n, CStarAlgebra (A n))
      (φ : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) (hφ : ∀ n, Isometry (φ n))
      (A_lim : Type) (_ : CStarAlgebra A_lim)
      (ι : ∀ n, A n →⋆ₐ[ℂ] A_lim),
      (∀ n, Isometry (ι n)) ∧
      (∀ n x, ι (n + 1) (φ n x) = ι n x) ∧
      Dense (⋃ n, Set.range (ι n)) ∧
      (∃ (B : Type) (_ : CStarAlgebra B)
        (ψ : ∀ n, StrongDual ℂ (StrongDual ℂ (A n)) →ₗᵢ[ℂ] B),
        (∀ n μ, ψ (n + 1) (doubleDualMap (starAlgHomToCLM (φ n) (hφ n)) μ) = ψ n μ) ∧
        Dense (⋃ n, Set.range (ψ n))) ∧
      (∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
        (ψ : ∀ n, StrongDual ℂ (StrongDual ℂ (A n)) →ₗᵢ[ℂ] B),
        (∀ n μ, ψ (n + 1) (doubleDualMap (starAlgHomToCLM (φ n) (hφ n)) μ) = ψ n μ) →
        Dense (⋃ n, Set.range (ψ n)) →
        ¬ Nonempty (B ≃ₜ StrongDual ℂ (StrongDual ℂ A_lim))) := by
  sorry

end OMA.S_mo_405638
