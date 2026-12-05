import Mathlib

/-!
# Completion of a ring and the canonical map

Source: https://mathoverflow.net/questions/344592
Credit: @xor2k

The post (MathOverflow 344592) reads:
  Given a noetherian ring $R$ and an ideal $I$.
  Questions: Can $R$ be isomorphic to the $I$-adic complection $\hat{R}$ of $R$ without the
  canonical map $R \rightarrow \hat{R}$ being an isomorphism?
  A non-noetherian example was found by Denis T., so I restricted the question to the
  noetherian case after an edit.

What is stated: the existence claim as asked. There are a noetherian commutative ring `R` and
an ideal `I` of `R` such that `R` is isomorphic as a ring to its `I`-adic completion, while the
canonical map from `R` to the completion is not bijective. The answer is NO (for a noetherian
ring an abstract ring isomorphism with the `I`-adic completion forces `R` to be `I`-adically
complete), so the accompanying proof file is a disproof.

Reading choices:
* Rings are commutative with unit (the setting of `I`-adic completions of noetherian rings in
  commutative algebra; the non-noetherian example the post mentions is commutative as well).
  `I` is an arbitrary ideal, the unit ideal and the zero ideal included.
* The `I`-adic completion is Mathlib's `AdicCompletion I R`, the inverse limit of the rings
  `R / I ^ n`, with its ring structure; the canonical map is `algebraMap R (AdicCompletion I R)`,
  which sends `x` to the constant compatible sequence of its classes
  (`AdicCompletion.algebraMap_apply`, `AdicCompletion.of_apply`).
* 'Isomorphic' is read in the weakest sense, an isomorphism of abstract rings
  (`R ≃+* AdicCompletion I R`), with no compatibility with `I` or with topologies. The disproof
  therefore also refutes every stronger reading (isomorphic as `R`-algebras, as topological
  rings).
* The canonical map 'being an isomorphism' is bijectivity of the canonical ring homomorphism.
* The ring lives in an arbitrary universe `u`.

The April 2024 data dump contains no answer to this question; later answers were not available.
-/

namespace OMA.S_mo_344592

universe u

/-- Can a noetherian ring be isomorphic to its `I`-adic completion without the canonical map
being an isomorphism? (Stated as the existence claim; the answer is no.) -/
theorem main :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsNoetherianRing R) (I : Ideal R),
      Nonempty (R ≃+* AdicCompletion I R) ∧
        ¬ Function.Bijective (algebraMap R (AdicCompletion I R)) := by
  sorry

end OMA.S_mo_344592
