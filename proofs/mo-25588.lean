import OMAStatements.S_mo_25588
import Mathlib

-- Take X = Y the empty category, F = G the identity (with the identity adjunction) and T the
-- identity monad. Every natural transformation and every monad morphism out of the empty
-- category is unique, so the required factorization exists and is unique.

namespace OMA.P25588

open CategoryTheory

abbrev E : Cat.{0, 0} := Cat.of (Discrete PEmpty)

end OMA.P25588

open CategoryTheory OMA.P25588 in
theorem OMA.solution : type_of% @OMA.S_mo_25588.main := by
  refine ⟨E, E, 𝟭 _, 𝟭 _, ⟨Adjunction.id⟩, Monad.id _,
    ⟨fun x => x.as.elim, fun x => x.as.elim⟩, ?_⟩
  intro T' q
  refine ⟨⟨⟨fun x => x.as.elim, fun x => x.as.elim⟩, fun x => x.as.elim, fun x => x.as.elim⟩,
    ?_, ?_⟩
  · ext x
    exact x.as.elim
  · intro t _
    apply MonadHom.ext
    ext x
    exact x.as.elim
