import Mathlib

namespace OMA.S_arxiv_2010_08343

open Matrix

/-- Theorem 2.1.5 of Ali Assem Abd-AlQader Mahmoud, *Modules with Non-Cyclic Socle
and the Extension Property*, arXiv:2010.08343. The standard-form generator
matrix [I | A] has parity check matrix [-Aᵀ | I]. Full row rank is expressed
as surjectivity, with the two blocks of coordinates indexed by a sum type. -/
theorem main :
    ∀ (F : Type) [Field F] [Finite F] (k r : ℕ) (A : Matrix (Fin k) (Fin r) F),
      let G := fromCols (1 : Matrix (Fin k) (Fin k) F) A
      let H := fromCols (-Aᵀ) (1 : Matrix (Fin r) (Fin r) F)
      Function.Surjective H.mulVec ∧
        ∀ c : Fin k ⊕ Fin r → F, H *ᵥ c = 0 ↔ ∃ x : Fin k → F, x ᵥ* G = c := by
  sorry

end OMA.S_arxiv_2010_08343
