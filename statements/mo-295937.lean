import Mathlib

/-!
# A simultaneous Jordan basis for the cyclotomic matrix argument

Source: https://mathoverflow.net/questions/295937

Work over a splitting field and choose coordinates diagonalizing C. There are
t distinct eigenvalues, each of multiplicity s+1. Write N = B - I. The
equivalence e expresses a possibly different basis in which N is a direct sum
of t standard nilpotent blocks of size s+1. The conclusion gives one chain
basis in each eigenspace of C. Their union puts B and C simultaneously in the
forms in the question, and their product acts on block i by μ i times B.
-/

namespace OMA.S_mo_295937

theorem main :
    ∀ (K : Type) [Field K] (s t : ℕ) (μ : Fin t → K), Function.Injective μ →
    ∀ N : Module.End K (Fin t → Fin (s+1) → K),
    (∀ v : Fin t → Fin (s+1) → K, N (fun i => μ i • v i) = fun i => μ i • N v i) →
    (∃ e : (Fin t → Fin (s+1) → K) ≃ₗ[K] (Fin (s+1) → Fin t → K),
      ∀ v (j : Fin (s+1)), e (N v) j =
        if h : j.val+1 < s+1 then e v ⟨j.val+1,h⟩ else 0) →
    ∃ bases : Fin t → Module.Basis (Fin (s+1)) K (Fin (s+1) → K),
      ∀ i, (∀ j : Fin s, N (Pi.single i (bases i j.castSucc)) =
        Pi.single i (bases i j.succ)) ∧ N (Pi.single i (bases i (Fin.last s))) = 0 := by
  sorry

end OMA.S_mo_295937
