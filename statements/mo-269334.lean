import Mathlib

/-!
# Minimum number of edges to add in order to have a biclique cover

Source: https://mathoverflow.net/questions/269334

Label each vertex by the bicliques containing it. The required completion
has a Boolean matrix factorization with N factors and no false negatives.
Minimizing the number of false positives over these finite label assignments
gives the exact number of edges to add.
-/

namespace OMA.S_mo_269334

open Finset

def induced {m n N : ℕ} (left : Fin m → Finset (Fin N))
    (right : Fin n → Finset (Fin N)) : Finset (Fin m × Fin n) :=
  univ.filter fun e => (left e.1 ∩ right e.2).Nonempty

def minimumAdded {m n : ℕ} (E : Finset (Fin m × Fin n)) (N : ℕ) : WithTop ℕ :=
  ((univ : Finset ((Fin m → Finset (Fin N)) × (Fin n → Finset (Fin N)))).filter
    (fun labels => E ⊆ induced labels.1 labels.2)).inf
      fun labels => ((induced labels.1 labels.2 \ E).card : WithTop ℕ)

theorem main : ∀ (m n N : ℕ) (E : Finset (Fin m × Fin n)) (k : ℕ),
    minimumAdded E N ≤ (k : WithTop ℕ) ↔
      ∃ (F : Finset (Fin m × Fin n))
        (A : Fin N → Finset (Fin m)) (B : Fin N → Finset (Fin n)),
        E ⊆ F ∧ (F \ E).card ≤ k ∧
          F = univ.biUnion fun i => A i ×ˢ B i := by
  sorry

end OMA.S_mo_269334
