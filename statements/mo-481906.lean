import Mathlib

namespace OMA.S_mo_481906

open scoped Classical

noncomputable def rowRank {K I : Type} [Field K] {m : ℕ}
    (A : Matrix I (Fin m) K) (s : Finset I) : ℕ :=
  Module.finrank K (Submodule.span K (A '' (s : Set I)))

def attainable {K I : Type} [Field K] {m : ℕ} (A : Matrix I (Fin m) K) (a r : ℕ) : Prop :=
  ∃ s : Finset I, s.card = a ∧ rowRank A s ≤ r

def pad {K : Type} [Field K] {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) (z : ℕ) :
    Matrix (Fin n ⊕ Fin z) (Fin m) K := Sum.elim A (fun _ => 0)

theorem main : ∀ (K : Type) [Field K] (n m a r : ℕ) (A : Matrix (Fin n) (Fin m) K),
    (∀ z, attainable A a r ↔ attainable (pad A z) (a+z) r) ∧
    (2 * a + 6 ≤ n →
      let z := n - (2*a + 2)
      let b := a + z
      let N := n + z
      N < b*b ∧ 2*b < N ∧
      ((∃ s : Finset (Fin n), s.card = a ∧ rowRank A s < a) ↔
        ∃ s : Finset (Fin n ⊕ Fin z), s.card = b ∧ rowRank (pad A z) s < a)) := by
  sorry

end OMA.S_mo_481906
