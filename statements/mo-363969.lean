import Mathlib

/-! Source: https://mathoverflow.net/questions/363969 -/

namespace OMA.S_mo_363969

open scoped Classical

/-- On two triangles sharing a vertex, prime closed geodesics cannot be
replaced by closed trails in the Ihara Euler product. Words are indexed
cyclically. Any finite selection of the trail factors can be strictly
increased by adjoining a prime geodesic factor outside that selection.
The same obstruction applies to closed paths, which are trails. -/
theorem main :
    let adjacent (i j : Fin 5) :=
      (i ≠ j) ∧ ((i ≤ 2 ∧ j ≤ 2) ∨ ((i = 0 ∨ 3 ≤ i) ∧ (j = 0 ∨ 3 ≤ j)))
    let Word := Σ n : ℕ, Fin (n + 1) → Fin 5
    let cyc (w : Word) (i : ℕ) := w.2 ⟨i % (w.1 + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let prime (w : Word) :=
      (∀ i : Fin (w.1 + 1), adjacent (cyc w i) (cyc w (i + 1))) ∧
      (∀ i : Fin (w.1 + 1), cyc w i ≠ cyc w (i + 2)) ∧
      ∀ d : Fin (w.1 + 1), 0 < d.val → d.val ∣ w.1 + 1 →
        ∃ i : Fin (w.1 + 1), cyc w i ≠ cyc w (i + d.val)
    let trail (w : Word) :=
      Function.Injective fun i : Fin (w.1 + 1) => s(cyc w i, cyc w (i + 1))
    ∃ p : Word, prime p ∧ ¬ trail p ∧
      ∀ (S : Finset Word), (∀ w ∈ S, prime w ∧ trail w) →
        ∀ z : ℝ, 0 < z → z < 1 →
          (∏ w ∈ S, (1 - z ^ (w.1 + 1))⁻¹) <
            ∏ w ∈ insert p S, (1 - z ^ (w.1 + 1))⁻¹ := by sorry

end OMA.S_mo_363969
