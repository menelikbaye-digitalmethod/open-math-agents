import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace OMA.S_arxiv_2407_05827

open Classical in
/-- The maximum geometric mean of in-degree and out-degree, with value
zero on the empty digraph. -/
noncomputable def geometricDegree {n : ℕ} (D : Fin n → Fin n → Prop) : ℝ :=
  sSup (insert 0 {d : ℝ | ∃ v : Fin n, d = Real.sqrt
    (((Finset.univ.filter (fun w : Fin n => D v w)).card : ℝ) *
      ((Finset.univ.filter (fun w : Fin n => D w v)).card : ℝ))})

noncomputable def bicliqueNumber {n : ℕ} (D : Fin n → Fin n → Prop) : ℕ :=
  sSup {k : ℕ | ∃ C : Finset (Fin n), C.card = k ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → D u v}

/-- Every directed simple cycle uses at least two colours. -/
def IsDicoloring {n k : ℕ} (D : Fin n → Fin n → Prop) (c : Fin n → Fin k) : Prop :=
  ∀ (l : ℕ) (hl : 0 < l) (cycle : Fin l ↪ Fin n),
    (∀ i : Fin l, D (cycle i) (cycle ⟨(i.val + 1) % l, Nat.mod_lt _ hl⟩)) →
      ∃ i j : Fin l, c (cycle i) ≠ c (cycle j)

/-- Conjecture 1.5, the directed analogue of Reed's colouring bound. -/
theorem main :
    ∀ (n : ℕ) (D : Fin n → Fin n → Prop), (∀ v, ¬ D v v) →
      ∃ k : ℕ, (k : ℤ) ≤ Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) ∧
        ∃ c : Fin n → Fin k, IsDicoloring D c := by
  sorry

end OMA.S_arxiv_2407_05827
