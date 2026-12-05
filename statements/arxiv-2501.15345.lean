import Mathlib

/-!
# Guaranteed bound improvements from pseudo basic steps

Source: https://arxiv.org/abs/2501.15345
Credit: @marcusbuffett

The bound of Section 3.1 (Proposition 4 and Corollary 1), for every partition of
the disjunctions of a feasible problem. Within block b the sets F b j are
intersected before convexification. These sets may be arbitrary compact sets,
including the paper's finite unions of compact convex disjuncts. Linear
functionals represent the multiplier vectors. The cost is their sum.

The equality in the last implication says the original multipliers attain the
old hull value. Taking one block of size two and all other blocks singleton
gives the basic-step improvement bound (13).
-/

namespace OMA.S_arxiv_2501_15345

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Cost (n : ℕ) := Vec n →L[ℝ] ℝ

noncomputable def minimum {n : ℕ} (f : Cost n) (s : Set (Vec n)) : ℝ := sInf (f '' s)

theorem main : ∀ (n : ℕ) (p : ℕ) (m : Fin (p+1) → ℕ)
    (F : (b : Fin (p+1)) → Fin (m b + 1) → Set (Vec n))
    (mult : (b : Fin (p+1)) → Fin (m b + 1) → Cost n),
    (∀ b j, IsCompact (F b j)) → (∃ x, ∀ b j, x ∈ F b j) →
    let blocks := fun b => ⋂ j, F b j
    let μ := fun b => ∑ j, mult b j
    let c := ∑ b, μ b
    let oldLR := ∑ b, ∑ j, minimum (mult b j) (F b j)
    let pseudo := ∑ b, minimum (μ b) (blocks b)
    let oldHull := minimum c (⋂ b, ⋂ j, closedConvexHull ℝ (F b j))
    let newHull := minimum c (⋂ b, closedConvexHull ℝ (blocks b))
    oldLR ≤ pseudo ∧ pseudo ≤ newHull ∧
      (oldHull = oldLR → 0 ≤ pseudo - oldLR ∧ pseudo - oldLR ≤ newHull - oldHull) := by sorry

end OMA.S_arxiv_2501_15345
