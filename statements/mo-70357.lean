import Mathlib

/-! MathOverflow 70357, Artem Kaznatcheev, “Lower bounding the maximum size of
sets in a set family with union promise” (https://mathoverflow.net/q/70357).
This is the expressly requested two-certificate case, including overlapping
certificates of unequal sizes. Gerhard Paseman's answer discusses bounds for
disjoint equinumerous certificates. We characterize the attainable size caps
for two given certificates, not the question for general families. Rows are
indexed, so different indices may carry the same set. The union promise uses
the author's real threshold εm; t is its integer ceiling for the size bound. -/
namespace OMA.S_mo_70357

theorem main : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (ε : ℝ),
    0 ≤ ε → ε < 1 / 2 → ∀ (A B : Finset (Fin n)) (s : ℕ),
    let t := ⌈ε * (m : ℝ)⌉₊
    (∃ S : Fin m → Finset (Fin n), (∀ i, (S i).card ≤ s) ∧
      ∀ I : Finset (Fin m), ε * (m : ℝ) ≤ (I.card : ℝ) → A ⊆ I.biUnion S ∨ B ⊆ I.biUnion S) ↔
      (t = 0 → A = ∅ ∨ B = ∅) ∧ min A.card B.card * (m - t + 1) ≤ m * s := by
  sorry

end OMA.S_mo_70357
