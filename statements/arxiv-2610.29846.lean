import Mathlib.Data.Fintype.Perm

namespace OMA.S_arxiv_2610_29846

def packingLength (length overlap copies : ℕ) : ℕ :=
  length + (copies - 1) * (length - overlap)

def windowPosition {length overlap copies : ℕ} (window : Fin copies)
    (position : Fin length) : Fin (packingLength length overlap copies) :=
  ⟨window.val * (length - overlap) + position.val, by
    have hwindow : window.val ≤ copies - 1 := by omega
    have hstart := Nat.mul_le_mul_right (length - overlap) hwindow
    unfold packingLength
    omega⟩

noncomputable def packingCount {length : ℕ} (pattern : Equiv.Perm (Fin length))
    (overlap copies : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun word : Equiv.Perm (Fin (packingLength length overlap copies)) =>
    ∀ (window : Fin copies) (a b : Fin length),
      (word (windowPosition window a) < word (windowPosition window b)) ↔
        pattern a < pattern b).card

def InterleavedEnds {length : ℕ} (pattern : Equiv.Perm (Fin length)) (overlap : ℕ) : Prop :=
  (∀ i : Fin length, i.val < overlap → (pattern i).val = 2 * i.val) ∧
  (∀ i : Fin length, length - overlap ≤ i.val →
    (pattern i).val = 2 * (i.val - (length - overlap)) + 1)

/-- Conjecture 7.1 on extremal regular-overlap packings of consecutive patterns. -/
theorem main :
    ∀ (length overlap copies : ℕ), 1 ≤ overlap → 2 * overlap ≤ length → 1 ≤ copies →
      ∃ optimal : Equiv.Perm (Fin length), InterleavedEnds optimal overlap ∧
        ∀ pattern : Equiv.Perm (Fin length),
          packingCount pattern overlap copies ≤ packingCount optimal overlap copies := by
  sorry

end OMA.S_arxiv_2610_29846
