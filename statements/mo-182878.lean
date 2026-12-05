import Mathlib

/-! Source: https://mathoverflow.net/questions/182878 -/

namespace OMA.S_mo_182878

/-- Candidate hitting sets obtained by choosing a single point from every generator. -/
def candidates {n : ℕ} (B : Finset (Finset (Fin n))) : Set (Finset (Fin n)) :=
  {s | ∃ c : B → Fin n, (∀ b : B, c b ∈ b.val) ∧ s = B.attach.image c}

/-- The complementary lower basis consists of complements of the inclusion-minimal sets obtained by choosing one point from each upper generator. -/
theorem main : ∀ {n : ℕ} (B : Finset (Finset (Fin n))) (x : Finset (Fin n)),
    ((∀ b ∈ B, ¬ b ⊆ x) ∧
      (∀ y, x ⊆ y → (∀ b ∈ B, ¬ b ⊆ y) → y = x)) ↔
    xᶜ ∈ candidates B ∧
      ∀ s ∈ candidates B, s ⊆ xᶜ → s = xᶜ := by sorry

end OMA.S_mo_182878
