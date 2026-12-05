import Mathlib

namespace OMA.S_mo_483143

def below {n : ℕ} (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) :=
  F.filter (· ⊆ S)

noncomputable def q {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : ℝ :=
  ∑ S ∈ A.powerset, (-1 : ℝ) ^ (A.card - S.card) *
    ((below F S).card * Real.logb 2 (below F S).card)

def report {n : ℕ} (watched B : Finset (Fin n)) : Option (Finset (Fin n)) :=
  if Disjoint watched B then none else some B

/-- Conditional entropy in bits of a uniform draw from Ω given the report f. -/
noncomputable def conditionalBits {α β : Type*} [DecidableEq β]
    (Ω : Finset α) (f : α → β) : ℝ :=
  (∑ b ∈ Ω, Real.logb 2 (Ω.filter (fun c => f c = f b)).card) / Ω.card

/-- Co-information of the draw and all individual reports on A, in bits. -/
noncomputable def coInformation {n : ℕ} (Ω : Finset (Finset (Fin n))) (A : Finset (Fin n)) : ℝ :=
  ∑ S ∈ A.powerset, (-1 : ℝ) ^ (A.card - S.card) * conditionalBits Ω (report (A \ S))

theorem main : ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∀ B ∈ F, ∀ C ∈ F, B ∪ C ∈ F) → ∀ A ∈ F,
    q F A = (below F A).card * coInformation (below F A) A := by sorry

end OMA.S_mo_483143
