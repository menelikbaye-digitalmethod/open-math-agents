import OMAStatements.S_arxiv_2112_02854

namespace OMA.R_arxiv_2112_02854_R1

open OMA.S_arxiv_2112_02854

/-- The proposed least value belongs to the defining set. -/
def H1 : Prop :=
  ∀ d : ℕ, 11 ≤ d → ((((d - 1 : ℕ) : ENNReal) / ((d - 2 : ℕ) : ENNReal))) ∈ {e : ENNReal | ∃ w : ℕ → Fin d, Function.Surjective w ∧ Balanced w ∧ e = critExp w}

/-- Every element of the defining set has the proposed least value as its bound. -/
def H2 : Prop :=
  ∀ d : ℕ, 11 ≤ d → ∀ m ∈ {e : ENNReal | ∃ w : ℕ → Fin d, Function.Surjective w ∧ Balanced w ∧ e = critExp w}, ((((d - 1 : ℕ) : ENNReal) / ((d - 2 : ℕ) : ENNReal))) ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2112_02854.main := by
  intro h1 h2 d hd
  exact ⟨h1 d hd, fun m hm => h2 d hd m hm⟩

end OMA.R_arxiv_2112_02854_R1
