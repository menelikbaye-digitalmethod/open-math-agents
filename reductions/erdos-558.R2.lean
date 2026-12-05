import OMAStatements.S_erdos_558

/-!
The multicolor bipartite Ramsey problem splits into a uniform upper bound, the two sharp
asymptotics, and the lower bound in the factorial range. The first part proves finiteness as
well as the polynomial upper bound for every fixed pair of positive part sizes; the lower
bound no longer asks for a two-sided Θ estimate.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_558_R2

open Filter Asymptotics OMA.S_erdos_558

/-- Finite bipartite Ramsey and the polynomial upper bound, without a factorial restriction. -/
def H1 : Prop :=
  (∀ k s t : ℕ, 1 ≤ k → 1 ≤ s → 1 ≤ t → Forces k s t (R k s t)) ∧
  (∀ s t : ℕ, 1 ≤ s → 1 ≤ t →
    (fun k : ℕ => (R k s t : ℝ)) =O[atTop] (fun k : ℕ => (k : ℝ) ^ t))

/-- The sharp asymptotic for `K₂,₂`. -/
def H2 : Prop :=
  (fun k : ℕ => (R k 2 2 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 2)

/-- The sharp asymptotic for `K₃,₃`. -/
def H3 : Prop :=
  (fun k : ℕ => (R k 3 3 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 3)

/-- The lower bound in the factorial range. -/
def H4 : Prop :=
  ∀ s t : ℕ, 1 ≤ t → (t - 1).factorial + 1 ≤ s →
    (fun k : ℕ => (k : ℝ) ^ t) =O[atTop] (fun k : ℕ => (R k s t : ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_erdos_558.main := by
  intro h1 h2 h3 h4
  refine ⟨h1.1, h2, h3, ?_⟩
  intro s t ht hs
  exact ⟨h1.2 s t (by omega) ht, h4 s t ht hs⟩

end OMA.R_erdos_558_R2
