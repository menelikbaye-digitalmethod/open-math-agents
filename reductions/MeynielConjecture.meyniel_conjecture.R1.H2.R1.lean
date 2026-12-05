import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R1

-- Reduction MeynielConjecture.meyniel_conjecture.R1.H2.R1 of step MeynielConjecture.meyniel_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Squared-Bound Reduction of Meyniel's Conjecture (`MeynielConjecture`)

Eliminates `ℝ`, `C : ℝ`, and `Real.sqrt` completely from
`OMA.R_MeynielConjecture_meyniel_conjecture_R1.H2`, reducing the small-maximum-degree cop-number
bound `deg(v) < √N → copNumber G ≤ C * √N` equivalently to the pure natural-number bound
`deg(v) ^ 2 < N → copNumber G ^ 2 ≤ K * N`.
-/

namespace OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1

open MeynielConjecture

def H1 : Prop :=
  (∃ K : ℕ, 1 ≤ K ∧ ∀ (N : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    Fintype.card V ≤ N → (∀ v : V, (G.neighborSet v).ncard ^ 2 < N) →
    copNumber G ^ 2 ≤ K * N) →
  (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    Fintype.card V ≤ N → (∀ v : V, ((G.neighborSet v).ncard : ℝ) < Real.sqrt N) →
    (copNumber G : ℝ) ≤ C * Real.sqrt N)

def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ (N : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    Fintype.card V ≤ N → (∀ v : V, (G.neighborSet v).ncard ^ 2 < N) →
    copNumber G ^ 2 ≤ K * N

theorem main : H1 → H2 → OMA.R_MeynielConjecture_meyniel_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_MeynielConjecture_meyniel_conjecture_R1_H2_R1
