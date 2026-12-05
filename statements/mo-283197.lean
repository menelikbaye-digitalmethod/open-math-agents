import Mathlib

/-! # Is the Evasiveness Conjecture strong enough to constructively imply the negation of the Pizzazz-conjecture?
https://mathoverflow.net/questions/283197
-/
namespace OMA.S_mo_283197

/-- A faithful orthogonal representation in real Euclidean coordinates. -/
def Representable {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ v : Fin n → Fin d → ℝ, (∀ i, v i ≠ 0) ∧
    ∀ i j, i ≠ j → (G.Adj i j ↔ ∑ k, v i k * v j k = 0)

/-- An unconditional counterexample to monotone decrease under edge deletion. -/
theorem main : ∃ n d : ℕ, ∃ G H : SimpleGraph (Fin n), H ≤ G ∧
    Representable d G ∧ ¬ Representable d H := by sorry
end OMA.S_mo_283197
