import Mathlib
/-! # If a graph invariant is NP-Hard, is its "deck ratio" NP-Hard as well?
https://mathoverflow.net/questions/118439

Counterexample (in the usual sense unless P=NP): one exact value of the invariant solves CLIQUE on the explicit two-clone blowup, while the promised ratio is constant. The blowup adjacency matrix is obtained by duplicating each row and column.
-/
namespace OMA.S_mo_118439
abbrev Inv := {V : Type} → [Fintype V] → SimpleGraph V → ℚ
def cardG {V : Type} (G : SimpleGraph V) (v : V) := G.induce {w | w ≠ v}
def clones {V : Type} (G : SimpleGraph V) := G.comap (Prod.fst : V × Bool → V)
theorem main : ∃ ψ : Inv,
 (∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W), (G ≃g H) → ψ G = ψ H) ∧
 (∀ {V : Type} [Fintype V] (G : SimpleGraph V), ψ (clones G) = 1 + (G.cliqueNum : ℚ)) ∧
 (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V), (∃ u v : V, ψ (cardG G u) ≠ ψ (cardG G v)) → (∑ v : V, ψ (cardG G v)) ≠ 0 ∧ ψ G / (∑ v : V, ψ (cardG G v)) = 0) := by sorry
end OMA.S_mo_118439
