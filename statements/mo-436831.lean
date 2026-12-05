import Mathlib
/-! # Path cover with sets of nodes
https://mathoverflow.net/questions/436831

Decision-version NP-completeness via bounded certificates and the explicit
reduction from Set Cover. Vertices are topologically numbered. The reduction
uses incidence vertices colored by element, with forward edges within sets;
it has at most m*n vertices and (m*n)^2 edges.
-/
namespace OMA.S_mo_436831
def Path {V : Type} (E : V → V → Prop) (p : List V) := p ≠ [] ∧ p.IsChain E
def Covers {V C : Type} (E : V → V → Prop) (color : V → C) (b : ℕ) :=
 ∃ ps : List (List V), ps.length ≤ b ∧ (∀ p ∈ ps, Path E p) ∧ ∀ c, ∃ p ∈ ps, ∃ v ∈ p, color v = c
abbrev Inc {m n : ℕ} (a : Fin m → Fin n → Bool) := {v : Fin m × Fin n // a v.1 v.2 = true}
def edge {m n : ℕ} {a : Fin m → Fin n → Bool} (u v : Inc a) := u.val.1 = v.val.1 ∧ u.val.2 < v.val.2
theorem main :
 (∀ (N k b : ℕ) (E : Fin N → Fin N → Prop) (h : ∀ x y, E x y → x < y) (c : Fin N → Fin k),
 Covers E c b ↔ ∃ ps : List (List (Fin N)), ps.length ≤ min b k ∧ (∀ p ∈ ps, Path E p ∧ p.length ≤ N) ∧ ∀ i, ∃ p ∈ ps, ∃ v ∈ p, c v = i) ∧
 (∀ (m n b : ℕ) (a : Fin m → Fin n → Bool) (_ : ∀ j, ∃ i, a i j = true),
 (∃ s : Finset (Fin m), s.card ≤ b ∧ ∀ j, ∃ i ∈ s, a i j = true) ↔ Covers (@edge m n a) (fun v => v.val.2) b) := by sorry
end OMA.S_mo_436831
