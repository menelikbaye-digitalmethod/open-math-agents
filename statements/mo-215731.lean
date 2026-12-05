import Mathlib
/-! # About the partial expectation polynomials in the Interlacing-I paper and perfect matchings
https://mathoverflow.net/questions/215731

Label the two sides so the first perfect matching is on the diagonal. `G` is the edge set and `P` the exposed edges (in particular, any matching-ordered prefix). False encodes +1. `expectationPoly` sums over completions, as in Definition 4.3; dividing by their number gives the conditional expectation. The first matching can be normalized away: subsequent prescribed edges retain only their sign relative to the first matching edge at their left endpoint. -/
namespace OMA.S_mo_215731
abbrev Signings (n : ℕ) := Fin n × Fin n → Bool
def val (b : Bool) : ℤ := if b then -1 else 1
def adj {n : ℕ} (G : Finset (Fin n × Fin n)) (s : Signings n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ
 | .inl i, .inr j | .inr j, .inl i => if (i,j) ∈ G then val (s (i,j)) else 0
 | _, _ => 0
noncomputable def expectationPoly {n : ℕ} (G P : Finset (Fin n × Fin n)) (s : Signings n) : Polynomial ℤ :=
 ∑ t : Signings n, if (∀ e ∈ P, t e = s e) ∧ (∀ e ∉ G, t e = false) then (adj G t).charpoly else 0

theorem main : ∀ (n : ℕ) (G P : Finset (Fin n × Fin n)), P ⊆ G → ∀ s : Signings n,
 expectationPoly G P s = expectationPoly G P (fun e => xor (if (e.1,e.1) ∈ P then s (e.1,e.1) else false) (s e)) := by sorry
end OMA.S_mo_215731
