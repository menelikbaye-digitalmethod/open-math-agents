import Mathlib

/-!
# A rainbow perfect matching in an edge-colored graph with spanning color classes

Source: https://mathoverflow.net/questions/396913
Credit: @zarnab222-dev

Proposition 3 of the source (k(n) <= n'-2 for n' = n/2 even) rests on this construction: on
K_n with vertices v_1..v_n', u_1..u_n', the edge v_i u_j gets color i + j mod n' and all
remaining edges get color n'; then every color class is spanning, and there is no rainbow
perfect matching, so Claim 2 fails with n - k = n' + 1 colors. This states, for every even
n' >= 2, both properties of that coloring. Here vertices are `Sum.inl i` (v_(i+1)) and
`Sum.inr j` (u_(j+1)) for i, j : Fin n'; `col` gives the color of the edge between two
distinct vertices; a perfect matching is a fixed-point-free involution sigma (each v matched
to sigma v), and it is rainbow when two matching edges of the same color coincide, i.e.
col v (sigma v) = col w (sigma w) forces w = v or w = sigma v.
-/

namespace OMA.S_mo_396913

/-- Color of the edge between two vertices of `K_(2m)`, with the source's 1-based labels. -/
def col (m : ℕ) : Fin m ⊕ Fin m → Fin m ⊕ Fin m → ℕ
  | .inl i, .inr j => ((i : ℕ) + 1 + ((j : ℕ) + 1)) % m
  | .inr j, .inl i => ((i : ℕ) + 1 + ((j : ℕ) + 1)) % m
  | _, _ => m

theorem main : ∀ m : ℕ, 2 ≤ m → Even m →
    (∀ c ≤ m, ∀ v : Fin m ⊕ Fin m, ∃ w, w ≠ v ∧ col m v w = c) ∧
    ¬ ∃ σ : Equiv.Perm (Fin m ⊕ Fin m), (∀ v, σ v ≠ v) ∧ (∀ v, σ (σ v) = v) ∧
        ∀ v w, col m v (σ v) = col m w (σ w) → w = v ∨ w = σ v := by
  sorry

end OMA.S_mo_396913
