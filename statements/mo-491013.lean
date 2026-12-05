import Mathlib

/-!
# When is `K[Sₙ] → End_K(V^{⊗r})` injective?

Source: https://mathoverflow.net/questions/491013, the second answer (the one that starts
"This answer is intended to answer the original question"). With `V = Kⁿ` and the Weyl group
`Wₙ ≅ Sₙ` of `GLₙ(K)` acting by permutation matrices, diagonally on `V^{⊗r}` (`r ≥ 1`), the answer
states, citing Lemma 4.1 of Bowman, Doty and Martin (2022), that the representation
`Φ_{n,r} : K[Wₙ] → End_K(V^{⊗r})` "is injective if and only if `r ≥ n`".

Conventions: `K = ℚ` (the answer asks for a large enough field; `ℚ` is infinite of
characteristic `0`). The basis vectors `e_{g(1)} ⊗ ⋯ ⊗ e_{g(r)}` of `V^{⊗r}` are indexed by the maps
`g : Fin r → Fin n`, and the permutation `σ` sends this vector to `e_{σ(g(1))} ⊗ ⋯ ⊗ e_{σ(g(r))}`,
so `Φ(σ)` is the matrix `P n r σ` with entry `1` at `(σ ∘ g, g)` and `0` elsewhere. The linear
map `Φ_{n,r}` from the group algebra is injective exactly when the `n!` matrices `P n r σ` are
linearly independent over `ℚ`, which is how injectivity is stated.

Stated: the answer's claim, for all `n` and all `r ≥ 1`. Not stated: the question itself
(embedding the Iwahori–Hecke algebra in the `q`-Schur algebra) and the rest of the answer.

Credit: @yhay81
-/

namespace OMA.S_mo_491013

/-- The matrix of the permutation `σ` of `Fin n` acting on the `r`-th tensor power of `ℚⁿ`,
in the basis indexed by `g : Fin r → Fin n`: the entry at `(f, g)` is `1` when `f = σ ∘ g`. -/
def P (n r : ℕ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin r → Fin n) (Fin r → Fin n) ℚ :=
  fun f g => if f = σ ∘ g then 1 else 0

/-- `Φ_{n,r}` is injective (the matrices `P n r σ` are linearly independent) if and only if
`r ≥ n`. -/
theorem main : ∀ n r : ℕ, 1 ≤ r → (LinearIndependent ℚ (P n r) ↔ n ≤ r) := by
  sorry

end OMA.S_mo_491013
