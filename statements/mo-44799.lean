import Mathlib

/-!
# Standard polynomials applied to matrices (bis)

Source: https://mathoverflow.net/questions/44799
Credit: @bry789123-star

The post defines the standard polynomial
`S_r(x_1, ..., x_r) = sum over sigma in S_r of sign(sigma) x_{sigma(1)} ... x_{sigma(r)}`
in non-commuting indeterminates, applies it to `n`-by-`n` matrices over a field `k`,
and lists as known: if `r` is even, then
`S_r(A_1 + alpha_1 I_n, ..., A_r + alpha_r I_n) = S_r(A_1, ..., A_r)`.
That fact is stated here.  The post's other listed facts (the trace statement and the
Amitsur-Levitzki theorem) and its actual question (the image of `S_r` on matrices)
are not what is stated.
-/

namespace OMA.S_mo_44799

/-- The standard polynomial `S_r` evaluated at `x_1, ..., x_r` in a ring. -/
def stdPoly {R : Type*} [Ring R] {r : ℕ} (x : Fin r → R) : R :=
  ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (List.ofFn fun i => x (σ i)).prod

theorem main : ∀ (k : Type) [Field k] (n r : ℕ), Even r →
    ∀ (A : Fin r → Matrix (Fin n) (Fin n) k) (α : Fin r → k),
      stdPoly (fun i => A i + α i • (1 : Matrix (Fin n) (Fin n) k)) = stdPoly A := by
  sorry

end OMA.S_mo_44799
