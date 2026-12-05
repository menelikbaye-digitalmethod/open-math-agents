import Mathlib

/-!
# Forcing scalar products to avoid prescribed values

Source: https://mathoverflow.net/questions/315973
Credit: @zarnab222-dev

Vectors v_1, ..., v_N in F_p^n satisfy condition (*) if for any f_1, ..., f_N in F_p there is
z in F_p^n with <v_j, z> different from f_j for every j; N(p,n) is the largest such N.
The source asserts: one has N(p,1) = p-1, and in general N(p,n) >= (p-1)n, by taking p-1
instances of every basis vector. Stated here, for every prime p: (a) for every n >= 1 the
family made of p-1 copies of each standard basis vector of F_p^n (indexed through
finProdFinEquiv) satisfies (*); (b) some family of p-1 vectors in F_p^1 satisfies (*), and
no family of N >= p vectors in F_p^1 does. Together (a) and (b) say N(p,n) >= (p-1)n and
N(p,1) = p-1. The scalar product is the sum over coordinates of v_j i * z i.
-/

namespace OMA.S_mo_315973

/-- Condition (*) for a family `v` of `N` vectors in `F_p^n`. -/
def Star (p n N : ℕ) (v : Fin N → Fin n → ZMod p) : Prop :=
  ∀ f : Fin N → ZMod p, ∃ z : Fin n → ZMod p, ∀ j : Fin N, (∑ i : Fin n, v j i * z i) ≠ f j

/-- The family of `p-1` copies of each standard basis vector, indexed by `Fin ((p-1)*n)`. -/
def basisFamily (p n : ℕ) : Fin ((p - 1) * n) → Fin n → ZMod p :=
  fun j => Pi.single (finProdFinEquiv.symm j).2 1

theorem main : ∀ p : ℕ, p.Prime →
    (∀ n : ℕ, 1 ≤ n → Star p n ((p - 1) * n) (basisFamily p n)) ∧
    (∃ v : Fin (p - 1) → Fin 1 → ZMod p, Star p 1 (p - 1) v) ∧
    (∀ N : ℕ, p ≤ N → ∀ v : Fin N → Fin 1 → ZMod p, ¬ Star p 1 N v) := by
  sorry

end OMA.S_mo_315973
