import Mathlib

/-!
# Twisted permutations

Source: https://mathoverflow.net/questions/449195
Credit: @faddat

The question: We consider a set E with an involution (having perhaps fixed points). We denote
orbits by {x, x̄} (with x̄ = x in the case of a fixed point). We consider sequences
(x_1, ..., x_n) in E^n. Given i in {1, ..., n-1}, we consider the involution σ_i acting on
such sequences as follows:

  σ_i(x_1, ..., x_{i-1}, a, b, x_{i+2}, ..., x_n) = (x_1, ..., x_{i-1}, τ(a,b), x_{i+2}, ..., x_n)

with τ(a,b) in E^2 defined by τ(a,a) = (a,a), τ(a,ā) = (ā,a), and τ(a,b) = (b̄,ā) if a is not
in {b, b̄}.

Claim: This defines a representation of S_n. (The proof is a straightforward check that the
defining relation σ_1 σ_2 σ_1 = σ_2 σ_1 σ_2 holds in all possible cases.)

We formalise this Claim in the form in which the question itself phrases its proof: the maps
σ_i satisfy the defining (Coxeter) relations of the symmetric group S_n on the adjacent
transpositions s_i = (i, i+1), namely

* σ_i ∘ σ_i = id                                (each σ_i is an involution),
* σ_i ∘ σ_{i+1} ∘ σ_i = σ_{i+1} ∘ σ_i ∘ σ_{i+1}   (braid relation),
* σ_i ∘ σ_j = σ_j ∘ σ_i  when |i - j| ≥ 2       (far commutation).

Since S_n is presented by the generators s_1, ..., s_{n-1} subject to exactly these relations,
they are equivalent to s_i ↦ σ_i extending to an action of S_n on E^n.

Interpretation choices.
* `E` is an arbitrary type with decidable equality and `bar : E → E` is an involution
  (`Function.Involutive bar`), fixed points allowed.
* `tau bar a b` is τ(a,b). The three clauses of the question overlap only when a = ā = b, where
  they agree; we test `a = b` first, then `b = bar a` (giving (ā, a) = (b, a)), and otherwise
  return (b̄, ā).
* Sequences are functions `Fin n → E` (indices 0, ..., n-1 instead of 1, ..., n).
  `sigma bar p q x` applies τ to the entries of `x` in positions `p` and `q` and leaves the
  other entries unchanged; σ_i is `sigma bar p q` with `q` the position right after `p`,
  which is expressed by the hypothesis `q.val = p.val + 1`.
-/

namespace OMA.S_mo_449195

/-- The map τ of the question: τ(a,a) = (a,a), τ(a,ā) = (ā,a), and τ(a,b) = (b̄,ā) otherwise. -/
def tau {E : Type} [DecidableEq E] (bar : E → E) (a b : E) : E × E :=
  if a = b then (a, b) else if b = bar a then (b, a) else (bar b, bar a)

/-- Apply τ to the entries in positions `p` and `q` of a sequence, leaving the others fixed. -/
def sigma {E : Type} [DecidableEq E] (bar : E → E) {n : ℕ} (p q : Fin n) (x : Fin n → E) :
    Fin n → E :=
  fun j => if j = p then (tau bar (x p) (x q)).1
    else if j = q then (tau bar (x p) (x q)).2 else x j

/-- The twisted maps σ_i satisfy the Coxeter relations of the symmetric group: they are
involutions, adjacent ones satisfy the braid relation, and non-adjacent ones commute. -/
theorem main : ∀ (E : Type) [DecidableEq E] (bar : E → E), Function.Involutive bar → ∀ n : ℕ,
    (∀ p q : Fin n, q.val = p.val + 1 → ∀ x : Fin n → E,
      sigma bar p q (sigma bar p q x) = x) ∧
    (∀ p q r : Fin n, q.val = p.val + 1 → r.val = q.val + 1 → ∀ x : Fin n → E,
      sigma bar p q (sigma bar q r (sigma bar p q x)) =
        sigma bar q r (sigma bar p q (sigma bar q r x))) ∧
    (∀ p q r s : Fin n, q.val = p.val + 1 → s.val = r.val + 1 → q.val < r.val →
      ∀ x : Fin n → E, sigma bar p q (sigma bar r s x) = sigma bar r s (sigma bar p q x)) := by
  sorry

end OMA.S_mo_449195
