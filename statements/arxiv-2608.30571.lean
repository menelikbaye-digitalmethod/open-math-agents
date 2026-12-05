import Mathlib

/-!
# Lemma 11 of Wang–Sheu–Nguyen: positive semidefiniteness on the hyperplane `N(bᵀ)`

Source: arXiv:2608.30571, Min-Chi Wang, Ruey-Lin Sheu and Huu-Quang Nguyen, "Last two pieces of
the puzzle for unsolvability of a system of two quadratic (in)equalities", Lemma 11 (Section 6.1).

This file formalizes a PROVEN result of the paper (Lemma 11, proved in the paper itself), not the
catalogue's open conjecture. The catalogue sentence is: "Two challenging cases remain open: the
nonhomogeneous Calabi Theorem which determines when $\{f(x)=0\}\cap \{g(x)=0\}=\emptyset $; and
the nonhomogeneous (strict) Finsler lemma to determine whether
$\{f(x)\leq 0\}\cap \{g(x)=0\}=\emptyset .$"

Notation of the paper (verbatim). "Let S n denote the set of all real symmetric n × n matrices.
[...] For a matrix Q, we denote by R(Q), N (Q), and Q† its range space, null space, and the
Moore–Penrose inverse of Q, respectively. For a symmetric matrix P we write P ⪯ 0, P ≺ 0, P ⪰ 0,
and P ≻ 0 to indicate that P is negative semi-definite, negative definite, positive
semi-definite, [and positive definite]." The quadratic functions are
"f (x) = xT Ax + 2aT x + a0 and g(x) = xT Bx + 2bT x + b0", with "A, B ∈ S n [...] symmetric
matrices".

Lemma 11 (verbatim). "Suppose that A has exactly one negative eigenvalue and V ∈ Rn×(n−1) is
the matrix basis of N (bT ) with b ̸= 0. Then, V T AV ⪰ 0 if and only if b ∈ R(A) and
bT A† b ≤ 0."

Translation choices:
* `A` is a real symmetric `n × n` matrix (`A.IsHermitian`, which over `ℝ` is `Aᵀ = A`). "Exactly
  one negative eigenvalue" (counted with multiplicity, as in the paper's proof: "α1 < 0, αi > 0
  for 1 < i ≤ k, and αi = 0 for k + 1 ≤ i ≤ n") is
  `(Finset.univ.filter fun i => hA.eigenvalues i < 0).card = 1`.
* "V ∈ Rn×(n−1) is the matrix basis of N(bT)": `V : Matrix (Fin n) (Fin (n - 1)) ℝ` whose column
  space is exactly `N(bᵀ) = {y | b ⬝ᵥ y = 0}`, i.e. `Set.range V.mulVec = {y | b ⬝ᵥ y = 0}`. Since
  `b ≠ 0`, `N(bᵀ)` has dimension `n − 1`, so `n − 1` columns spanning it are automatically linearly
  independent; not assuming independence separately is therefore harmless.
* `V T AV ⪰ 0` is `(Vᵀ * A * V).PosSemidef`.
* `A†` is the Moore–Penrose inverse, characterized by the four Penrose equations: the statement
  holds for every `P` with `A * P * A = A`, `P * A * P = P`, `(A * P)ᵀ = A * P`,
  `(P * A)ᵀ = P * A` (such a `P` exists and is unique).
* `b ∈ R(A)` is `b ∈ Set.range A.mulVec`, and `bT A† b` is `b ⬝ᵥ (P *ᵥ b)`.
-/

namespace OMA.S_arxiv_2608_30571

open Matrix

/-- Lemma 11 of arXiv:2608.30571. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (b : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin (n - 1)) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
    (Finset.univ.filter fun i => hA.eigenvalues i < 0).card = 1 →
    b ≠ 0 →
    Set.range V.mulVec = {y | b ⬝ᵥ y = 0} →
    A * P * A = A → P * A * P = P → (A * P)ᵀ = A * P → (P * A)ᵀ = P * A →
    ((Vᵀ * A * V).PosSemidef ↔ (b ∈ Set.range A.mulVec ∧ b ⬝ᵥ (P *ᵥ b) ≤ 0)) := by
  sorry

end OMA.S_arxiv_2608_30571
