import Mathlib

/-!
# (Non)complete abelian groups in the transfinite p-adic topology

Source: https://mathoverflow.net/questions/454737
Credit: @pankajarm

What is stated: for every prime p there is an abelian group A which is p-adic omega-quasi-complete
(the map from A to the inverse limit of the A / p^n A is surjective) but not p-adic
(omega+omega)-quasi-complete (the map from A to the inverse limit of the A / p^alpha A over
alpha < omega+omega is not surjective). This is the final Question of the post, answered yes.
Reading choices: `pPow p A n` is p^n A, `pOmega p A` is p^omega A (the intersection of all p^n A),
and `pOmegaPlus p A n` is p^(omega+n) A = p^n (p^omega A), as given by the recursion in the post.
An element of the inverse limit over n < omega is a sequence of classes of a n modulo p^n A with
a (n+1) - a n in p^n A, and it comes from x in A exactly when x - a n lies in p^n A for all n; this
is the first conjunct. The ordinals omega+n are cofinal in omega+omega, so the inverse limit over
alpha < omega+omega is the inverse limit over the subgroups p^(omega+n) A, and surjectivity is
spelled out in the same way with `pOmegaPlus`; the second conjunct is its negation. Epimorphism is
read as surjective homomorphism. A lives in `Type`.
Asks left out: none (the post only asks for existence of such a group).
How it is settled: proved in the proof file. A is the group of pairs (q, c) with q rational and c in
the product of the Z/p^n such that q mod Z equals psi(c), where psi is a character of the product
with values in Q/Z sending the n-th unit vector to 1/p^n (it exists because Q/Z is injective). Then
p^omega A is a copy of Z, A / p^omega A is the complete product, and Z is not p-adically complete.
-/

namespace OMA.S_mo_454737

/-- The subgroup `p^n A` of an abelian group `A`. -/
def pPow (p : ℕ) (A : Type) [AddCommGroup A] (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (p ^ n) : A →+ A).range

/-- The subgroup `p^ω A`, the intersection of all `p^n A`. -/
def pOmega (p : ℕ) (A : Type) [AddCommGroup A] : AddSubgroup A :=
  ⨅ n : ℕ, pPow p A n

/-- The subgroup `p^(ω+n) A = p^n (p^ω A)`. -/
def pOmegaPlus (p : ℕ) (A : Type) [AddCommGroup A] (n : ℕ) : AddSubgroup A :=
  (pOmega p A).map (nsmulAddMonoidHom (p ^ n) : A →+ A)

theorem main : ∀ p : ℕ, p.Prime → ∃ (A : Type) (_ : AddCommGroup A),
    (∀ a : ℕ → A, (∀ n, a (n + 1) - a n ∈ pPow p A n) →
      ∃ x : A, ∀ n, x - a n ∈ pPow p A n) ∧
    ¬ (∀ a : ℕ → A, (∀ n, a (n + 1) - a n ∈ pOmegaPlus p A n) →
      ∃ x : A, ∀ n, x - a n ∈ pOmegaPlus p A n) := by sorry

end OMA.S_mo_454737
