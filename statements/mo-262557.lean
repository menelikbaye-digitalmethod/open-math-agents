import Mathlib

/-!
# Zappa-Szep products of the group of integers with itself

Source: https://mathoverflow.net/questions/262557/zappa-sz%C3%A9p-products-of-the-group-of-integers-with-itself
Credit: @xor2k

The question (MathOverflow 262557) reads:
  What are all the bijective functions alpha, beta : Z -> Z satisfying the following
  functional equations?
  * alpha(0)=0, beta(0)=0
  * alpha^n(m+m')=alpha^n(m) + alpha^(beta^m(n))(m')
  * beta^m(n+n') = beta^m(n) + beta^(alpha^n(m))(n')
  Here, alpha^n denotes the n-fold composition of alpha. So far I have only found the
  following solutions:
  1) alpha(n)=beta(n)=n
  2) alpha(n)=n, beta(n)=- n (and like
  2') alpha(n)=- n, beta(n)=n
  3) alpha(n)=beta(n)=-n
  I am not even sure if there are more solutions.

What is stated: the answer to the yes-or-no question implicit in the last sentence, namely
that there is a solution of the system other than the four listed ones. The request for a
complete classification and the question whether it is in the literature are not stated
(no candidate classification is given beyond the list).

Reading choices:
* alpha and beta are bijections of the integers, so they are elements of `Equiv.Perm ℤ`;
  the exponents n, m, beta^m(n), alpha^n(m) range over all integers, so alpha^n is the
  integer power in the permutation group (the n-fold composition for n >= 0 and the
  (-n)-fold composition of the inverse for n < 0), as needed for the action of the group Z.
* The four listed solutions are the pairs (id, id), (id, neg), (neg, id), (neg, neg),
  where neg is n |-> -n.
-/

namespace OMA.S_mo_262557

/-- The pair `(α, β)` satisfies the system of functional equations of the question. -/
def IsSolution (α β : Equiv.Perm ℤ) : Prop :=
  α 0 = 0 ∧ β 0 = 0 ∧
  (∀ n m m' : ℤ, (α ^ n) (m + m') = (α ^ n) m + (α ^ ((β ^ m) n)) m') ∧
  (∀ m n n' : ℤ, (β ^ m) (n + n') = (β ^ m) n + (β ^ ((α ^ n) m)) n')

/-- The pair `(α, β)` is one of the four solutions listed in the question. -/
def IsListed (α β : Equiv.Perm ℤ) : Prop :=
  (⇑α = id ∧ ⇑β = id) ∨ (⇑α = id ∧ ⇑β = fun n => -n) ∨
  (⇑α = (fun n => -n) ∧ ⇑β = id) ∨ (⇑α = (fun n => -n) ∧ ⇑β = fun n => -n)

/-- There are more solutions than the four listed in the question. -/
theorem main : ∃ α β : Equiv.Perm ℤ, IsSolution α β ∧ ¬ IsListed α β := by
  sorry

end OMA.S_mo_262557
