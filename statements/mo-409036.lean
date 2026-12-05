import Mathlib

/-!
# Counting ordered triples of subsets with zero total sum

Source: https://mathoverflow.net/questions/409036

For a finite abelian group, form the polynomial product of (1 + t X^x) over its
elements, multiplying the X-symbols in the group algebra. Take the coefficient
of t^k, cube it, and take the coefficient at the group identity. This gives
the count of ordered triples. For an infinite group, the cardinality is
that of the group when k is positive, and is one when k is zero.
-/

open scoped BigOperators

namespace OMA.S_mo_409036

def total {G : Type*} [AddCommGroup G] (p : Finset G × Finset G × Finset G) : G :=
  (∑ x ∈ p.1, x) + (∑ x ∈ p.2.1, x) + (∑ x ∈ p.2.2, x)

abbrev Triples (G : Type*) [AddCommGroup G] (k : ℕ) :=
  {p : Finset G × Finset G × Finset G //
    p.1.card = k ∧ p.2.1.card = k ∧ p.2.2.card = k ∧ total p = 0}

noncomputable def generating {G : Type*} [AddCommGroup G] [Fintype G] :
    Polynomial (AddMonoidAlgebra ℕ G) :=
  ∏ x : G, (1 + Polynomial.monomial 1 (AddMonoidAlgebra.single x 1))

theorem main :
    (∀ (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ),
      Nat.card (Triples G k) = (((generating (G := G)).coeff k) ^ 3).coeff 0) ∧
    (∀ (G : Type) [AddCommGroup G] [Infinite G] (k : ℕ),
      Cardinal.mk (Triples G k) = if k = 0 then 1 else Cardinal.mk G) := by
  sorry

end OMA.S_mo_409036
