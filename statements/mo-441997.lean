import Mathlib

/-!
# The maximal subgroups of a finite solvable group

Source: https://mathoverflow.net/questions/441997/the-maximal-subgroups-of-a-finite-solvable-group
Credit: @xor2k

The question (MathOverflow 441997) reads:
  G is a finite solvable group and G = Q ⋊ (P × R), where P ∈ Syl_p(G) with P is cyclic,
  Q ∈ Syl_q(G) with Q is normal elementary abelian, R ∈ Syl_2(G) with |R| = 2. Furthermore,
  C_P(R) = P and C_Q(R) = 1.
  Let M_1 be a maximal subgroup of PQ. By the solvability of G, we have that p ∣ |PQ:M_1| or
  q ∣ |PQ:M_1|. If p ∣ |PQ:M_1|, then Q ≤ M_1. Can we get that M_1 ⊴ G when p ∣ |PQ:M_1|?

What is stated: the answer YES. All hypotheses of the question are kept.

Reading choices:
* p, q and 2 are distinct primes (the notation Syl_p, Syl_q, Syl_2 for three different Sylow
  subgroups of a semidirect product).
* G = Q ⋊ (P × R) is expressed by: Q is normal, Q ⊓ (P ⊔ R) = ⊥, Q ⊔ (P ⊔ R) = ⊤, and the
  elements of P commute with the elements of R (this is C_P(R) = P, which also makes P ⊔ R the
  direct product P × R, since P ⊓ R = ⊥ for orders that are coprime).
* Elementary abelian: Q is commutative and x ^ q = 1 for every x in Q.
* C_Q(R) = 1: an element of Q that commutes with every element of R is 1.
* Solvability of G is stated as a hypothesis (it also follows from the other ones).
* PQ is the subgroup P ⊔ Q, a maximal subgroup M_1 of PQ is a proper subgroup of P ⊔ Q such that
  no subgroup lies strictly between M_1 and P ⊔ Q, and |PQ:M_1| is `M₁.relIndex (P ⊔ Q)`.
* M_1 ⊴ G is `M₁.Normal` (normal in G).

The page had no answers in the MathOverflow data dump of April 2024; later answers and edits
were not seen.
-/

namespace OMA.S_mo_441997

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (p q : ℕ) [Fact p.Prime] [Fact q.Prime],
      p ≠ q → p ≠ 2 → q ≠ 2 → Group.IsSolvable G →
      ∀ (P : Sylow p G) (Q : Sylow q G) (R : Sylow 2 G),
        IsCyclic (P : Subgroup G) →
        (Q : Subgroup G).Normal →
        (∀ x ∈ (Q : Subgroup G), ∀ y ∈ (Q : Subgroup G), x * y = y * x) →
        (∀ x ∈ (Q : Subgroup G), x ^ q = 1) →
        Nat.card (R : Subgroup G) = 2 →
        (Q : Subgroup G) ⊓ ((P : Subgroup G) ⊔ (R : Subgroup G)) = ⊥ →
        (Q : Subgroup G) ⊔ ((P : Subgroup G) ⊔ (R : Subgroup G)) = ⊤ →
        (∀ x ∈ (P : Subgroup G), ∀ r ∈ (R : Subgroup G), x * r = r * x) →
        (∀ x ∈ (Q : Subgroup G), (∀ r ∈ (R : Subgroup G), x * r = r * x) → x = 1) →
        ∀ M₁ : Subgroup G,
          M₁ < (P : Subgroup G) ⊔ (Q : Subgroup G) →
          (∀ H : Subgroup G, M₁ < H → H ≤ (P : Subgroup G) ⊔ (Q : Subgroup G) →
            H = (P : Subgroup G) ⊔ (Q : Subgroup G)) →
          p ∣ M₁.relIndex ((P : Subgroup G) ⊔ (Q : Subgroup G)) →
          M₁.Normal := by
  sorry

end OMA.S_mo_441997
