import Mathlib

/-!
# Natural unit interval orders avoid (3+1) and (2+2)

Source: https://arxiv.org/abs/2003.12123 (Dongkwan Kim, Pavlo Pylyavskyy, Robinson-Schensted
correspondence for unit interval orders, Lemma 3.4 (label lem:3122), with Definition 3.3)

Notation of the paper (Section 2.2): for a partial order P on [1,n], a ≺_P b if a is smaller
than b with respect to P; a ←_P b (or b →_P a) if a < b and a ≺_P b; a ∼_P b if a and b are
not comparable with respect to P (and a ≠ b).

> Definition 3.3. We say that a partial order P on [1,n] is a natural unit interval order if
> • the usual order is a linearization of P, i.e. if a ≺_P b then a < b, and
> • if b ←_P c, a ∼_P b, and a ∼_P c, then b < a < c.
>
> Lemma 3.4. Suppose that P is a natural unit interval order on [1,n]. Then,
> (1) there does not exist a,b,c,d ∈ [1,n] such that a →_P b →_P c, a ∼_P d, and d ∼_P c, and
> (2) there does not exist a,b,c,d ∈ [1,n] such that a →_P b, c →_P d, c ∼_P b, and a ∼_P d.

What is stated: Lemma 3.4, both parts, for every n and every natural unit interval order on
[1,n] in the sense of Definition 3.3.

Conventions: [1,n] is `Fin n` (the order-preserving shift i ↦ i − 1), with its usual order <.
The partial order P is given by its strict relation `lt` (lt a b means a ≺_P b), an arbitrary
strict order (`IsStrictOrder`: irreflexive and transitive). a ∼_P b is `Inc lt a b`:
a ≠ b, ¬ a ≺_P b and ¬ b ≺_P a. Since the usual order is a linearization of P, x →_P y
(that is, y < x and y ≺_P x) is equivalent to `lt y x`, and b ←_P c to `lt b c`; this is
how the arrows are written below.
-/

namespace OMA.S_arxiv_2003_12123

/-- Incomparability `a ∼_P b` for the strict partial order `lt`. -/
def Inc {n : ℕ} (lt : Fin n → Fin n → Prop) (a b : Fin n) : Prop :=
  a ≠ b ∧ ¬ lt a b ∧ ¬ lt b a

/-- Natural unit interval order on `[1,n]` (Definition 3.3), `lt` being the strict order `≺_P`. -/
def IsNatUnitIntervalOrder {n : ℕ} (lt : Fin n → Fin n → Prop) : Prop :=
  IsStrictOrder (Fin n) lt ∧ (∀ a b : Fin n, lt a b → a < b) ∧
    ∀ a b c : Fin n, lt b c → Inc lt a b → Inc lt a c → b < a ∧ a < c

theorem main : ∀ (n : ℕ) (lt : Fin n → Fin n → Prop), IsNatUnitIntervalOrder lt →
    (¬ ∃ a b c d : Fin n, lt b a ∧ lt c b ∧ Inc lt a d ∧ Inc lt d c) ∧
    (¬ ∃ a b c d : Fin n, lt b a ∧ lt d c ∧ Inc lt c b ∧ Inc lt a d) := by
  sorry

end OMA.S_arxiv_2003_12123
