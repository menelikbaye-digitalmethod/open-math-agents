import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod

/-!
# Partial symmetries of principal submatrices of group circulants

Source: https://mathoverflow.net/questions/287565
Credit: @davidNbreslauer

The source asks for structural conditions on a binary matrix M embedded in
the difference table of a finite abelian group G, particularly when
n ≤ |G| < n^1.01. Here is a necessary condition for every finite ambient size.
There are two equally large index sets and a fixed-point-free bijection between
them preserving every directed matrix entry. They may overlap. The relation P
is the graph of this bijection; both of its coordinate projections are injective.

The lower bound on |P| is written without division. Since n ≥ 2 and the
embedding is injective, it is equivalent to |P| ≥ ceil(n(n−1)/(|G|−1)).
-/

namespace OMA.S_mo_287565

/-- Equal differences have the same matrix entry. This implies a constant diagonal. -/
def DifferenceEmbedding {n : ℕ} {G : Type*} [AddCommGroup G]
    (M : Fin n → Fin n → Bool) (x : Fin n ↪ G) : Prop :=
  ∀ i j k l, x i - x j = x k - x l → M i j = M k l

/-- A partial relabeling of indices identifies two principal submatrices entry by entry. -/
def PartialSymmetry {n : ℕ} (M : Fin n → Fin n → Bool)
    (P : Finset (Fin n × Fin n)) : Prop :=
  Set.InjOn Prod.fst (P : Set (Fin n × Fin n)) ∧
  Set.InjOn Prod.snd (P : Set (Fin n × Fin n)) ∧
  (∀ p ∈ P, p.1 ≠ p.2) ∧
  ∀ p ∈ P, ∀ q ∈ P, M p.1 q.1 = M p.2 q.2

/-- A single nonzero translation realizes a large partial symmetry. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ (G : Type*) [AddCommGroup G] [Fintype G],
      ∀ (M : Fin n → Fin n → Bool) (x : Fin n ↪ G), DifferenceEmbedding M x →
      ∃ (t : G) (P : Finset (Fin n × Fin n)), t ≠ 0 ∧
        (∀ p ∈ P, x p.2 = x p.1 + t) ∧ PartialSymmetry M P ∧
        n * (n-1) ≤ (Fintype.card G - 1) * P.card := by
  sorry

end OMA.S_mo_287565
