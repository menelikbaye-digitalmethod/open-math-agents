import Mathlib

namespace OMA.S_arxiv_1905_11841

/-- The vertices are labelled along a path, with the last vertex attached at the fork
in types D and E. The disjunction on endpoints permits both orientations of every edge. -/
def dynkin {n : ℕ} (s t : Fin n → Fin (n + 1)) : Prop :=
  let edge := fun (e : Fin n) (a b : ℕ) =>
    ((s e).val = a ∧ (t e).val = b) ∨ ((s e).val = b ∧ (t e).val = a)
  let fork := fun (k : ℕ) => ∀ e : Fin n,
    edge e (if e.val + 1 = n then k else e.val) (e.val + 1)
  (∀ e, edge e e.val (e.val + 1)) ∨
    (3 ≤ n ∧ fork (n - 2)) ∨ (n ∈ ({5, 6, 7} : Finset ℕ) ∧ fork 2)

abbrev Square (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K

abbrev Arrows (K : Type) {n : ℕ} (s t : Fin n → Fin (n + 1))
    (d : Fin (n + 1) → ℕ) :=
  ∀ e : Fin n, Matrix (Fin (d (t e))) (Fin (d (s e))) K

/-- A nontrivial idempotent commuting with the arrows splits the representation
into its image and kernel. -/
def indecomposable {K : Type} [Field K] {n : ℕ} {s t : Fin n → Fin (n + 1)}
    {d : Fin (n + 1) → ℕ} (R : Arrows K s t d) : Prop :=
  ∀ E : (v : Fin (n + 1)) → Square K (d v),
    (∀ e, E (t e) * R e = R e * E (s e)) →
    (∀ v, E v * E v = E v) → (∀ v, E v = 0) ∨ (∀ v, E v = 1)

/-- In bases adapted to a subrepresentation, its spaces occupy the first b coordinates. -/
def stable {K : Type} [Field K] {n : ℕ} {s t : Fin n → Fin (n + 1)}
    {d : Fin (n + 1) → ℕ} (R : Arrows K s t d) (w : Fin (n + 1) → ℤ) : Prop :=
  ∀ (b : Fin (n + 1) → ℕ), (∀ v, b v ≤ d v) →
    0 < ∑ v, b v → (∑ v, b v) < ∑ v, d v →
    ∀ P : (v : Fin (n + 1)) → (Square K (d v))ˣ,
    (∀ e (i : Fin (d (t e))) (j : Fin (d (s e))),
      b (t e) ≤ i.val → j.val < b (s e) →
      ((↑(P (t e)) : Square K (d (t e))) * R e *
        (↑((P (s e))⁻¹) : Square K (d (s e))) : Matrix (Fin (d (t e))) (Fin (d (s e))) K) i j = 0) →
    (∑ v, w v * (b v : ℤ)) * (∑ v, (d v : ℤ)) <
    (∑ v, w v * (d v : ℤ)) * (∑ v, (b v : ℤ))

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ)
    (s t : Fin n → Fin (n + 1)), dynkin s t →
    ∃ w : Fin (n + 1) → ℤ, ∀ (d : Fin (n + 1) → ℕ) (R : Arrows K s t d),
      0 < ∑ v, d v → (stable R w ↔ indecomposable R) := by sorry

end OMA.S_arxiv_1905_11841
