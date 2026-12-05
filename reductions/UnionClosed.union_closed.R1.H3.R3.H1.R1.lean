import OMAReductions.R_UnionClosed_union_closed_R1_H3_R3

-- Reduction UnionClosed.union_closed.R1.H3.R3.H1.R1 of step UnionClosed.union_closed.R1.H3.R3.H1
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Empty-Set Normal-Form Reduction of the 3-Set Union-Closed Step (`UnionClosed`)

Eliminates `ℚ`, `(1 / 2 : ℚ)`, and the `A ≠ {∅}` guard from
`OMA.R_UnionClosed_union_closed_R1_H3_R3.H1`, reducing it equivalently to union-closed families
containing `∅` with the pure natural-number abundance bound
`A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card` (via inserting `∅`, which preserves union-closure
and all occurrence-pattern filters while never decreasing `A.card`).
-/

namespace OMA.R_UnionClosed_union_closed_R1_H3_R3_H1_R1

open Finset

def H1 : Prop :=
  (∀ (m : ℕ) (A : Finset (Finset (Fin m))), ∅ ∈ A →
    UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (∃ X ∈ A, X.card = 3) →
    2 * ((univ.image (fun i : Fin m ↦ A.filter (fun X ↦ i ∈ X))).erase ∅).card < A.card →
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card) →
  (∀ (m : ℕ) (A : Finset (Finset (Fin m))), A ≠ {∅} →
    UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (∃ X ∈ A, X.card = 3) →
    2 * ((univ.image (fun i : Fin m ↦ A.filter (fun X ↦ i ∈ X))).erase ∅).card < A.card →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card)

def H2 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))), ∅ ∈ A →
    UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (∃ X ∈ A, X.card = 3) →
    2 * ((univ.image (fun i : Fin m ↦ A.filter (fun X ↦ i ∈ X))).erase ∅).card < A.card →
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_R1_H3_R3.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_UnionClosed_union_closed_R1_H3_R3_H1_R1
