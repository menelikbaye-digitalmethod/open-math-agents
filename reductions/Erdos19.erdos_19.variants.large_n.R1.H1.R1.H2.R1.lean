import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1

-- Reduction Erdos19.erdos_19.variants.large_n.R1.H1.R1.H2.R1 of step
-- Erdos19.erdos_19.variants.large_n.R1.H1.R1.H2
-- Credit: @DataCraftsmanAU
-- The step says: for some R, once n is large, no vertex-critical uncolourable subfamily L of a
-- pair-covering design K can have a block of rank above R. The two halves need different tools,
-- so they are stated apart:
--   H1 (positive): with only the covering, the block-size bounds and the two rank witnesses, such
--     an L is colourable by n colours. No criticality appears here.
--   H2 (negative): for a fixed R, a critical L carrying a colouring contradicts the block budget:
--     every colour is blocked at every erased block, so enough rank-two neighbours must exist.
-- main only glues: take R from H1, intersect the two eventualities, feed H1's colouring to H2.

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H2_R1

open Filter

/-- Beyond the size bounds and the rank witnesses, such an L is colourable by n colours. -/
def H1 : Prop :=
  ∀ R : ℕ, ∀ᶠ n in Filter.atTop, ∀ K L : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card ∧ A.card * A.card ≤ n) →
    (∀ i j : Fin n, i ≠ j → ∃! B, B ∈ K ∧ i ∈ B ∧ j ∈ B) →
    L ⊆ K → (∃ A ∈ L, R < A.card) →
    (∃ A ∈ L, 3 ≤ A.card) →
    (∃ A ∈ L, A.card * A.card < n) →
      ∃ c : Finset (Fin n) → Fin n, ∀ X ∈ L, ∀ Y ∈ L, X ≠ Y → (X ∩ Y).Nonempty → c X ≠ c Y

/-- A vertex-critical L that does carry a colouring cannot meet the block budget: each erased block
sees all n colours among its neighbours, and that forces the rank-two neighbour count. -/
def H2 : Prop :=
  ∀ R : ℕ, ∀ᶠ n in Filter.atTop, ∀ K L : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card ∧ A.card * A.card ≤ n) →
    (∀ i j : Fin n, i ≠ j → ∃! B, B ∈ K ∧ i ∈ B ∧ j ∈ B) →
    L ⊆ K → (∃ A ∈ L, R < A.card) →
    (¬ ∃ c : Finset (Fin n) → Fin n, ∀ X ∈ L, ∀ Y ∈ L, X ≠ Y → (X ∩ Y).Nonempty → c X ≠ c Y) →
    (∀ A ∈ L, (∃ c : Finset (Fin n) → Fin n,
        ∀ X ∈ L.erase A, ∀ Y ∈ L.erase A, X ≠ Y → (X ∩ Y).Nonempty → c X ≠ c Y)
      ∧ n ≤ ((L.erase A).filter fun B => (A ∩ B).Nonempty).card) →
    (∀ A ∈ L, ∀ c : Finset (Fin n) → Fin n,
        (∀ X ∈ L.erase A, ∀ Y ∈ L.erase A, X ≠ Y → (X ∩ Y).Nonempty → c X ≠ c Y)
      → ((L.erase A).filter (fun B => (A ∩ B).Nonempty)).image c = Finset.univ) →
    (∃ A ∈ L, 3 ≤ A.card) →
    (∃ A ∈ L, A.card * A.card < n) →
    (∀ A ∈ L, A.card = 2 →
      4 ≤ ((L.erase A).filter fun B => (A ∩ B).Nonempty ∧ B.card = 2).card) →
      (∃ c : Finset (Fin n) → Fin n, ∀ X ∈ L, ∀ Y ∈ L, X ≠ Y → (X ∩ Y).Nonempty → c X ≠ c Y) → False

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1.H2 := by
  intro h1 h2
  refine ⟨0, ?_⟩
  filter_upwards [h1 0, h2 0] with n h1n h2n
  intro K L hsize hpair hLK hbig hbad hcrit himg hthree hstrict hpairs
  exact h2n K L hsize hpair hLK hbig hbad hcrit himg hthree hstrict hpairs
    (h1n K L hsize hpair hLK hbig hthree hstrict)

end OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R1_H2_R1
