import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1

-- Reduction Erdos19.erdos_19.variants.large_n.R1.H2.R1.H2.R1 of step
-- Erdos19.erdos_19.variants.large_n.R1.H2.R1.H2
-- Credit: @DataCraftsmanAU
-- Sister of reductions/Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R1.lean: the same
-- colouring step under the other size split of K (there a large edge satisfied n < |A|^2 and
-- n <= 2|A|, here n < |A|^2 for some edge and 2|A| < n for every edge).
-- Both sides need the same counting fact and nothing else from the size split, so both
-- reductions put it in the same hypothesis H2: through a 2-edge of S pass at least two
-- further 2-edges of S. It comes from pair counting: every pair {i, x} lies in exactly one
-- member of K, so with A = {i, j} the members meeting A split between i and j, each side
-- spending at most n - 1 pairs, and n <= |{B in S.erase A : A meets B}| then forces at least
-- two of them to have size 2.

open Filter

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H2_R1

/-- The colouring step, with the pair count through a 2-edge at its disposal. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∃ L ∈ K, n < L.card * L.card) →
    (∀ L ∈ K, 2 * L.card < n) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    ∀ S ⊆ K, (∃ A ∈ S, A.card * A.card < n) →
      (∀ A ∈ S, n ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty).card) →
      (∀ A ∈ S, A.card = 2 →
        2 ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty ∧ B.card = 2).card) →
        ∃ c : Finset (Fin n) → Fin n,
          ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

/-- The pair count: through a 2-edge of the family pass at least two further 2-edges. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    ∀ S ⊆ K,
      (∀ A ∈ S, n ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty).card) →
        ∀ A ∈ S, A.card = 2 →
          2 ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty ∧ B.card = 2).card

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1.H2 := by
  intro h1 h2
  filter_upwards [h1] with n hn
  intro K hcard hbig hbound hunique S hsub hsmall hdeg
  exact hn K hcard hbig hbound hunique S hsub hsmall hdeg (h2 n K hcard hunique S hsub hdeg)

end OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H2_R1