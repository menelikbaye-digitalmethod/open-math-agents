import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1

-- Reduction Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R1 of step
-- Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1
-- Credit: @DataCraftsmanAU
-- The step colours the intersection graph of a linear pair-covering family S. The counting
-- fact below is what the colouring proof needs and never states: through a 2-edge A of S
-- there are at least two further 2-edges of S. Pair counting gives it: every pair {i, x}
-- lies in exactly one member of K, so for A = {i, j} the members of S meeting A split
-- between those through i and those through j, each side spending at most n - 1 pairs, and
-- the degree hypothesis n <= |{B in S.erase A : A meets B}| forces
-- |{B of size 2 through i}| + |{B of size 2 through j}| >= 2.
-- H1 is the step with that fact available as a premise, H2 is the fact itself.

open Filter

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1

/-- The colouring step, with the pair count through a 2-edge at its disposal. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∃ L ∈ K, n < L.card * L.card ∧ n ≤ 2 * L.card) →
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

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1.H1 := by
  intro h1 h2
  filter_upwards [h1] with n hn
  intro K hcard hbig hunique S hsub hsmall hdeg
  exact hn K hcard hbig hunique S hsub hsmall hdeg (h2 n K hcard hunique S hsub hdeg)

end OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1