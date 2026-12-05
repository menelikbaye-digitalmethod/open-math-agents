import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R1_H1_R1

/-!
# Rulers and their shared differences

The sparse-overlap hypothesis for Erdos 1191(ii) is a family of dyadic Sidon
rulers together with a bound on the long differences they share across scales.
This splits the two: the first hypothesis builds the rulers, the second bounds
the shared differences for any family that has them.
-/

-- Credit: @DataCraftsmanAU

namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R1_H1_R1_H1_R1
open Finset Set

/-- Dyadic Sidon rulers at square-root density: one Sidon set in each block
`Ico (2^j) (2^(j+1))`, of size at least `2^(j/2)` up to a polynomial. -/
def H1 : Prop :=
  ∃ d J : ℕ, ∃ B : ℕ → Finset ℕ,
    (∀ j, B j ⊆ Ico (2^j) (2^(j+1))) ∧
    (∀ j, IsSidon (B j : Set ℕ)) ∧
    ∀ j, J ≤ j → 2^j ≤ (B j).card^2 * (j+1)^(2*(d+1))

/-- The collision bound the rulers need. A long difference shared by an
earlier ruler and the ruler at `j` is either one of a sparse list of lengths
or spans a listed interval, and disjoint families of those intervals are
polynomial in `j`. -/
def H2 : Prop :=
  ∀ B : ℕ → Finset ℕ, ∀ d J : ℕ,
    (∀ j, B j ⊆ Ico (2^j) (2^(j+1))) →
    (∀ j, IsSidon (B j : Set ℕ)) →
    (∀ j, J ≤ j → 2^j ≤ (B j).card^2 * (j+1)^(2*(d+1))) →
    ∃ k c : ℕ, ∀ N : ℕ, ∃ F : ℕ → Finset ℕ, ∃ E : ℕ → Finset (ℕ × ℕ),
      ∀ j, J ≤ j → j ≤ N →
        (F j).card ≤ (B j).card * (j+1)^k ∧
        (∀ P ⊆ E j, (∀ e ∈ P, ∀ f ∈ P, e ≠ f → e.2 ≤ f.1 ∨ f.2 ≤ e.1) → P.card < (j+1)^c) ∧
        ∀ i, i < j → ∀ a ∈ B i, ∀ b ∈ B i, ∀ u ∈ B j, ∀ v ∈ B j,
          b < a → v < u → a - b = u - v → 2^(j/2) * (j+1)^2 ≤ u - v →
          u - v ∈ F j ∨ (v, u) ∈ E j

/-- The rulers of H1, decorated with the sparse lists of H2, give the
sparse-overlap hypothesis. -/
theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R1_H1_R1.H1 := by
  intro hrulers hcoll
  obtain ⟨d, J, B, hloc, hsid, hdens⟩ := hrulers
  obtain ⟨k, c, hFE⟩ := hcoll B d J hloc hsid hdens
  refine ⟨d, k, c, J, fun N => ?_⟩
  obtain ⟨F, E, hprop⟩ := hFE N
  refine ⟨B, hloc, hsid, fun j hj hjN => ?_⟩
  obtain ⟨hF, hpack, hcross⟩ := hprop j hj hjN
  exact ⟨hdens j hj, F j, E j, hF, hpack, hcross⟩

end OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R1_H1_R1_H1_R1
