import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R2

/-!
# Dyadic Sidon blocks and their thinning for Erdos 1191(ii), R2.H1

The hypothesis asks, at every horizon, for a family of sets, one in each
dyadic block, Sidon inside a block, of square-root size up to a polynomial,
and sharing no positive difference with a block whose index is within a factor
of three of it.

The split is the construction and the thinning. The first hypothesis builds
the dense Sidon blocks and asks nothing across blocks: the parabola over a
prime below the square root of the block, translated into the block, is the
intended route, since equal sums of two marks pin the pair modulo that prime
and the block then has the square of the prime as its size. The second
thins a given family until neighbouring scales stop sharing a difference, and
pays one extra power of the block index for it.

`main` composes the two: thinning is inherited by the block, the size bound
gains one from the exponent, and the cross-block condition arrives as stated.
-/

-- Credit: @DataCraftsmanAU

namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2
open Finset Set

/-- Dense Sidon blocks in the dyadic intervals, with nothing linking two
blocks. -/
def H1 : Prop :=
  ∃ d J : ℕ, ∃ A : ℕ → Finset ℕ,
    (∀ j, A j ⊆ Finset.Ico (2^j) (2^(j+1))) ∧
    (∀ j, ∀ a ∈ A j, ∀ b ∈ A j, ∀ u ∈ A j, ∀ v ∈ A j,
      a + b = u + v → (a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧
    ∀ j, J ≤ j → 2^j ≤ (A j).card^2 * (j+1)^(2*(d+1))

/-- A family of blocks thins to one whose nearby scales share no positive
difference, at the price of one extra power of the block index. -/
def H2 : Prop :=
  ∀ A : ℕ → Finset ℕ, ∀ d J : ℕ,
    (∀ j, A j ⊆ Finset.Ico (2^j) (2^(j+1))) →
    (∀ j, ∀ a ∈ A j, ∀ b ∈ A j, ∀ u ∈ A j, ∀ v ∈ A j,
      a + b = u + v → (a = u ∧ b = v) ∨ (a = v ∧ b = u)) →
    (∀ j, J ≤ j → 2^j ≤ (A j).card^2 * (j+1)^(2*(d+1))) →
    ∃ B : ℕ → Finset ℕ, (∀ j, B j ⊆ A j) ∧
      (∀ j, J ≤ j → 2^j ≤ (B j).card^2 * (j+1)^(2*(d+2))) ∧
      ∀ i j, j/3 < i → i < j → ∀ a ∈ B i, ∀ b ∈ B i, ∀ u ∈ B j, ∀ v ∈ B j,
        b < a → v < u → a - b ≠ u - v

/-- The blocks of H1, thinned as in H2, give the sparse-overlap hypothesis. -/
theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_ii_R2.H1 := by
  intro hBlocks hThin
  obtain ⟨d, J, A, hloc, hSid, hDens⟩ := hBlocks
  obtain ⟨B, hsub, hDensB, hCross⟩ := hThin A d J hloc hSid hDens
  refine ⟨d+2, J, fun _N => ⟨B, ?_, ?_, ?_, hCross⟩⟩
  · exact fun j => Finset.Subset.trans (hsub j) (hloc j)
  · intro j a ha b hb u hu v hv hsum
    exact hSid j a (hsub j ha) b (hsub j hb) u (hsub j hu) v (hsub j hv) hsum
  · intro j hj _hjN
    have hpow : (j+1)^(2*(d+2)) ≤ (j+1)^(2*(d+2+1)) :=
      Nat.pow_le_pow_right (Nat.succ_le_succ (Nat.zero_le j)) (by omega)
    exact (hDensB j hj).trans (Nat.mul_le_mul_left _ hpow)

end OMA.R_Erdos1191_erdos_1191_parts_ii_R2_H1_R2
