import FormalConjectures.OEIS.«233544»

-- Credit: @perturbedmuffin

/-!
First let the divisor sum and the totient use independently chosen square
indices. Measure how many prime sums persist when the indices must agree.
-/

namespace OMA.R_OeisA233544_conjecture_1_R2

open scoped ArithmeticFunction.sigma

private def indices (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun k => 2 * k ^ 2 ≤ n)

private def primePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((indices n).product (indices n)).filter fun kl =>
    (σ 1 (kl.1 ^ 2) + (n - kl.2 ^ 2).totient).Prime

private def diagonalPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (primePairs n).filter fun kl => kl.1 = kl.2

/-- The finite range certified in the first reduction tree. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 256 → 0 < OeisA233544.a n

/-- The divisor-sum and totient sets contain a prime sum for each large n
when their square indices are allowed to vary independently. -/
def H2 : Prop := ∀ n : ℕ, 256 < n → (primePairs n).Nonempty

/-- Restricting the two indices to agree preserves at least a fixed positive
fraction of the count predicted by uniform placement of the prime pairs. -/
def H3 : Prop := ∃ C : ℕ, ∀ n : ℕ, 256 < n →
  (primePairs n).card ≤ C * (indices n).card * (diagonalPairs n).card

theorem main : H1 → H2 → H3 → type_of% @OeisA233544.conjecture_1 := by
  intro initial supply concentration n hn
  by_cases hsmall : n ≤ 256
  · exact initial n hn hsmall
  have hlarge : 256 < n := by omega
  have htotal := Finset.card_pos.mpr (supply n hlarge)
  obtain ⟨C, hC⟩ := concentration
  have hbound := hC n hlarge
  have hdiag : (diagonalPairs n).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! haz
    have hz : (diagonalPairs n).card = 0 := Nat.eq_zero_of_le_zero haz
    rw [hz, mul_zero] at hbound
    omega
  obtain ⟨⟨k, l⟩, hkl⟩ := hdiag
  obtain ⟨hpair, heq⟩ := Finset.mem_filter.mp hkl
  obtain ⟨hidx, hp⟩ := Finset.mem_filter.mp hpair
  obtain ⟨hk, _⟩ := Finset.mem_product.mp hidx
  change k = l at heq
  subst l
  unfold OeisA233544.a
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, hk, by simp [hp]⟩

end OMA.R_OeisA233544_conjecture_1_R2
