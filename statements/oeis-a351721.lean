import Mathlib

namespace OMA.S_oeis_a351721

/-- The Lucas numbers in the order used by OEIS A130311. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

/-- Positions of the one bits of a binary encoding, starting at the least significant bit. -/
def oneBits (mask : ℕ) : Finset ℕ :=
  (Finset.range (mask.log2 + 1)).filter fun i => mask.testBit i

/-- The lazy representation is the least binary encoding of the required Lucas sum
whose digits have no adjacent zeros, as in the algorithm in OEIS A130311. -/
def IsLazyRepresentation (n mask : ℕ) : Prop :=
  IsLeast {m : ℕ | (∑ i ∈ oneBits m, lucas i) = n ∧
    ∀ i < m.log2, m.testBit i = true ∨ m.testBit (i + 1) = true} mask

/-- OEIS A351719, defined by divisibility by the number of one bits in the lazy
Lucas representation. -/
def IsLazyLucasNiven (n : ℕ) : Prop :=
  0 < n ∧ ∃ mask, IsLazyRepresentation n mask ∧ (oneBits mask).card ∣ n

/-- The conjecture in OEIS A351721 excludes four consecutive lazy-Lucas-Niven numbers. -/
theorem main : ∀ n : ℕ, ¬ ∀ i : Fin 4, IsLazyLucasNiven (n + i.val) := by
  sorry

end OMA.S_oeis_a351721
