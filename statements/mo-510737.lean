import Mathlib

/-!
# Can this twisted 2D discrete Fourier convolution be computed efficiently?

Source: https://mathoverflow.net/questions/510737
Credit: @marcusbuffett

Taking a discrete Fourier transform in the second coordinate gives the
displayed identity for every twist, parameterized by a power of the
standard root of unity. For the standard primitive twist, reindexing each
array makes the remaining operation exactly one square matrix product.
The three reindexed transforms are invertible, so this factorization
also expresses complex matrix multiplication in terms of twisted
convolution. The forward reduction applies in particular to integer inputs.
-/

namespace OMA.S_mo_510737

open scoped BigOperators

/-- Fourier transform in the second coordinate, with positive phase. -/
noncomputable def transform {n : ℕ} [NeZero n] (u : ZMod n → ℂ) (r : ZMod n) : ℂ :=
  ZMod.dft u (-r)

/-- The twist is the root of unity given by the standard character at c. -/
noncomputable def twisted {n : ℕ} [NeZero n] (c : ZMod n)
    (X Y : Matrix (ZMod n) (ZMod n) ℂ) : Matrix (ZMod n) (ZMod n) ℂ :=
  fun a b => ∑ i, ∑ j, ZMod.stdAddChar (j * (c * a)) * X i j * Y (a - i) (b - j)

/-- Row reindexing for the first input of the matrix product. -/
noncomputable def leftTransform {n : ℕ} [NeZero n]
    (X : Matrix (ZMod n) (ZMod n) ℂ) : Matrix (ZMod n) (ZMod n) ℂ :=
  fun r s => transform (X (r - s)) r

/-- Row reindexing for the second input and the output of the matrix product. -/
noncomputable def rightTransform {n : ℕ} [NeZero n]
    (X : Matrix (ZMod n) (ZMod n) ℂ) : Matrix (ZMod n) (ZMod n) ℂ :=
  fun r s => transform (X (r - s)) s

theorem main :
    ∀ (n : ℕ) [NeZero n],
      (∀ ω : ℂ, ω ^ n = 1 →
        ∃ c : ZMod n, ∀ a j : ZMod n,
          ZMod.stdAddChar (j * (c * a)) = ω ^ (j.val * a.val)) ∧
      (∀ (c a l : ZMod n) (X Y : Matrix (ZMod n) (ZMod n) ℂ),
        transform (twisted c X Y a) l =
          ∑ i, transform (X i) (c * a + l) * transform (Y (a - i)) l) ∧
      Function.Bijective (leftTransform (n := n)) ∧
      Function.Bijective (rightTransform (n := n)) ∧
      ∀ X Y : Matrix (ZMod n) (ZMod n) ℂ,
        rightTransform (twisted 1 X Y) = leftTransform X * rightTransform Y := by
  sorry

end OMA.S_mo_510737
