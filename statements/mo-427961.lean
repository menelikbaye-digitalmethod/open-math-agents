import Mathlib

/-!
# Does `2^ℵ₀ → [ℵ₁]²₃` require that the continuum is weakly inaccessible?

Source: https://mathoverflow.net/questions/427961 (CC BY-SA)
Credit: @journeyseeker29-dotcom

Square-bracket arrow notation (as defined in the question): `κ → [θ]²_τ` means that whenever the
2-element subsets of a set of size `κ` are coloured with `τ` colours, there is a set `H` of size
`θ` on which the colouring omits at least one colour. Sierpiński showed `2^ℵ₀ ↛ [ℵ₁]²₂`; Shelah
showed that `2^ℵ₀ → [ℵ₁]²₃` is consistent (from a measurable cardinal, with `2^ℵ₀` = that
cardinal). The question asks whether `2^ℵ₀ → [ℵ₁]²₃` implies that the continuum is weakly
inaccessible.

Reading choices:
* A set of size `2^ℵ₀` is taken to be `ℝ` itself; the 2-element subsets `{x, y}` (`x ≠ y`) are the
  off-diagonal elements `s(x, y)` of `Sym2 ℝ` (diagonal values of a colouring are irrelevant).
* Three colours are `Fin 3`; "omits a colour on `H`" means some colour `k` is not taken by any
  pair of distinct elements of `H`; `H` has cardinality exactly `ℵ₁` (equivalent to "uncountable"
  since every uncountable set of reals has a subset of size `ℵ₁`).
* "Requires" is read as the implication itself (a proof answers the question positively).
* Weakly inaccessible: an uncountable regular limit cardinal, i.e. `ℵ₀ < 𝔠`, `𝔠.IsRegular` and
  `Order.IsSuccLimit 𝔠`. (`ℵ₀ < 𝔠` always holds; it is kept to make the notion explicit.)
-/

namespace OMA.S_mo_427961

open Cardinal

/-- `2^ℵ₀ → [ℵ₁]²₃`: every 3-colouring of the pairs of reals omits a colour on some set of size `ℵ₁`. -/
def ContinuumArrow : Prop :=
  ∀ c : Sym2 ℝ → Fin 3, ∃ H : Set ℝ, #H = ℵ₁ ∧
    ∃ k : Fin 3, ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c s(x, y) ≠ k

/-- A weakly inaccessible cardinal: uncountable, regular, and a limit cardinal. -/
def IsWeaklyInaccessible (κ : Cardinal) : Prop :=
  ℵ₀ < κ ∧ κ.IsRegular ∧ Order.IsSuccLimit κ

/-- MathOverflow 427961: `2^ℵ₀ → [ℵ₁]²₃` implies that the continuum is weakly inaccessible. -/
theorem main : ContinuumArrow → IsWeaklyInaccessible 𝔠 := by
  sorry

end OMA.S_mo_427961
