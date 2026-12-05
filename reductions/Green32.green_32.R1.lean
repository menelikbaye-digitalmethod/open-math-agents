import FormalConjectures.GreensOpenProblems.«32»

/-!
# Green's problem 32: an integer core with `Nat.sqrt` for `ω(p) = √p`

The target `HasLargeGapDilate (fun p ↦ √p)` involves `√p`, `⌊√p⌋` and `⌊100 p / √p⌋`. `H2` is the
integer core: eventually, for prime `p`, every `A ⊆ ℤ/p` with `|A| = Nat.sqrt p` has a dilate with
a gap of length `Nat.sqrt (10000 p)`. `H1` is the bridge: `⌊√p⌋ = Nat.sqrt p`,
`100 p / √p = 100 √p = √(10000 p)` so `⌊100 p / √p⌋ = Nat.sqrt (10000 p)`, and `100 < √p < p`
for `p > 10000`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green32_green_32_R1

open Asymptotics Filter
open scoped Pointwise

/-- Bridge: the `Nat.sqrt` statement gives `HasLargeGapDilate (fun p ↦ √p)`. -/
def H1 : Prop :=
  (∀ᶠ p in atTop, p.Prime → ∀ A : Finset (ZMod p), A.card = Nat.sqrt p →
      ∃ c : (ZMod p)ˣ, Green32.HasGap (c • A) (Nat.sqrt (10000 * p))) →
    Green32.HasLargeGapDilate (fun p ↦ Real.sqrt p)

/-- Integer core: eventually every `A ⊆ ℤ/p` with `|A| = Nat.sqrt p` has a dilate with a gap of
length `Nat.sqrt (10000 p)`. -/
def H2 : Prop :=
  ∀ᶠ p in atTop, p.Prime → ∀ A : Finset (ZMod p), A.card = Nat.sqrt p →
    ∃ c : (ZMod p)ˣ, Green32.HasGap (c • A) (Nat.sqrt (10000 * p))

theorem main : H1 → H2 → type_of% @Green32.green_32 := fun h1 h2 => h1 h2

end OMA.R_Green32_green_32_R1
