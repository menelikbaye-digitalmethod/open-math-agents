import OMAStatements.S_mo_478499
import Mathlib

/-!
# Reduction of MathOverflow 478499 (Robinson's centralizer count is a character)

The class function `θ(y) = #{p-elements of C_G(y)}` for `p`-regular `y`, and `θ(y) = 0` for
`p`-singular `y`, is a character in the two extreme cases:
* `G` is a `p`-group: the only `p`-regular element is `1`, and `θ(1) = |G|`, so `θ` is the
  character of the regular representation;
* `p` does not divide `|G|`: every element is `p`-regular and the only `p`-element is `1`, so
  `θ = 1` is the trivial character.
`H1` is these two cases; it is proved.

`H2` is the remaining case: `p` divides `|G|` and `G` is not a `p`-group. This is where the
question lives; it is open in general.
-/

namespace OMA.R_mo_478499_R1

/-- The extreme cases: `p`-groups (regular character) and `p'`-groups (trivial character). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ∀ p : ℕ, Nat.Prime p →
    (IsPGroup p G ∨ ¬ p ∣ Fintype.card G) →
    ∃ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)),
      ∀ y : G, ρ.character y = OMA.S_mo_478499.centralizerCount p y

/-- The open case: `p` divides `|G|` and `G` is not a `p`-group. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], ∀ p : ℕ, Nat.Prime p →
    ¬ IsPGroup p G → p ∣ Fintype.card G →
    ∃ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)),
      ∀ y : G, ρ.character y = OMA.S_mo_478499.centralizerCount p y

theorem main : H1 → H2 → type_of% @OMA.S_mo_478499.main := by
  intro h1 h2 G _ _ p hp
  by_cases h : IsPGroup p G ∨ ¬ p ∣ Fintype.card G
  · exact h1 G p hp h
  · push Not at h
    exact h2 G p hp h.1 h.2

end OMA.R_mo_478499_R1
