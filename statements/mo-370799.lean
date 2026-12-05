import Mathlib

/-!
# Is there a $(\mathfrak{c},\mathfrak{c})$-gap in $\omega^{\mathfrak{c}}$?

Source: https://mathoverflow.net/questions/370799 (user141903, 3 September 2020)
Credit: @sobrien032

Question: Do $(\omega_1, \omega_1)$-gaps exist in $ \omega^{\omega_1} $?
Similarly, do $(\mathfrak{c},\mathfrak{c})$-gaps exist in $\omega^{\mathfrak{c}} $?

`main` states that at least one of the two requested gap types exists. A disproof answers
both existence questions negatively.

Conventions:
* For each cardinal `κ`, `κ.ord.ToType` is the ordered type of ordinals below its
  initial ordinal. It indexes the coordinates and both families. The values are in `ℕ`.
* The asker's strict pointwise comparison off a countable exceptional set is used for
  both domains, as in the discussion of the two cases in the question comments.
* A gap consists of a strictly increasing lower family and a strictly decreasing
  upper family, with each lower term below every upper term. An interpolant would be
  a function of the same domain and codomain strictly between all the lower and upper
  terms. A gap has no such function.
* The general question about the effect of length on Hausdorff gaps motivates the two
  stated existence questions. It specifies no additional order or range of lengths.
-/

namespace OMA.S_mo_370799

/-- `f` is strictly below `g` at all but countably many coordinates. -/
def CoCountableLT {α : Type*} (f g : α → ℕ) : Prop :=
  Set.Countable {x | ¬ f x < g x}

/-- The existence of a `(κ, κ)`-gap of functions from `κ` to `ℕ`. -/
def HasGap (κ : Cardinal) : Prop :=
  ∃ lower upper : κ.ord.ToType → κ.ord.ToType → ℕ,
    (∀ i j, i < j → CoCountableLT (lower i) (lower j)) ∧
    (∀ i j, i < j → CoCountableLT (upper j) (upper i)) ∧
    (∀ i j, CoCountableLT (lower i) (upper j)) ∧
    (¬ ∃ middle : κ.ord.ToType → ℕ,
      ∀ i, CoCountableLT (lower i) middle ∧ CoCountableLT middle (upper i))

theorem main : HasGap (Cardinal.aleph 1) ∨ HasGap Cardinal.continuum := by
  sorry

end OMA.S_mo_370799
