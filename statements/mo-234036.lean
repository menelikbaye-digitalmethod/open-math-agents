import Mathlib

/-!
# A Banach space with the BD property and without the weak Gelfand-Phillips property

Source: https://mathoverflow.net/questions/234036 (Ioana Ghenciu, CC BY-SA 3.0).
Credit: @jeremyfo

The source: a subset `A` of `X` is called Grothendieck if every operator `T` from `X` to `c₀`
maps `A` to a relatively weakly compact set. A Banach space has the weak Gelfand-Phillips
property (wGP) if every Grothendieck subset of it is relatively weakly compact. A subset `A`
of `X` is called limited if every weak*-null sequence in `X*` converges uniformly on `A`; that
is, `sup_{x ∈ A} |x_n*(x)| → 0`. A Banach space has the BD property if every limited subset
is relatively weakly compact. Since every limited set is Grothendieck, every space with the
wGP property has the BD property. Is there an example of a Banach space `X` with the BD
property but without the wGP property?

`main` states that such a space exists. A proof that every Banach space with the BD property
has the wGP property is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Banach spaces are over the real numbers, and operators are bounded linear maps.
* `c₀` is the space of real sequences tending to zero with the supremum norm, taken as
  Mathlib's `C₀(ℕ, ℝ)` (functions on the discrete space `ℕ` vanishing at infinity).
* A set is relatively weakly compact when its closure in the weak topology is compact in the
  weak topology (Mathlib's `WeakSpace`).
* A weak*-null sequence in `X*` is a sequence of bounded linear functionals converging to
  zero pointwise on `X`. Uniform convergence on `A` is written without the supremum: for
  every `ε > 0`, eventually `|x_n*(x)| ≤ ε` for all `x ∈ A`.

Status (not part of the statement): no answer was posted under the source.
-/

namespace OMA.S_mo_234036

open Filter Topology ZeroAtInfty

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `A` is relatively weakly compact: its weak closure is weakly compact. -/
def IsRelWeaklyCompact {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : Set Y) : Prop :=
  IsCompact (closure (toWeakSpace ℝ Y '' A))

/-- `A` is a Grothendieck set: every operator from `X` to `c₀` maps `A` to a relatively weakly
compact set. -/
def IsGrothendieckSet (A : Set X) : Prop :=
  ∀ T : X →L[ℝ] C₀(ℕ, ℝ), IsRelWeaklyCompact (T '' A)

/-- `A` is a limited set: every weak*-null sequence in the dual converges uniformly on `A`. -/
def IsLimitedSet (A : Set X) : Prop :=
  ∀ φ : ℕ → X →L[ℝ] ℝ, (∀ x : X, Tendsto (fun n => φ n x) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ A, |φ n x| ≤ ε

/-- The weak Gelfand-Phillips property: every Grothendieck set is relatively weakly compact. -/
def HasWGP (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ A : Set X, IsGrothendieckSet A → IsRelWeaklyCompact A

/-- The BD property: every limited set is relatively weakly compact. -/
def HasBD (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ A : Set X, IsLimitedSet A → IsRelWeaklyCompact A

theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
      HasBD X ∧ ¬ HasWGP X := by
  sorry

end OMA.S_mo_234036
