import Mathlib

/-!
# $\Delta^0_{\alpha}$ universal sets does not exist

Source: https://mathoverflow.net/questions/69655 (Asaf Karagila, 6 July 2011)
Credit: @sobrien032

“We did not only prove that there is a set which is $\Sigma^0_\alpha\setminus\Pi^0_\alpha$ but also proved that for every uncountable Polish space there are no $\Delta^0_\alpha$-universal sets based on any Polish space.”

“Is there a rather general and relatively simple statement which does not separate the cases $\alpha=2$ and $\alpha>2$?”

The theorem main states the nonexistence of a Delta-class universal set for every
uncountable Polish target, every Polish parameter space, and every countable
ordinal from 2 onward.

The spaces carry Mathlib's PolishSpace structures. The product has the product
topology. In the additive Borel hierarchy, level 1 consists of the open sets.
At each larger ordinal, including limit ordinals, a set is additive if it is a
countable union of sets in multiplicative classes with positive indices strictly
below that ordinal. A multiplicative class consists of complements of sets in
the corresponding additive class. Delta denotes membership in both classes.
The unused value of the additive class at index 0 is the open class.

Universality uses the standard exact-section convention. Every Delta subset of
the target must equal a vertical section at some parameter. Every section of a
Delta subset of the product is already Delta by continuous preimage. The
same-space specialization and containment symbol in the asker's answer comment
are read in light of the question body and this convention. Containment alone
would be automatic for the full product whenever the parameter space is nonempty.

The Borel hierarchy strictness mentioned at the start is context. Relative
simplicity, literature references, and the desired proof style are requests
about how the theorem is proved. They have no separate predicates in main.
-/

namespace OMA.S_mo_69655

universe u v

open Classical in
/-- Additive Borel classes, with open sets as level 1. -/
noncomputable def SigmaBorel {X : Type*} [TopologicalSpace X]
    (a : Ordinal.{0}) (s : Set X) : Prop :=
  if 1 < a then
    ∃ f : ℕ → Set X, (∀ n, ∃ b : Set.Ioo 0 a, SigmaBorel b.1 (f n)ᶜ) ∧ s = ⋃ n, f n
  else IsOpen s
termination_by a
decreasing_by exact b.2.2

/-- A set belongs to the ambiguous Borel class when it and its complement are additive. -/
def DeltaBorel {X : Type*} [TopologicalSpace X] (a : Ordinal.{0}) (s : Set X) : Prop :=
  SigmaBorel a s ∧ SigmaBorel a sᶜ

/-- A Delta-class subset of the product whose vertical sections enumerate the target class. -/
def DeltaUniversal {Y : Type v} {X : Type u} [TopologicalSpace Y] [TopologicalSpace X]
    (a : Ordinal.{0}) (U : Set (Y × X)) : Prop :=
  DeltaBorel a U ∧ ∀ s : Set X, DeltaBorel a s → ∃ y : Y, s = {x | (y, x) ∈ U}

open scoped Ordinal in
/-- No Polish parameter space supports a Delta-class universal set at any indicated level. -/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X] [Uncountable X]
      (Y : Type v) [TopologicalSpace Y] [PolishSpace Y]
      (a : Ordinal.{0}), 1 < a → a < Ordinal.omega 1 →
      ¬ ∃ U : Set (Y × X), DeltaUniversal a U := by
  sorry

end OMA.S_mo_69655
