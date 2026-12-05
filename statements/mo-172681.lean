import Mathlib

/-!
# Does $\forall X \in L_{\kappa}: P(X) \subset L_{\kappa}$ hold in $L$

Source: https://mathoverflow.net/questions/172681 (Ari Herman, 26 June 2014)
Credit: @sobrien032

Question: “While working on an exercise in Jech's Set Theory, I tried to prove that if $V=L$,
then $\forall X \in L_{\kappa}: P(X) \subset L_{\kappa}$, where $k$ is any cardinal.
I was hoping someone could verify that this is true, or else help me find the error in my argument.”

`main` states the proposed closure under powersets at every cardinal under $V=L$.

* Sets, membership, powersets, ordinals and cardinals are those of Mathlib's `ZFSet`, `Ordinal`
  and `Cardinal` at a common universe. The ordinal index of a cardinal `κ` is its initial
  ordinal `κ.ord`. The quantifier includes zero, finite cardinals, and all infinite cardinals.
  The subset relation includes equality.
* `memLanguage` has equality and one binary relation, interpreted as membership on each set.
  `DefFormula n` has `n` parameter variables followed by the variable being tested.
  `defPower A` is the set of subsets of `A` definable over that membership structure by a
  first-order formula using finitely many parameters from `A`.
* `level α` is Gödel's $L_\alpha$, written as the union of `defPower (level β)` over
  $\beta < \alpha$. This gives the empty initial stage, definable subsets at successor
  stages, and the union of earlier levels at limit stages. The hypothesis $V=L$ says that
  every set belongs to some level.
* The request to verify the proposed argument or find its error motivates the question.
  The proposition formalizes the claim the argument is meant to establish.
-/

open FirstOrder FirstOrder.Language

section

universe u

namespace OMA.S_mo_172681

/-- The binary relation symbol for membership. -/
inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- The first-order language of set theory. -/
def memLanguage : Language := ⟨fun _ => Empty, MemRel⟩

instance : memLanguage.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

instance (A : ZFSet.{u}) : memLanguage.Structure A where
  funMap f := Empty.elim f
  RelMap
    | .mem => fun xs => (xs 0).val ∈ (xs 1).val

/-- A formula with finitely many parameters and one distinguished variable. -/
abbrev DefFormula (n : ℕ) := memLanguage.BoundedFormula Empty (n + 1)

/-- The subset of a set cut out by a formula with parameters in that set. -/
def definedSubset (A : ZFSet.{u}) {n : ℕ} (φ : DefFormula n) (p : Fin n → A) : ZFSet.{u} :=
  A.sep fun x => ∃ hx : x ∈ A, φ.Realize default (Fin.snoc p ⟨x, hx⟩)

/-- The collection of first-order definable subsets, with parameters. -/
def defPower (A : ZFSet.{u}) : ZFSet.{u} :=
  A.powerset.sep fun x => ∃ (n : ℕ) (φ : DefFormula n) (p : Fin n → A), x = definedSubset A φ p

/-- Gödel's constructible hierarchy, as a union over all earlier definability stages. -/
noncomputable def level (o : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun a : Set.Iio o => defPower (level a)
termination_by o
decreasing_by exact a.2

/-- In the constructible universe, each cardinal stage contains all subsets of its members. -/
theorem main : (∀ x : ZFSet.{u}, ∃ α : Ordinal.{u}, x ∈ level α) →
    ∀ (κ : Cardinal.{u}) (x : ZFSet.{u}), x ∈ level κ.ord → x.powerset ⊆ level κ.ord := by
  sorry

end OMA.S_mo_172681

end
