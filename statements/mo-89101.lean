import Mathlib

/-! # Noncommutative analog of Koszul complex
Source: https://mathoverflow.net/questions/89101

An explicit free resolution of the left module `R ⧸ I`. No grading is needed,
so this applies in particular to the connected graded algebras in the question.
The construction need not be minimal or finitely generated.
-/
namespace OMA.S_mo_89101
universe u

/-- A module together with its cycles. -/
structure Term (R : Type u) [Ring R] where
  carrier : Type u
  [add : AddCommGroup carrier]
  [mod : Module R carrier]
  cycles : Submodule R carrier

instance {R : Type u} [Ring R] (T : Term R) : AddCommGroup T.carrier := T.add
instance {R : Type u} [Ring R] (T : Term R) : Module R T.carrier := T.mod

/-- Send each basis vector to the cycle indexing it. -/
noncomputable def boundary {R : Type u} [Ring R] (T : Term R) :
    (T.cycles →₀ R) →ₗ[R] T.carrier :=
  Finsupp.linearCombination R (fun x : T.cycles => (x : T.carrier))

/-- Degree zero is the ring, augmented by the quotient map. -/
def start {R : Type u} [Ring R] (I : Submodule R R) : Term R where
  carrier := R
  cycles := I

/-- Take the free module on all cycles and the kernel of its boundary. -/
noncomputable def next {R : Type u} [Ring R] (T : Term R) : Term R where
  carrier := T.cycles →₀ R
  cycles := (boundary T).ker

noncomputable def term {R : Type u} [Ring R] (I : Submodule R R) : ℕ → Term R
  | 0 => start I
  | n + 1 => next (term I n)

noncomputable def d {R : Type u} [Ring R] (I : Submodule R R) (n : ℕ) :
    (term I (n + 1)).carrier →ₗ[R] (term I n).carrier :=
  boundary (term I n)

/-- The explicitly constructed augmented sequence is a free resolution. -/
theorem main : ∀ (R : Type u) [Ring R] (I : Submodule R R),
    (∀ n, Module.Free R (term I n).carrier) ∧
    Function.Surjective I.mkQ ∧
    (d I 0).range = I.mkQ.ker ∧
    (∀ n, (d I (n + 1)).range = (d I n).ker) := by sorry

end OMA.S_mo_89101
