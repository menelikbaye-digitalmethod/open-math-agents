import Mathlib

/-!
# Finite model property of two-variable first-order logic (Mortimer's theorem)

Source: https://mathoverflow.net/questions/79859

The question (an exercise of Hodges, Model Theory, p. 111): prove, in first order logic,
that every satisfiable sentence (without function symbols) with at most two variables has
a finite model.  We state exactly this claim.

Conventions and reading choices.
* Languages and structures are Mathlib's `FirstOrder.Language` and `Language.Structure`;
  terms are Mathlib's `L.Term (Fin 2)`, i.e. terms over the two variables `0, 1 : Fin 2`.
* `Formula2 L` is the syntax of first-order formulas (with equality) all of whose variables,
  free or bound, are among the two variables `0, 1 : Fin 2`; variables may be re-quantified
  (re-used), which is the whole point of the two-variable fragment.  The connectives are the
  same primitive ones as in Mathlib's `BoundedFormula`: falsum, equality of terms, relation
  symbols applied to terms, implication and universal quantification (the other connectives
  and the existential quantifier are definable from these).  Relation symbols of every arity
  are allowed.
* `Formula2.Realize φ v` is the usual Tarski semantics under the assignment `v : Fin 2 → M`;
  `all i φ` re-assigns the variable `i`.
* `without function symbols` is read in the sense of Hodges: the language has no function
  symbol of positive arity (hypothesis `∀ n, IsEmpty (L.Functions (n + 1))`).  Constant
  symbols (Mathlib's function symbols of arity `0`) are allowed; this covers in particular
  the purely relational reading.
* A sentence is a formula with no free variable (`φ.freeVars = ∅`).
* Structures are nonempty (the classical convention); `M` is a model of `φ` when `φ` is
  realized under every assignment (for a sentence the assignment is irrelevant).
* The given model lives in an arbitrary universe `Type w`; the finite model is produced in
  the same universe.
-/

namespace OMA.S_mo_79859

open FirstOrder

universe u v w

/-- First-order formulas (with equality) over the language `L` that use at most the two
variables `0, 1 : Fin 2`, free or bound. -/
inductive Formula2 (L : FirstOrder.Language.{u, v}) : Type (max u v)
  | falsum : Formula2 L
  | equal (t s : L.Term (Fin 2)) : Formula2 L
  | rel {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term (Fin 2)) : Formula2 L
  | imp (φ ψ : Formula2 L) : Formula2 L
  | all (i : Fin 2) (φ : Formula2 L) : Formula2 L

/-- Tarski semantics: `φ.Realize v` says that `φ` holds in `M` when the variable `i` is
interpreted as `v i`.  The quantifier `all i` ranges over all values of the variable `i`. -/
def Formula2.Realize {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M] :
    Formula2 L → (Fin 2 → M) → Prop
  | .falsum, _ => False
  | .equal t s, v => t.realize v = s.realize v
  | .rel R ts, v => FirstOrder.Language.Structure.RelMap R fun i => (ts i).realize v
  | .imp φ ψ, v => φ.Realize v → ψ.Realize v
  | .all i φ, v => ∀ a : M, φ.Realize (Function.update v i a)

/-- The set of free variables of a two-variable formula. -/
def Formula2.freeVars {L : FirstOrder.Language.{u, v}} : Formula2 L → Finset (Fin 2)
  | .falsum => ∅
  | .equal t s => t.varFinset ∪ s.varFinset
  | .rel _ ts => Finset.univ.biUnion fun i => (ts i).varFinset
  | .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | .all i φ => φ.freeVars.erase i

/-- Every satisfiable two-variable sentence of a language without function symbols has a
finite model. -/
theorem main : ∀ (L : FirstOrder.Language.{u, v}), (∀ n : ℕ, IsEmpty (L.Functions (n + 1))) →
    ∀ φ : Formula2 L, φ.freeVars = ∅ →
    (∃ (M : Type w) (_ : L.Structure M) (_ : Nonempty M),
      ∀ x : Fin 2 → M, φ.Realize x) →
    ∃ (N : Type w) (_ : L.Structure N) (_ : Nonempty N) (_ : Finite N),
      ∀ x : Fin 2 → N, φ.Realize x := by
  sorry

end OMA.S_mo_79859
