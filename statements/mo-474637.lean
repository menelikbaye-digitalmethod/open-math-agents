import Mathlib.Data.Set.Lattice
import Mathlib.ModelTheory.Semantics

/-!
# Are equi-expressivity relations always congruences on Post's lattice?

Source: https://mathoverflow.net/questions/474637 (Noah Schweber, 7 July 2024).

Given a Boolean clone `C` over `{⊤, ⊥}` (`Bool`), let `FOL^C` be first-order logic with
`∀`, `∃`, `=`, the symbols of a first-order language `L`, and connectives given by the operations
in `C` replacing the usual Boolean connectives. For an `L`-structure `M` and clones `C, D`,
equi-expressivity `C ~_M D` holds when `FOL^C` and `FOL^D` define the exact same relations on `M`
(allowing parameters from `M` throughout).

The question asks whether `~_M` is always a congruence on Post's lattice of Boolean clones
(preserving both the lattice meet `C ∩ D` and join `C ∨ D`). Excluded: the author's remarks on
the open-ended general problem of characterizing all equivalence relations of the form `~_M`.
-/

namespace OMA.S_mo_474637

/-- A family of `n`-ary Boolean operations indexed by arity `n : ℕ`. -/
abbrev BoolOpFam : Type := ∀ n : ℕ, Set ((Fin n → Bool) → Bool)

/-- A Boolean clone over `Bool`: a family of operations containing all projections and closed
under composition. -/
def IsClone (C : BoolOpFam) : Prop :=
  (∀ (n : ℕ) (i : Fin n), (fun x => x i) ∈ C n) ∧
  (∀ (m n : ℕ) (f : (Fin m → Bool) → Bool), f ∈ C m →
    ∀ g : Fin m → (Fin n → Bool) → Bool, (∀ i, g i ∈ C n) →
      (fun x => f (fun i => g i x)) ∈ C n)

/-- Meet in Post's lattice (pointwise intersection of clones). -/
def cloneMeet (C D : BoolOpFam) : BoolOpFam := C ⊓ D

/-- Join in Post's lattice (smallest clone containing both `C` and `D`). -/
def cloneJoin (C D : BoolOpFam) : BoolOpFam :=
  sInf {E : BoolOpFam | IsClone E ∧ C ≤ E ∧ D ≤ E}

/-- Formulas of `FOL^C` in language `L` over domain `M` with parameters from `M` and `k` free
variables (`Fin k`). -/
inductive FOLCloneFormula (L : FirstOrder.Language.{0, 0}) (M : Type)
    (C : BoolOpFam) : ℕ → Type
  | eq {k : ℕ} : L.Term (M ⊕ Fin k) → L.Term (M ⊕ Fin k) → FOLCloneFormula L M C k
  | rel {k n : ℕ} : L.Relations n → (Fin n → L.Term (M ⊕ Fin k)) → FOLCloneFormula L M C k
  | conn {k m : ℕ} (f : (Fin m → Bool) → Bool) :
      f ∈ C m → (Fin m → FOLCloneFormula L M C k) → FOLCloneFormula L M C k
  | all {k : ℕ} : FOLCloneFormula L M C (k + 1) → FOLCloneFormula L M C k
  | ex {k : ℕ} : FOLCloneFormula L M C (k + 1) → FOLCloneFormula L M C k

/-- Semantics of `FOL^C` formulas in an `L`-structure `M` under free variable assignment
`v : Fin k → M`, with parameters `Sum.inl a` interpreted as `a : M`. -/
noncomputable def evalFOLClone {L : FirstOrder.Language.{0, 0}} {M : Type}
    [L.Structure M] {C : BoolOpFam} :
    {k : ℕ} → FOLCloneFormula L M C k → (Fin k → M) → Bool
  | _, .eq t₁ t₂, v =>
      by classical exact decide (t₁.realize (Sum.elim id v) = t₂.realize (Sum.elim id v))
  | _, .rel R ts, v =>
      by classical exact decide (FirstOrder.Language.Structure.RelMap R
        (fun i => (ts i).realize (Sum.elim id v)))
  | _, .conn f _ fs, v => f (fun i => evalFOLClone (fs i) v)
  | _, .all φ, v =>
      by classical exact decide (∀ x : M, evalFOLClone φ (Fin.snoc v x) = true)
  | _, .ex φ, v =>
      by classical exact decide (∃ x : M, evalFOLClone φ (Fin.snoc v x) = true)

/-- A `k`-ary relation `S ⊆ M^k` is `FOL^C`-definable (with parameters from `M`) if it is
the truth set of some `FOL^C`-formula with `k` free variables. -/
def IsFOLCloneDefinable (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M]
    (C : BoolOpFam) {k : ℕ} (S : Set (Fin k → M)) : Prop :=
  ∃ φ : FOLCloneFormula L M C k, ∀ v : Fin k → M, v ∈ S ↔ evalFOLClone φ v = true

/-- Two Boolean clones `C` and `D` are equi-expressive on `M` (`C ~_M D`) if they define
the exact same relations on `M` (allowing parameters from `M`). -/
def EquiExpressive (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M]
    (C D : BoolOpFam) : Prop :=
  ∀ (k : ℕ) (S : Set (Fin k → M)),
    IsFOLCloneDefinable L M C S ↔ IsFOLCloneDefinable L M D S

/-- Does equi-expressivity `~_M` on a structure `M` always form a congruence on Post's
lattice (preserving both meets and joins of clones)? -/
theorem main :
    ∀ (L : FirstOrder.Language.{0, 0}) (M : Type) [Nonempty M] [L.Structure M]
      (C₁ C₂ D₁ D₂ : BoolOpFam),
      IsClone C₁ → IsClone C₂ → IsClone D₁ → IsClone D₂ →
      EquiExpressive L M C₁ C₂ → EquiExpressive L M D₁ D₂ →
      EquiExpressive L M (cloneMeet C₁ D₁) (cloneMeet C₂ D₂) ∧
      EquiExpressive L M (cloneJoin C₁ D₁) (cloneJoin C₂ D₂) := by
  sorry

end OMA.S_mo_474637
