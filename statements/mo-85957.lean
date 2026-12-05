import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.Abel

/-!
# Minimum faithful complex representation degree from the Cayley table
Benjamin Steinberg, MathOverflow 85957, https://mathoverflow.net/questions/85957 (CC BY-SA 3.0).

A polynomial equation system directly tests a trial dimension. The ordinary irreducible
character table, obtainable from the group multiplication table in deterministic polynomial
time by Eberly (1989, §3.3), instead supplies a finite family whose direct sums decompose
every complex representation. Search the intersection of their kernels with costs given by
the row degrees. Lagrange's theorem limits a shortest witness to floor(log₂ |G|) rows.
The recursive test is executable on the finite kernel and degree table. The cardinal bound
counts all ordered certificates up to the specified length. The final assertion explains
how to read one kernel from an ordinary character in unitary coordinates.
The source comments of Mariano Suárez-Álvarez identify polynomial preprocessing and set cover.
-/
namespace OMA.S_mo_85957

/-- Finite-dimensional complex linear representations, including the zero-dimensional one. -/
structure Action (G : Type*) [Group G] where
  V : Type
  add : AddCommGroup V
  mod : @Module ℂ V _ add.toAddCommMonoid
  fd : @FiniteDimensional ℂ V _ add mod
  act : @MonoidHom G (V ≃ₗ[ℂ] V) _ _
instance {G : Type*} [Group G] (A : Action G) : AddCommGroup A.V := A.add
instance {G : Type*} [Group G] (A : Action G) : Module ℂ A.V := A.mod
instance {G : Type*} [Group G] (A : Action G) : FiniteDimensional ℂ A.V := A.fd

namespace Action
variable {G : Type*} [Group G]
noncomputable def degree (A : Action G) : ℕ := Module.finrank ℂ A.V

noncomputable def empty : Action G where
  V := Fin 0 → ℂ
  add := inferInstance
  mod := inferInstance
  fd := inferInstance
  act := 1

noncomputable def append (A B : Action G) : Action G where
  V := A.V × B.V
  add := inferInstance
  mod := inferInstance
  fd := inferInstance
  act := { toFun := fun g => (A.act g).prodCongr (B.act g)
           map_one' := by ext x <;> simp
           map_mul' := by intro x y; ext p <;> simp }

noncomputable def blocks {t : ℕ} (R : Fin t → Action G) : List (Fin t) → Action G
  | [] => empty
  | i :: l => append (R i) (blocks R l)

def Equivalent (A B : Action G) : Prop :=
  ∃ e : A.V ≃ₗ[ℂ] B.V, ∀ g v, e (A.act g v) = B.act g (e v)

end Action

/-- The ordinary complete list of irreducibles has this property by Maschke's theorem.
The algorithm also works for any finite family giving such decompositions. -/
def Decomposes {G : Type*} [Group G] {t : ℕ} (R : Fin t → Action G) : Prop :=
  ∀ A : Action G, ∃ l, Action.Equivalent A (Action.blocks R l)

/-- The actual minimum-dimension decision problem, with no restriction on the representation. -/
def HasFaithfulAtMost (G : Type*) [Group G] (B : ℕ) : Prop :=
  ∃ A : Action G, A.degree ≤ B ∧ Function.Injective A.act

end OMA.S_mo_85957
namespace OMA.S_mo_85957

/-- A finite system over the complex numbers read directly from the Cayley table.
Grassmannian or representation-theoretic oracles do not enter these equations. -/
def CayleyFeasible (G : Type*) [Group G] (B : ℕ) : Prop :=
  ∃ (d : ℕ), d ≤ B ∧ ∃ M : G → Matrix (Fin d) (Fin d) ℂ,
    M 1 = 1 ∧ (∀ x y, M (x*y) = M x * M y) ∧ (∀ x, M x = 1 → x = 1)

end OMA.S_mo_85957
namespace OMA.S_mo_85957

/-- Depth-limited least kernel-intersection cost decision from the current surviving set. -/
def tableAccept {G : Type*} [Fintype G] [DecidableEq G] [Group G] {t : ℕ}
    (kernel : Fin t → Finset G) (degree : Fin t → ℕ) : ℕ → Finset G → ℕ → Bool
  | 0, H, _ => decide (H ⊆ {1})
  | fuel+1, H, B => decide (H ⊆ {1}) ||
      decide (∃ i : Fin t, degree i ≤ B ∧
        tableAccept kernel degree fuel (H ∩ kernel i) (B - degree i) = true)

end OMA.S_mo_85957
namespace OMA.S_mo_85957

/-- An ordered certificate lists at most the prescribed number of indices. -/
abbrev Certificate (t h : ℕ) := {l : List (Fin t) // l.length ≤ h}

end OMA.S_mo_85957
namespace OMA.S_mo_85957

theorem main :
    (∀ (G : Type) [Group G] [Fintype G] (B : ℕ),
      CayleyFeasible G B ↔ HasFaithfulAtMost G B) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (t : ℕ)
      (R : Fin t → Action G) (_hR : Decomposes R)
      (K : Fin t → Finset G) (d : Fin t → ℕ)
      (_hK : ∀ i g, g ∈ K i ↔ (R i).act g = 1)
      (_hd : ∀ i, d i = (R i).degree) (B : ℕ),
      (tableAccept K d (Fintype.card G).log2 Finset.univ B = true ↔
        HasFaithfulAtMost G B) ∧
      (HasFaithfulAtMost G B ↔ ∃ l : List (Fin t), l.length ≤ (Fintype.card G).log2 ∧
        (l.map d).sum ≤ B ∧ ∀ g, (∀ i ∈ l, g ∈ K i) → g = 1)) ∧
    (∀ (t h : ℕ), Nat.card (Certificate t h) ≤ (t+1)^h) ∧
    (∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ), U.conjTranspose * U = 1 →
      (U.trace = (d:ℂ) ↔ U = 1)) := by
  sorry

end OMA.S_mo_85957
