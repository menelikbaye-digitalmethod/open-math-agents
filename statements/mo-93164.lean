import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.MinMax
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Finding a maximal tableau for a sum of Jucys–Murphy elements
Source: https://mathoverflow.net/questions/93164 (CC BY-SA).
Credit: @davidNbreslauer

The symmetric-group action is expressed in the Young basis. Its transposition
sums obey the classical content rule stated in the question. The given corner
recurrence returns a row- and column-increasing tableau attaining the largest eigenvalue.
-/

namespace OMA.S_mo_93164
open Finset Module

abbrev Box := ℕ × ℕ

abbrev Shape := Finset Box

def Diagram (S : Shape) : Prop :=
  ∀ c ∈ S, ∀ b : Box, b.1 ≤ c.1 → b.2 ≤ c.2 → b ∈ S

def corner (S : Shape) (b : Box) : Prop :=
  b ∈ S ∧ ∀ c ∈ S, b.1 ≤ c.1 → b.2 ≤ c.2 → c=b

instance (S : Shape) (b : Box) : Decidable (corner S b) := by
  unfold corner
  infer_instance

def content (b : Box) : ℤ := (b.2 : ℤ) - b.1

def score (w : ℕ → ℤ) (l : List Box) : ℤ :=
  (l.mapIdx (fun i b => w (i+1)*content b)).sum

def label (l : List Box) (b : Box) : ℕ := l.idxOf b + 1

def StandardTableau (S : Shape) (l : List Box) : Prop :=
  l.toFinset = S ∧ l.Nodup ∧
  (∀ i j k, (i,j) ∈ S → (i,k) ∈ S → j < k → label l (i,j) < label l (i,k)) ∧
  (∀ i j k, (i,j) ∈ S → (k,j) ∈ S → i < k → label l (i,j) < label l (k,j))

def cornerList (S : Shape) : List Box :=
  (((S.image (fun c => Nat.pair c.1 c.2)).sort (· ≤ ·)).map Nat.unpair).filter
    (fun b => decide (corner S b))

def bellmanStep (w : ℕ → ℤ) (S : Shape) (next : Shape → List Box) : List Box :=
  let options := (cornerList S).map fun c => next (S.erase c) ++ [c]
  (@List.argmax (List Box) ℤ Int.instLinearOrder.toPreorder Int.decLt (score w) options).getD []

def planAux (w : ℕ → ℤ) : ℕ → Shape → List Box
  | 0, _ => []
  | h+1, S => bellmanStep w S (planAux w h)

def plan (w : ℕ → ℤ) (S : Shape) : List Box := planAux w S.card S

noncomputable section
variable {n : ℕ} {T : Type*}

def jucys (ρ : Equiv.Perm (Fin n) →* Module.End ℂ (T → ℂ)) (j : Fin n) :
    Module.End ℂ (T → ℂ) :=
  ∑ i ∈ univ.filter (fun i : Fin n => i < j), ρ (Equiv.swap i j)

def selectedAction (ρ : Equiv.Perm (Fin n) →* Module.End ℂ (T → ℂ))
    (A : Finset (Fin n)) : Module.End ℂ (T → ℂ) :=
  ∑ j ∈ A, jucys ρ j

def YoungContentRule (ρ : Equiv.Perm (Fin n) →* Module.End ℂ (T → ℂ))
    (c : T → Fin n → ℤ) : Prop :=
  ∀ j v t, jucys ρ j v t = (c t j : ℂ) * v t

end

def selectedWeight {n : ℕ} (A : Finset (Fin n)) (k : ℕ) : ℤ :=
  if k ∈ A.image (fun j => j.val+1) then 1 else 0

def labelContent {n : ℕ} (l : List Box) (j : Fin n) : ℤ :=
  content ((l[j.val]?).getD (0,0))

theorem main :
    ∀ (S : Shape), Diagram S → ∀ A : Finset (Fin S.card),
      let w := selectedWeight A
      let l := plan w S
      StandardTableau S l ∧ (∀ v, StandardTableau S v → score w v ≤ score w l) ∧
      ∀ ρ : Equiv.Perm (Fin S.card) →* Module.End ℂ ({v : List Box // StandardTableau S v} → ℂ),
        YoungContentRule ρ (fun t j => labelContent t.val j) →
        (selectedAction ρ A).HasEigenvalue ((score w l : ℤ) : ℂ) ∧
        ∀ z : ℂ, (selectedAction ρ A).HasEigenvalue z →
          z.im = 0 ∧ z.re ≤ (score w l : ℝ)
    := by
  sorry

end OMA.S_mo_93164
