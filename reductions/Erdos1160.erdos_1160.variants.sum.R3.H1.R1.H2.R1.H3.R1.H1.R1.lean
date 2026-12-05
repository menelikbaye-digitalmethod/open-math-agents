import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1

import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic

/-!
Classical reduction of the Feit-Thompson step
`R3.H1.R1.H2.R1.H3.R1.H1`: every finite group of odd order is solvable.

The standard minimal-counterexample argument splits it into

* `H1`: a minimal (by order) counterexample is simple, i.e. every normal subgroup
  of an odd-order non-solvable group all of whose smaller odd-order groups are
  solvable is `⊥` or `⊤`;
* `H2`: an odd-order group all of whose normal subgroups are `⊥` or `⊤` is solvable
  (the "simple/trivial" case, which is the heart of Feit-Thompson).

`main` is the strong induction on the order: if some odd-order group were not
solvable, a minimal one would be simple by `H1` and solvable by `H2`.
-/

open CategoryTheory

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H1_R1

/-- A minimal odd-order non-solvable group has no proper nontrivial normal subgroup. -/
def H1 : Prop :=
  ∀ G : FiniteGrp.{0}, Odd (Nat.card G) → ¬ Group.IsSolvable G →
    (∀ H : FiniteGrp.{0}, Nat.card H < Nat.card G → Odd (Nat.card H) → Group.IsSolvable H) →
    ∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤

/-- An odd-order group whose normal subgroups are only `⊥` and `⊤` is solvable. -/
def H2 : Prop :=
  ∀ G : FiniteGrp.{0}, Odd (Nat.card G) →
    (∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤) → Group.IsSolvable G

theorem main : H1 → H2 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1.H1
  intro G hodd
  suffices h : ∀ n, ∀ (G : FiniteGrp.{0}), Nat.card G = n → Odd n → Group.IsSolvable G by
    exact h (Nat.card G) G rfl hodd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hcard hodd
    have hodd' : Odd (Nat.card G) := hcard ▸ hodd
    by_contra hns
    have hmin : ∀ H : FiniteGrp.{0}, Nat.card H < Nat.card G → Odd (Nat.card H) → Group.IsSolvable H := by
      intro H hlt hoddH
      exact ih (Nat.card H) (by omega) H rfl hoddH
    exact hns (h2 G hodd' (h1 G hodd' hns hmin))

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H1_R1
