import Mathlib
/-!
# A finite formula for the connected three-point monodromy count
Source: https://mathoverflow.net/questions/382834
Credit: @RGerhardt-Pressmind.

For degree d+1, the three input multisets contain the nontrivial cycle
lengths (fixed points are determined by the common degree). In degree and
profiles satisfying genus-zero Riemann-Hurwitz, divide this labeled count
by (d+1)! to obtain the 1/Aut weighted number of rational maps with
specified branch values. Include-exclude the proper forward-invariant
subsets containing 0 to enforce connectedness, which a raw character sum
without transitivity need not do.
-/
namespace OMA.S_mo_382834
open Finset
abbrev P (d : ℕ) := Equiv.Perm (Fin (d+1))
def reaches {d} (s t : P d) (i : Fin (d+1)) :=
  Relation.ReflTransGen (fun a b => s a = b ∨ t a = b) 0 i
def traps {d} (s t : P d) : Finset (Finset (Fin (d+1))) :=
  univ.filter fun A => 0 ∈ A ∧ A ≠ univ ∧ ∀ i ∈ A, s i ∈ A ∧ t i ∈ A
def admissible {d} (a b c : Multiset ℕ) (u : P d × P d) : Prop :=
  u.1.cycleType = a ∧ u.2.cycleType = b ∧ (u.1*u.2).cycleType = c
open Classical in
noncomputable def pairs (d : ℕ) (a b c : Multiset ℕ) : Finset (P d × P d) :=
  univ.filter (admissible a b c)
open Classical in
theorem main : ∀ (d : ℕ) (a b c : Multiset ℕ),
    (((pairs d a b c).filter (fun u => ∀ i, reaches u.1 u.2 i)).card : ℤ)
     = ∑ u ∈ pairs d a b c, ∑ D ∈ (traps u.1 u.2).powerset, (-1 : ℤ)^D.card := by
  sorry
end OMA.S_mo_382834
