import Mathlib

/-!
# Families of sets with parity conditions

Source: https://mathoverflow.net/questions/420184
Credit: @zarnab222-dev

A family S of subsets of [n] belongs to F_n when, for every X in S, the number of Y in S with
X a subset of Y (Y = X included) is odd. The source tabulates the first values of |F_n|:
2, 3, 7, 43 for n = 0, 1, 2, 3. This states those four table entries (n <= 3 only).
The ground set [n] is Fin n, so a family is a Finset (Finset (Fin n)); the empty family counts.
-/

namespace OMA.S_mo_420184

/-- The families S of subsets of Fin n in which every member lies in an odd number of members. -/
def F (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  Finset.univ.filter (fun S => ∀ X ∈ S, Odd ((S.filter (fun Y => X ⊆ Y)).card))

theorem main : (F 0).card = 2 ∧ (F 1).card = 3 ∧ (F 2).card = 7 ∧ (F 3).card = 43 := by
  sorry

end OMA.S_mo_420184
