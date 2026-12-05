import Mathlib

/-!
# Admissible tuples with a given last element
A tuple (0, h_1, ..., h_{k-1}) with 0 < h_1 < ... < h_{k-1} is admissible when no prime q
divides p(p+h_1)...(p+h_{k-1}) for every large prime p, that is, for every prime q there is a
residue class r modulo q such that none of r, r+h_1, ..., r+h_{k-1} is divisible by q.
The question lists the admissible tuples with last element 6, namely (0,6), (0,2,6), (0,4,6),
and with last element 8, namely (0,8), (0,2,8), (0,6,8), (0,2,6,8). This file formalizes the
two counts from these examples: there are exactly 3 admissible tuples (as finite sets
containing 0) with largest element 6, and exactly 4 with largest element 8. The general
question about the exact number for arbitrary last element is not formalized.

Source: https://mathoverflow.net/questions/358119
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_358119

/-- A finite set of offsets is admissible: for every prime `q` some residue class `r`
avoids `q ∣ r + h` for all offsets `h`. -/
def Adm (S : Finset ℕ) : Prop := ∀ q : ℕ, q.Prime → ∃ r : ℕ, ∀ h ∈ S, ¬ q ∣ r + h

open Classical in
theorem main :
    ((Finset.range 7).powerset.filter (fun S => 0 ∈ S ∧ 6 ∈ S ∧ Adm S)).card = 3 ∧
    ((Finset.range 9).powerset.filter (fun S => 0 ∈ S ∧ 8 ∈ S ∧ Adm S)).card = 4 := by sorry

end OMA.S_mo_358119
