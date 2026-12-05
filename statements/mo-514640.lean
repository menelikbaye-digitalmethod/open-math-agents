import Mathlib

/-!
# Metric dimension of the Hamming graph H(4,6)

Source: https://mathoverflow.net/questions/514640 (CC BY-SA 4.0).
Credit: @joce

The vertices are the length-four words on six symbols. The graph joins words
that differ in one coordinate, so its graph distance is the Hamming distance:
each step changes one coordinate, and the differing coordinates can be changed
one at a time. A resolving set distinguishes every pair of vertices by their
distances to its elements. The proposed value is ten.
-/

namespace OMA.S_mo_514640

abbrev Word := Fin 4 → Fin 6

def Resolves (S : Finset Word) : Prop :=
  Function.Injective (fun x : Word => fun s : S => hammingDist x s.val)

theorem main : IsLeast {k : ℕ | ∃ S : Finset Word, S.card = k ∧ Resolves S} 10 := by
  sorry

end OMA.S_mo_514640
