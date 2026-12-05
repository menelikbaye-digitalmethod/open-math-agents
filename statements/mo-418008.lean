import Mathlib

/-!
Source: https://mathoverflow.net/questions/418008

A symmetric recurrence for the number of plane partitions in a box.
The counts are represented by MacMahon's triple product. The recurrence
determines each nonempty box from the seven boxes with at least one
dimension decreased by one. A box with a zero dimension has count one.
-/

namespace OMA.S_mo_418008

def boxed (r s t : ℕ) : ℚ :=
  ∏ i ∈ Finset.range r, ∏ j ∈ Finset.range s, ∏ k ∈ Finset.range t,
    ((i : ℚ) + j + k + 2) / ((i : ℚ) + j + k + 1)

theorem main :
    (∀ r s, boxed r s 0 = 1 ∧ boxed r 0 s = 1 ∧ boxed 0 r s = 1) ∧
    (∀ r s t : ℕ,
      ((r : ℚ) + s + t + 1) *
          (boxed (r + 1) (s + 1) (t + 1) *
            boxed (r + 1) s t * boxed r (s + 1) t * boxed r s (t + 1)) =
        ((r : ℚ) + s + t + 2) *
          (boxed (r + 1) (s + 1) t * boxed (r + 1) s (t + 1) *
            boxed r (s + 1) (t + 1) * boxed r s t)) := by sorry

end OMA.S_mo_418008
