import OMAStatements.S_mo_18124

/-!
Translation invariance forces `L x y = x + f (y - x)` with `f = L 0`. Under this form,
idempotence is `f 0 = 0`, `x * (x * y) = y` is `f ∘ f = id`, and commutativity is
`f d = d + f (-d)`. So these three conditions characterize first rows. In `ZMod 7`, `f y = -y` is
an involution with only the fixed point `0`, and `y ↦ f y - y = -2y` is bijective, but
`f 1 = -1 ≠ 2 = 1 + f (-1)`.
-/

namespace OMA.P18124

open OMA.S_mo_18124

theorem char {n : ℕ} (f : ZMod n → ZMod n) :
    FirstRow f ↔ f 0 = 0 ∧ Function.Involutive f ∧ ∀ y, f y = y + f (-y) := by
  constructor
  · rintro ⟨L, h0, hid, hcomm, hinv, htr⟩
    refine ⟨by rw [← h0]; exact hid 0, fun y => by rw [← h0, ← h0]; exact hinv 0 y, fun y => ?_⟩
    rw [← h0, ← h0, hcomm]
    have := htr y 0 (-y)
    rw [add_zero, add_neg_cancel] at this
    exact this
  · rintro ⟨hf0, hinv, hsym⟩
    refine ⟨fun x y => x + f (y - x), fun y => by simp, fun x => by simp [hf0],
      fun x y => ?_, fun x y => ?_, fun t x y => ?_⟩
    · show x + f (y - x) = y + f (x - y)
      rw [hsym (y - x), neg_sub]
      ring
    · show x + f (x + f (y - x) - x) = y
      rw [add_sub_cancel_left, hinv]
      ring
    · show t + x + f (t + y - (t + x)) = t + (x + f (y - x))
      rw [add_sub_add_left_eq_sub]
      ring

end OMA.P18124

open OMA.S_mo_18124 OMA.P18124 in
theorem OMA.solution : type_of% @OMA.S_mo_18124.main := by
  refine ⟨fun n _ f => char f, fun y => -y, neg_neg, ?_, by decide, ?_⟩
  · rw [← Finite.injective_iff_bijective]
    intro a b h
    revert a b
    decide
  · intro h
    have := ((char (fun y : ZMod 7 => -y)).1 h).2.2 1
    revert this
    decide
