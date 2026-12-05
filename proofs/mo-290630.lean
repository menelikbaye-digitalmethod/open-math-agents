import OMAStatements.S_mo_290630
import Mathlib
open OMA.S_mo_290630

theorem OMA.solution : type_of% @OMA.S_mo_290630.main := by
  refine ⟨fun a b c => Subtype.ext (mul_assoc _ _ _), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    constructor
    · rintro ⟨c, hc, _⟩
      exact (show a.val + b.val = c.val from hc) ▸ c.property.2
    · intro h
      refine ⟨⟨_, add_nonneg a.property.1 b.property.1, h⟩, rfl, ?_⟩
      intro y hy
      exact Subtype.ext hy.symm
  · let e : P := ⟨1, by constructor <;> norm_num⟩
    refine ⟨e, e, ?_⟩
    rintro ⟨c, hc⟩
    change (1:ℝ) + 1 = c.val at hc
    linarith [c.property.2]
  · intro a b c
    simp [A, add_comm]
  · intro a b c d
    unfold A
    constructor
    · rintro ⟨t, ht, hd⟩
      refine ⟨⟨b.val + c.val, add_nonneg b.property.1 c.property.1, by linarith [a.property.1, d.property.2]⟩, rfl, ?_⟩
      dsimp
      linarith
    · rintro ⟨u, hu, hd⟩
      refine ⟨⟨a.val + b.val, add_nonneg a.property.1 b.property.1, by linarith [c.property.1, d.property.2]⟩, rfl, ?_⟩
      dsimp
      linarith
  · intro x y z w hw
    change x.val * y.val + x.val * z.val = x.val * w.val
    rw [← mul_add, show y.val + z.val = w.val from hw]
